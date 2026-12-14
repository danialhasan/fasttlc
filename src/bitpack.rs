//! Auto-detected, 100%-sound finite-domain bit-packed compiler and BFS engine.
//!
//! When a specification has purely functional finite-domain state variables that fit in a single
//! `u64` (<= 63 bits) or `u128` (64..=127 bits) word and uses no unsupported features
//! (`SYMMETRY`, `VIEW`, `ACTION_CONSTRAINT`, `POSTCONDITION`, impure operators, or typed model
//! values), this module compiles `Init`, `Next`, `CONSTRAINT`, and `INVARIANT`s into a zero-alloc
//! register IR operating directly on packed words and searches the state graph with flat
//! open-addressing tables (or an L1-resident bitset for <= 16-bit spaces) and a zero-serialization
//! thread pool for `-workers > 1`.
//!
//! Soundness contract:
//! - Domain inference is strictly advisory; every runtime write, index, append, and 32-bit integer
//!   arithmetic operation checks bounds and bails (`Err(Bail)`) on any out-of-domain value or error.
//! - On ANY bail, invariant violation, deadlock, incomplete state, or runtime error, `try_run`
//!   returns `None` without side effects so the generic `Checker` runs with exact TLC diagnostics,
//!   traces, and `ALIAS` formatting.
//! - `try_run` only returns `Some(CheckResult)` when the entire reachable state space has been
//!   exhaustively verified with `status == "ok"`.

use crate::ast::*;
use crate::checker::{CheckResult, Checker, Events, Outdegree, NO_PARENT};
use crate::compile::impure;
use crate::eval::{captures_ctx, Bind, Ctx, Evaluator, StateData, StateRef, C};
use crate::intern::*;
use crate::model::{Model, Pred};
use crate::modules::{for_children, level_of, BFn, Def};
use crate::value::*;
use std::collections::HashSet;
use std::rc::Rc;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::Arc;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::Barrier;

// ============================================================================
// 1. PackedWord, BitSet, Open-Addressing PackedSet / PackedMap
// ============================================================================

#[derive(Debug, Clone, Copy)]
struct Bail;

type BR<T> = Result<T, Bail>;

#[inline(always)]
fn mask64(bits: u32) -> u64 {
    if bits == 0 {
        0
    } else if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    }
}

#[inline(always)]
fn bits_for(count: u64) -> u32 {
    if count <= 1 {
        0
    } else {
        64 - (count - 1).leading_zeros()
    }
}

#[inline(always)]
fn splitmix64(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

#[inline(always)]
fn fast_hash_u64(x: u64) -> u64 {
    (x ^ (x >> 32)).wrapping_mul(0x9E37_79B9_7F4A_7C15)
}

#[inline(always)]
fn prefetch_read<T>(ptr: *const T) {
    #[cfg(target_arch = "aarch64")]
    unsafe {
        std::arch::asm!("prfm pldl1keep, [{p}]", p = in(reg) ptr, options(nostack, readonly, preserves_flags));
    }
    #[cfg(target_arch = "x86_64")]
    unsafe {
        std::arch::x86_64::_mm_prefetch(ptr as *const i8, std::arch::x86_64::_MM_HINT_T0);
    }
    #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
    let _ = ptr;
}

trait PackedWord: Copy + Eq + Send + Sync + 'static {
    const EMPTY: Self;
    const ZERO: Self;
    const IS_U64: bool;
    fn from_u64(v: u64) -> Self;
    fn to_u64(self) -> u64;
    fn mix(self) -> u64;
    fn get_u64(self, shift: u32, mask: u64) -> u64;
    fn set_u64(self, shift: u32, mask: u64, val: u64) -> Self;
    fn bit_test(self, pos: u32) -> bool;
    fn set_bit(self, pos: u32) -> Self;
    fn clear_bit(self, pos: u32) -> Self;
    fn mask_popcnt(self, mask: Self) -> u32;
    fn bitand(self, rhs: Self) -> Self;
    fn bitor(self, rhs: Self) -> Self;
    fn bitxor(self, rhs: Self) -> Self;
    fn bitnot(self) -> Self;
    fn count_ones(self) -> u32;
    fn shl(self, n: u32) -> Self;
    fn shr(self, n: u32) -> Self;
    fn copy_masked(self, src: Self, bit_mask: Self) -> Self;
    fn from_u128_lossy(v: u128) -> Self;
    fn pack_words(v: Vec<Self>) -> PackedWords;
}

impl PackedWord for u64 {
    const EMPTY: Self = u64::MAX;
    const ZERO: Self = 0;
    const IS_U64: bool = true;
    #[inline(always)]
    fn from_u64(v: u64) -> Self {
        v
    }
    #[inline(always)]
    fn to_u64(self) -> u64 {
        self
    }
    #[inline(always)]
    fn mix(self) -> u64 {
        fast_hash_u64(self)
    }
    #[inline(always)]
    fn get_u64(self, shift: u32, mask: u64) -> u64 {
        (self >> shift) & mask
    }
    #[inline(always)]
    fn set_u64(self, shift: u32, mask: u64, val: u64) -> Self {
        (self & !(mask << shift)) | ((val & mask) << shift)
    }
    #[inline(always)]
    fn bit_test(self, pos: u32) -> bool {
        ((self >> pos) & 1) != 0
    }
    #[inline(always)]
    fn set_bit(self, pos: u32) -> Self {
        self | (1u64 << pos)
    }
    #[inline(always)]
    fn clear_bit(self, pos: u32) -> Self {
        self & !(1u64 << pos)
    }
    #[inline(always)]
    fn mask_popcnt(self, mask: Self) -> u32 {
        (self & mask).count_ones()
    }
    #[inline(always)]
    fn bitand(self, rhs: Self) -> Self {
        self & rhs
    }
    #[inline(always)]
    fn bitor(self, rhs: Self) -> Self {
        self | rhs
    }
    #[inline(always)]
    fn bitxor(self, rhs: Self) -> Self {
        self ^ rhs
    }
    #[inline(always)]
    fn bitnot(self) -> Self {
        !self
    }
    #[inline(always)]
    fn count_ones(self) -> u32 {
        u64::count_ones(self)
    }
    #[inline(always)]
    fn shl(self, n: u32) -> Self {
        self << n
    }
    #[inline(always)]
    fn shr(self, n: u32) -> Self {
        self >> n
    }
    #[inline(always)]
    fn copy_masked(self, src: Self, bit_mask: Self) -> Self {
        (self & !bit_mask) | (src & bit_mask)
    }
    #[inline(always)]
    fn from_u128_lossy(v: u128) -> Self {
        v as u64
    }
    fn pack_words(v: Vec<Self>) -> PackedWords {
        PackedWords::U64(v)
    }
}

impl PackedWord for u128 {
    const EMPTY: Self = u128::MAX;
    const ZERO: Self = 0;
    const IS_U64: bool = false;
    #[inline(always)]
    fn from_u64(v: u64) -> Self {
        v as u128
    }
    #[inline(always)]
    fn to_u64(self) -> u64 {
        self as u64
    }
    #[inline(always)]
    fn mix(self) -> u64 {
        splitmix64((self as u64) ^ splitmix64((self >> 64) as u64))
    }
    #[inline(always)]
    fn get_u64(self, shift: u32, mask: u64) -> u64 {
        ((self >> shift) as u64) & mask
    }
    #[inline(always)]
    fn set_u64(self, shift: u32, mask: u64, val: u64) -> Self {
        let m = (mask as u128) << shift;
        (self & !m) | (((val & mask) as u128) << shift)
    }
    #[inline(always)]
    fn bit_test(self, pos: u32) -> bool {
        ((self >> pos) & 1) != 0
    }
    #[inline(always)]
    fn set_bit(self, pos: u32) -> Self {
        self | (1u128 << pos)
    }
    #[inline(always)]
    fn clear_bit(self, pos: u32) -> Self {
        self & !(1u128 << pos)
    }
    #[inline(always)]
    fn mask_popcnt(self, mask: Self) -> u32 {
        (self & mask).count_ones()
    }
    #[inline(always)]
    fn bitand(self, rhs: Self) -> Self {
        self & rhs
    }
    #[inline(always)]
    fn bitor(self, rhs: Self) -> Self {
        self | rhs
    }
    #[inline(always)]
    fn bitxor(self, rhs: Self) -> Self {
        self ^ rhs
    }
    #[inline(always)]
    fn bitnot(self) -> Self {
        !self
    }
    #[inline(always)]
    fn count_ones(self) -> u32 {
        u128::count_ones(self)
    }
    #[inline(always)]
    fn shl(self, n: u32) -> Self {
        self << n
    }
    #[inline(always)]
    fn shr(self, n: u32) -> Self {
        self >> n
    }
    #[inline(always)]
    fn copy_masked(self, src: Self, bit_mask: Self) -> Self {
        (self & !bit_mask) | (src & bit_mask)
    }
    #[inline(always)]
    fn from_u128_lossy(v: u128) -> Self {
        v
    }
    fn pack_words(v: Vec<Self>) -> PackedWords {
        PackedWords::U128(v)
    }
}

struct PackedSet<W: PackedWord> {
    keys: Vec<W>,
    mask: usize,
    shift: u32,
    len: usize,
}

impl<W: PackedWord> PackedSet<W> {
    fn with_capacity(cap_pow2: usize) -> Self {
        let cap = cap_pow2.max(16).next_power_of_two();
        Self { keys: vec![W::EMPTY; cap], mask: cap - 1, shift: 64 - cap.trailing_zeros(), len: 0 }
    }

    #[inline(always)]
    fn slot_of(&self, key: W) -> usize {
        (key.mix() >> self.shift) as usize
    }

    #[inline(always)]
    fn prefetch(&self, key: W) {
        let i = self.slot_of(key);
        prefetch_read(unsafe { self.keys.as_ptr().add(i) });
    }

    #[inline(always)]
    fn contains(&self, key: W) -> bool {
        let mut i = self.slot_of(key);
        loop {
            let k = unsafe { *self.keys.get_unchecked(i) };
            if k == W::EMPTY {
                return false;
            }
            if k == key {
                return true;
            }
            i = (i + 1) & self.mask;
        }
    }

    #[inline(always)]
    fn insert(&mut self, key: W) -> bool {
        if self.len * 5 >= self.keys.len() * 3 {
            self.grow();
        }
        let mut i = self.slot_of(key);
        loop {
            let k = unsafe { *self.keys.get_unchecked(i) };
            if k == W::EMPTY {
                unsafe {
                    *self.keys.get_unchecked_mut(i) = key;
                }
                self.len += 1;
                return true;
            }
            if k == key {
                return false;
            }
            i = (i + 1) & self.mask;
        }
    }

    #[cold]
    fn grow(&mut self) {
        let cap = self.keys.len() * 2;
        let old = std::mem::replace(&mut self.keys, vec![W::EMPTY; cap]);
        self.mask = cap - 1;
        self.shift = 64 - cap.trailing_zeros();
        for k in old {
            if k != W::EMPTY {
                let mut i = self.slot_of(k);
                while self.keys[i] != W::EMPTY {
                    i = (i + 1) & self.mask;
                }
                self.keys[i] = k;
            }
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
#[derive(Clone, Copy, PartialEq, Eq)]
enum ConcInsert {
    AlreadySeen,
    Inserted,
    Full,
}

#[cfg(not(target_arch = "wasm32"))]
struct AtomicU64Set {
    keys: Vec<AtomicU64>,
    mask: usize,
    shift: u32,
    len: usize,
}

#[cfg(not(target_arch = "wasm32"))]
impl AtomicU64Set {
    fn alloc_empty(cap: usize) -> Vec<AtomicU64> {
        if std::mem::size_of::<u64>() == std::mem::size_of::<AtomicU64>()
            && std::mem::align_of::<u64>() == std::mem::align_of::<AtomicU64>()
        {
            let mut v = vec![u64::MAX; cap];
            let ptr = v.as_mut_ptr() as *mut AtomicU64;
            let len = v.len();
            let capacity = v.capacity();
            std::mem::forget(v);
            // SAFETY: Checked above that u64 and AtomicU64 have identical size and alignment.
            unsafe { Vec::from_raw_parts(ptr, len, capacity) }
        } else {
            (0..cap).map(|_| AtomicU64::new(u64::MAX)).collect()
        }
    }

    fn with_capacity(cap_pow2: usize) -> Self {
        let cap = cap_pow2.max(16).next_power_of_two();
        Self { keys: Self::alloc_empty(cap), mask: cap - 1, shift: 64 - cap.trailing_zeros(), len: 0 }
    }

    #[inline(always)]
    fn slot_of(&self, key: u64) -> usize {
        (fast_hash_u64(key) >> self.shift) as usize
    }

    #[inline(always)]
    fn prefetch(&self, key: u64) {
        let i = self.slot_of(key);
        prefetch_read(unsafe { self.keys.as_ptr().add(i) });
    }

    #[inline(always)]
    fn contains(&self, key: u64) -> bool {
        let mut i = self.slot_of(key);
        loop {
            let k = unsafe { self.keys.get_unchecked(i).load(Ordering::Relaxed) };
            if k == u64::MAX {
                return false;
            }
            if k == key {
                return true;
            }
            i = (i + 1) & self.mask;
        }
    }

    /// Zero-atomic sequential insert using `&mut` access (`get_mut()`).
    #[inline(always)]
    fn insert_mut(&mut self, key: u64) -> bool {
        if self.len * 5 >= self.keys.len() * 3 {
            self.grow_to(self.keys.len() * 2);
        }
        let mut i = self.slot_of(key);
        loop {
            let slot = unsafe { self.keys.get_unchecked_mut(i).get_mut() };
            let k = *slot;
            if k == u64::MAX {
                *slot = key;
                self.len += 1;
                return true;
            }
            if k == key {
                return false;
            }
            i = (i + 1) & self.mask;
        }
    }

    /// Lock-free read-first concurrent insert for parallel BFS workers.
    /// Returns `Full` if linear probing exceeds 128 slots so the caller defers to main-thread grow.
    #[inline(always)]
    fn insert_concurrent(&self, key: u64) -> ConcInsert {
        let mut i = self.slot_of(key);
        let mut probes = 0u32;
        loop {
            let slot = unsafe { self.keys.get_unchecked(i) };
            let mut k = slot.load(Ordering::Relaxed);
            loop {
                if k == key {
                    return ConcInsert::AlreadySeen;
                }
                if k == u64::MAX {
                    match slot.compare_exchange_weak(u64::MAX, key, Ordering::Relaxed, Ordering::Relaxed) {
                        Ok(_) => return ConcInsert::Inserted,
                        Err(actual) => {
                            k = actual;
                            continue;
                        }
                    }
                }
                break;
            }
            probes += 1;
            if probes >= 128 {
                return ConcInsert::Full;
            }
            i = (i + 1) & self.mask;
        }
    }

    fn ensure_room(&mut self, extra_est: usize) {
        let need = self.len.saturating_add(extra_est);
        let mut cap = self.keys.len();
        let max_cap = cap.saturating_mul(4);
        while need * 5 >= cap * 3 && cap < max_cap {
            cap *= 2;
        }
        if cap > self.keys.len() {
            self.grow_to(cap);
        }
    }

    #[cold]
    fn grow_to(&mut self, cap: usize) {
        let mut old = std::mem::replace(&mut self.keys, Self::alloc_empty(cap));
        self.mask = cap - 1;
        self.shift = 64 - cap.trailing_zeros();
        for slot in old.iter_mut() {
            let k = *slot.get_mut();
            if k != u64::MAX {
                let mut i = self.slot_of(k);
                while *unsafe { self.keys.get_unchecked_mut(i).get_mut() } != u64::MAX {
                    i = (i + 1) & self.mask;
                }
                *unsafe { self.keys.get_unchecked_mut(i).get_mut() } = k;
            }
        }
    }
}

struct DirectBitSet {
    #[cfg(not(target_arch = "wasm32"))]
    words: Vec<AtomicU64>,
    #[cfg(target_arch = "wasm32")]
    words: Vec<u64>,
    len: usize,
}

impl DirectBitSet {
    fn new(bits: u32) -> Self {
        let n_states = 1usize << bits;
        let n_words = (n_states + 63) >> 6;
        #[cfg(not(target_arch = "wasm32"))]
        let words = if std::mem::size_of::<u64>() == std::mem::size_of::<AtomicU64>()
            && std::mem::align_of::<u64>() == std::mem::align_of::<AtomicU64>()
        {
            let mut v = vec![0u64; n_words];
            let ptr = v.as_mut_ptr() as *mut AtomicU64;
            let len = v.len();
            let cap = v.capacity();
            std::mem::forget(v);
            // SAFETY: Checked above that u64 and AtomicU64 have identical size and alignment.
            unsafe { Vec::from_raw_parts(ptr, len, cap) }
        } else {
            (0..n_words).map(|_| AtomicU64::new(0)).collect()
        };
        #[cfg(target_arch = "wasm32")]
        let words = vec![0u64; n_words];
        Self { words, len: 0 }
    }

    #[inline(always)]
    fn contains(&self, key: u64) -> bool {
        let idx = (key as usize) >> 6;
        let bit = 1u64 << (key & 63);
        #[cfg(not(target_arch = "wasm32"))]
        let w = unsafe { self.words.get_unchecked(idx).load(Ordering::Relaxed) };
        #[cfg(target_arch = "wasm32")]
        let w = unsafe { *self.words.get_unchecked(idx) };
        (w & bit) != 0
    }

    #[inline(always)]
    fn insert(&mut self, key: u64) -> bool {
        let idx = (key as usize) >> 6;
        let bit = 1u64 << (key & 63);
        #[cfg(not(target_arch = "wasm32"))]
        let w = unsafe { self.words.get_unchecked_mut(idx).get_mut() };
        #[cfg(target_arch = "wasm32")]
        let w = unsafe { self.words.get_unchecked_mut(idx) };
        if (*w & bit) != 0 {
            return false;
        }
        *w |= bit;
        self.len += 1;
        true
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[inline(always)]
    fn insert_concurrent(&self, key: u64) -> ConcInsert {
        let idx = (key as usize) >> 6;
        let bit = 1u64 << (key & 63);
        let slot = unsafe { self.words.get_unchecked(idx) };
        if (slot.load(Ordering::Relaxed) & bit) != 0 {
            return ConcInsert::AlreadySeen;
        }
        let prev = slot.fetch_or(bit, Ordering::Relaxed);
        if (prev & bit) != 0 {
            ConcInsert::AlreadySeen
        } else {
            ConcInsert::Inserted
        }
    }
}

enum SeenSet<W: PackedWord> {
    Hash(PackedSet<W>),
    #[cfg(not(target_arch = "wasm32"))]
    AtomicU64(AtomicU64Set),
    Direct(DirectBitSet),
}

impl<W: PackedWord> SeenSet<W> {
    #[inline(always)]
    fn prefetch(&self, key: W) {
        match self {
            SeenSet::Hash(h) => h.prefetch(key),
            #[cfg(not(target_arch = "wasm32"))]
            SeenSet::AtomicU64(a) => a.prefetch(key.to_u64()),
            SeenSet::Direct(_) => {}
        }
    }

    #[inline(always)]
    fn contains(&self, key: W) -> bool {
        match self {
            SeenSet::Hash(h) => h.contains(key),
            #[cfg(not(target_arch = "wasm32"))]
            SeenSet::AtomicU64(a) => a.contains(key.to_u64()),
            SeenSet::Direct(d) => d.contains(key.to_u64()),
        }
    }

    #[inline(always)]
    fn insert(&mut self, key: W) -> bool {
        match self {
            SeenSet::Hash(h) => h.insert(key),
            #[cfg(not(target_arch = "wasm32"))]
            SeenSet::AtomicU64(a) => a.insert_mut(key.to_u64()),
            SeenSet::Direct(d) => d.insert(key.to_u64()),
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[inline(always)]
    fn supports_concurrent(&self) -> bool {
        matches!(self, SeenSet::AtomicU64(_) | SeenSet::Direct(_))
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[inline(always)]
    fn insert_concurrent(&self, key: W) -> ConcInsert {
        match self {
            SeenSet::AtomicU64(a) => a.insert_concurrent(key.to_u64()),
            SeenSet::Direct(d) => d.insert_concurrent(key.to_u64()),
            SeenSet::Hash(_) => unreachable!(),
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn ensure_room_for_parallel(&mut self, front_len: usize) {
        if let SeenSet::AtomicU64(a) = self {
            a.ensure_room(front_len.saturating_mul(2));
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn add_len(&mut self, delta: usize) {
        match self {
            SeenSet::AtomicU64(a) => a.len += delta,
            SeenSet::Direct(d) => d.len += delta,
            SeenSet::Hash(h) => h.len += delta,
        }
    }

    fn len(&self) -> usize {
        match self {
            SeenSet::Hash(h) => h.len,
            #[cfg(not(target_arch = "wasm32"))]
            SeenSet::AtomicU64(a) => a.len,
            SeenSet::Direct(d) => d.len,
        }
    }
}

struct PackedMap<W: PackedWord> {
    keys: Vec<W>,
    vals: Vec<u32>,
    mask: usize,
    len: usize,
}

impl<W: PackedWord> PackedMap<W> {
    fn with_capacity(cap_pow2: usize) -> Self {
        let cap = cap_pow2.max(16).next_power_of_two();
        Self { keys: vec![W::EMPTY; cap], vals: vec![0; cap], mask: cap - 1, len: 0 }
    }

    #[inline(always)]
    fn get_or_insert(&mut self, key: W, new_id: u32) -> (u32, bool) {
        if self.len * 2 >= self.keys.len() {
            self.grow();
        }
        let mut i = (key.mix() as usize) & self.mask;
        loop {
            let k = unsafe { *self.keys.get_unchecked(i) };
            if k == W::EMPTY {
                unsafe {
                    *self.keys.get_unchecked_mut(i) = key;
                    *self.vals.get_unchecked_mut(i) = new_id;
                }
                self.len += 1;
                return (new_id, true);
            }
            if k == key {
                return (unsafe { *self.vals.get_unchecked(i) }, false);
            }
            i = (i + 1) & self.mask;
        }
    }

    #[cold]
    fn grow(&mut self) {
        let cap = self.keys.len() * 2;
        let ok = std::mem::replace(&mut self.keys, vec![W::EMPTY; cap]);
        let ov = std::mem::replace(&mut self.vals, vec![0; cap]);
        self.mask = cap - 1;
        for (j, k) in ok.into_iter().enumerate() {
            if k != W::EMPTY {
                let mut i = (k.mix() as usize) & self.mask;
                while self.keys[i] != W::EMPTY {
                    i = (i + 1) & self.mask;
                }
                self.keys[i] = k;
                self.vals[i] = ov[j];
            }
        }
    }
}

// ============================================================================
// 2. Value Kinds, Domains, Layout, Inference, Encode/Decode
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ValKind {
    Bool,
    Int,
    Str,
    Model,
    Tuple,
    Record,
}

fn val_kind(v: &Value) -> Option<ValKind> {
    match v {
        Value::Bool(_) => Some(ValKind::Bool),
        Value::Int(_) => Some(ValKind::Int),
        Value::Str(_) => Some(ValKind::Str),
        Value::Model(_) => Some(ValKind::Model),
        Value::Tuple(_) => Some(ValKind::Tuple),
        Value::Record(_) => Some(ValKind::Record),
        _ => None,
    }
}

fn uniform_kind(vals: &[Value]) -> Option<ValKind> {
    let first = val_kind(vals.first()?)?;
    if vals.iter().all(|v| val_kind(v) == Some(first)) {
        // Also ensure all pairs are mutually comparable without error (sort_dedup guarantees this
        // for sets, but verifying records/tuples with identical field/elem types keeps us safe).
        Some(first)
    } else {
        None
    }
}

fn all_comparable_with(elems: &[Value], v: &Value) -> bool {
    elems.iter().all(|e| compare(e, v).is_ok())
}

/// Cheap O(AST-size) upper bound on the number of elements `s.elems()` would allocate/inspect,
/// computed WITHOUT materializing any interval, product, function set, or powerset (F-05).
fn cheap_enum_cost(s: &SetV) -> Option<u64> {
    match &s.k {
        SetK::Enum(e) => Some(e.len() as u64),
        SetK::Interval(lo, hi) => {
            if *hi < *lo {
                Some(0)
            } else {
                Some(((*hi as i128) - (*lo as i128) + 1).min(u64::MAX as i128) as u64)
            }
        }
        SetK::Subset(b) => {
            let nb = cheap_enum_cost(b)?;
            if nb >= 27 {
                Some(u64::MAX)
            } else {
                Some((1u64 << nb).saturating_add(nb))
            }
        }
        SetK::FcnSet(d, r) => {
            if d.is_provably_empty() {
                return Some(1);
            }
            if r.is_provably_empty() && d.is_provably_nonempty() {
                return Some(0);
            }
            let nd = cheap_enum_cost(d)?;
            let nr = cheap_enum_cost(r)?;
            let total = if nd == 0 {
                1
            } else if nr == 0 {
                0
            } else if nr == 1 {
                1
            } else if nd > 63 {
                u64::MAX
            } else {
                nr.saturating_pow(nd as u32)
            };
            Some(total.saturating_add(nd).saturating_add(nr))
        }
        SetK::RecSet(_, ss) | SetK::Cross(ss) => {
            if ss.iter().any(|x| x.is_provably_empty()) {
                return Some(0);
            }
            let mut prod = 1u64;
            let mut sum = 0u64;
            for x in ss {
                let c = cheap_enum_cost(x)?;
                if c == 0 {
                    return Some(0);
                }
                prod = prod.saturating_mul(c);
                sum = sum.saturating_add(c);
            }
            Some(prod.saturating_add(sum))
        }
        SetK::Seq(b) => b.is_provably_empty().then_some(1),
        SetK::KSubset(k, b) => {
            if *k == 0 {
                Some(1)
            } else if *k < 0 || b.is_provably_empty() {
                Some(0)
            } else {
                None
            }
        }
        SetK::Cup(a, b) => Some(cheap_enum_cost(a)?.saturating_add(cheap_enum_cost(b)?)),
        SetK::Cap(a, b) => {
            if a.is_provably_empty() || b.is_provably_empty() {
                Some(0)
            } else if a.enumerable() {
                cheap_enum_cost(a)
            } else if b.enumerable() {
                cheap_enum_cost(b)
            } else {
                None
            }
        }
        SetK::Diff(a, _) => {
            if a.is_provably_empty() {
                Some(0)
            } else {
                cheap_enum_cost(a)
            }
        }
        SetK::Union(ss) => {
            let mut sum = 0u64;
            for x in ss {
                sum = sum.saturating_add(cheap_enum_cost(x)?);
            }
            Some(sum)
        }
        SetK::Filter(_) => s.is_provably_empty().then_some(0),
        SetK::Inf(_) | SetK::Any => None,
    }
}

/// Checks whether a constant AST expression is cheap (non-materializing) to evaluate during
/// unconfigured advisory `TypeOK` inference (F-05).
fn advisory_const_expr_safe(n: N, depth: usize, seen: &mut HashSet<usize>) -> bool {
    if depth > 16 {
        return false;
    }
    match &n.e {
        E::Num(_) | E::Str(..) | E::Bool(_) => true,
        E::Op(K::SetEnum, xs) => xs.len() <= 256 && xs.iter().all(|x| advisory_const_expr_safe(x, depth + 1, seen)),
        E::Op(K::Powerset, xs) => xs.iter().all(|x| advisory_const_expr_safe(x, depth + 1, seen)),
        E::Op(K::FnSet, xs) | E::Op(K::Cross, xs) => xs.iter().all(|x| advisory_const_expr_safe(x, depth + 1, seen)),
        E::App { args, sel: None, r, .. } => match r.get() {
            Res::Decl(d) => !d.is_var && d.subst.get().is_none(),
            Res::Def(d) => {
                let d = d.resolved();
                let nm = name_str(d.name);
                if d.builtin.get().is_some() {
                    matches!(nm.as_ref(), ".." | "+" | "-" | "*" | "BOOLEAN" | "Seq" | "Nat" | "Int" | "STRING" | "-.")
                        && args.iter().all(|a| advisory_const_expr_safe(a, depth + 1, seen))
                } else if d.inst.is_none() && d.params.is_empty() && args.is_empty() {
                    let id = d as *const Def as usize;
                    if !seen.insert(id) {
                        return false;
                    }
                    let ok = d.body.get().is_some_and(|b| advisory_const_expr_safe(b, depth + 1, seen));
                    seen.remove(&id);
                    ok
                } else {
                    false
                }
            }
            _ => false,
        },
        _ => false,
    }
}

#[derive(Clone)]
enum ScalarDom {
    Bool,
    IntRange { lo: i64, hi: i64, bits: u32 },
    Enum { vals: Vec<Value>, kind: ValKind, bits: u32 },
}

impl ScalarDom {
    fn bits(&self) -> u32 {
        match self {
            ScalarDom::Bool => 1,
            ScalarDom::IntRange { bits, .. } => *bits,
            ScalarDom::Enum { bits, .. } => *bits,
        }
    }

    fn count(&self) -> usize {
        match self {
            ScalarDom::Bool => 2,
            ScalarDom::IntRange { lo, hi, .. } => (*hi - *lo + 1) as usize,
            ScalarDom::Enum { vals, .. } => vals.len(),
        }
    }

    fn kind(&self) -> ValKind {
        match self {
            ScalarDom::Bool => ValKind::Bool,
            ScalarDom::IntRange { .. } => ValKind::Int,
            ScalarDom::Enum { kind, .. } => *kind,
        }
    }

    fn from_set(s: &SetV) -> Option<Self> {
        if has_filter_set(s) || !s.enumerable() {
            return None;
        }
        match &s.k {
            SetK::Interval(lo, hi) => {
                if *hi < *lo || *lo < i32::MIN as i64 || *hi > i32::MAX as i64 {
                    return None;
                }
                let span = (*hi as i128) - (*lo as i128) + 1;
                if span <= 0 || span > 1024 {
                    return None;
                }
                Some(ScalarDom::IntRange { lo: *lo, hi: *hi, bits: bits_for(span as u64) })
            }
            _ => {
                if cheap_enum_cost(s).is_none_or(|c| c > 1024) {
                    return None;
                }
                let elems = s.elems().ok()?;
                if elems.is_empty() || elems.len() > 256 {
                    return None;
                }
                let kind = uniform_kind(elems)?;
                match kind {
                    ValKind::Bool => {
                        if elems.len() == 2 {
                            Some(ScalarDom::Bool)
                        } else {
                            Some(ScalarDom::Enum { vals: elems.to_vec(), kind, bits: bits_for(elems.len() as u64) })
                        }
                    }
                    ValKind::Int => {
                        let lo = match elems.first()? {
                            Value::Int(i) => *i,
                            _ => return None,
                        };
                        let hi = match elems.last()? {
                            Value::Int(i) => *i,
                            _ => return None,
                        };
                        let span = (hi as i128) - (lo as i128) + 1;
                        if span == elems.len() as i128 && span <= 1024 {
                            Some(ScalarDom::IntRange { lo, hi, bits: bits_for(span as u64) })
                        } else {
                            Some(ScalarDom::Enum { vals: elems.to_vec(), kind, bits: bits_for(elems.len() as u64) })
                        }
                    }
                    ValKind::Str | ValKind::Model => {
                        Some(ScalarDom::Enum { vals: elems.to_vec(), kind, bits: bits_for(elems.len() as u64) })
                    }
                    _ => None,
                }
            }
        }
    }

    fn encode(&self, v: &Value) -> Option<u64> {
        match self {
            ScalarDom::Bool => match v {
                Value::Bool(b) => Some(*b as u64),
                _ => None,
            },
            ScalarDom::IntRange { lo, hi, .. } => match v {
                Value::Int(i) if *i >= *lo && *i <= *hi => Some((*i - *lo) as u64),
                _ => None,
            },
            ScalarDom::Enum { vals, kind, .. } => {
                if val_kind(v) != Some(*kind) {
                    return None;
                }
                bsearch(vals, v).ok()?.map(|i| i as u64)
            }
        }
    }

    fn decode(&self, code: u64) -> Value {
        match self {
            ScalarDom::Bool => Value::Bool(code != 0),
            ScalarDom::IntRange { lo, .. } => Value::Int(*lo + code as i64),
            ScalarDom::Enum { vals, .. } => vals[code as usize].clone(),
        }
    }

    fn all_values(&self) -> Vec<Value> {
        match self {
            ScalarDom::Bool => vec![Value::Bool(false), Value::Bool(true)],
            ScalarDom::IntRange { lo, hi, .. } => (*lo..=*hi).map(Value::Int).collect(),
            ScalarDom::Enum { vals, .. } => vals.clone(),
        }
    }
}

#[derive(Clone)]
struct SubsetDom {
    elems: Vec<Value>,
    elem_kind: ValKind,
    bits: u32,
    int_contig: Option<(i64, i64)>,
}

impl SubsetDom {
    fn from_set(s: &SetV) -> Option<Self> {
        if has_filter_set(s) || !s.enumerable() {
            return None;
        }
        // F-05: Check interval / cardinality bounds BEFORE calling s.elems() so huge sets
        // (such as `1..2147483647`) are rejected in O(1) without allocation.
        if let SetK::Interval(lo, hi) = &s.k {
            if *hi < *lo || *lo < i32::MIN as i64 || *hi > i32::MAX as i64 {
                return None;
            }
            let span = (*hi as i128) - (*lo as i128) + 1;
            if span <= 0 || span > 63 {
                return None;
            }
            let elems: Vec<Value> = (*lo..=*hi).map(Value::Int).collect();
            return Some(SubsetDom { elems, elem_kind: ValKind::Int, bits: span as u32, int_contig: Some((*lo, *hi)) });
        }
        if cheap_enum_cost(s).is_none_or(|c| c > 256) {
            return None;
        }
        let elems = s.elems().ok()?;
        if elems.is_empty() || elems.len() > 63 {
            return None;
        }
        let elem_kind = uniform_kind(elems)?;
        let int_contig = if elem_kind == ValKind::Int {
            let lo = match elems.first()? {
                Value::Int(i) => *i,
                _ => return None,
            };
            let hi = match elems.last()? {
                Value::Int(i) => *i,
                _ => return None,
            };
            if (hi as i128) - (lo as i128) + 1 == elems.len() as i128 {
                Some((lo, hi))
            } else {
                None
            }
        } else {
            None
        };
        Some(SubsetDom { elems: elems.to_vec(), elem_kind, bits: elems.len() as u32, int_contig })
    }

    fn index_of(&self, v: &Value) -> Result<Option<usize>, ()> {
        if val_kind(v) != Some(self.elem_kind) {
            return Err(());
        }
        match bsearch(&self.elems, v) {
            Ok(Some(i)) => Ok(Some(i)),
            Ok(None) => {
                if all_comparable_with(&self.elems, v) {
                    Ok(None)
                } else {
                    Err(())
                }
            }
            Err(_) => Err(()),
        }
    }

    fn decode(&self, mask: u64) -> Value {
        let mut out = Vec::with_capacity(mask.count_ones() as usize);
        let mut m = mask;
        while m != 0 {
            let idx = m.trailing_zeros() as usize;
            out.push(self.elems[idx].clone());
            m &= m - 1;
        }
        SetV::of(out)
    }
}

#[derive(Clone)]
struct FcnDom {
    dom: Vec<Value>,
    dom_kind: ValKind,
    val_dom: ScalarDom,
    entry_bits: u32,
    total_bits: u32,
    int_contig: Option<(i64, i64)>,
    /// Precomputed canonical FcnShape for decoding back to Value
    shape_is_tuple: bool,
    shape_rec_names: Option<Rc<Vec<StrId>>>,
    shape_dom_rc: Option<Rc<Vec<Value>>>,
}

impl FcnDom {
    fn from_sets(dom_set: &SetV, rng_set: &SetV) -> Option<Self> {
        if has_filter_set(dom_set) || !dom_set.enumerable() {
            return None;
        }
        // F-05: Check interval / cardinality bounds BEFORE calling dom_set.elems().
        if let SetK::Interval(lo, hi) = &dom_set.k {
            if *hi < *lo || *lo < i32::MIN as i64 || *hi > i32::MAX as i64 {
                return None;
            }
            let span = (*hi as i128) - (*lo as i128) + 1;
            if span <= 0 || span > 64 {
                return None;
            }
        } else if cheap_enum_cost(dom_set).is_none_or(|c| c > 256) {
            return None;
        }
        let dom = dom_set.elems().ok()?;
        if dom.is_empty() || dom.len() > 64 {
            return None;
        }
        let dom_kind = uniform_kind(dom)?;
        let val_dom = ScalarDom::from_set(rng_set)?;
        let entry_bits = val_dom.bits();
        let total_bits = (dom.len() as u32).checked_mul(entry_bits)?;
        if total_bits > 127 {
            return None;
        }
        let int_contig = if dom_kind == ValKind::Int {
            let lo = match dom.first()? {
                Value::Int(i) => *i,
                _ => return None,
            };
            let hi = match dom.last()? {
                Value::Int(i) => *i,
                _ => return None,
            };
            if (hi as i128) - (lo as i128) + 1 == dom.len() as i128 {
                Some((lo, hi))
            } else {
                None
            }
        } else {
            None
        };
        let shape = FcnShape::of(dom);
        let (shape_is_tuple, shape_rec_names, shape_dom_rc) = match shape {
            FcnShape::Tuple => (true, None, None),
            FcnShape::Record(names) => (false, Some(names), None),
            FcnShape::Fcn(d) => (false, None, Some(d)),
            FcnShape::Empty => return None,
        };
        Some(FcnDom {
            dom: dom.to_vec(),
            dom_kind,
            val_dom,
            entry_bits,
            total_bits,
            int_contig,
            shape_is_tuple,
            shape_rec_names,
            shape_dom_rc,
        })
    }

    /// Bit offset of entry `idx` within this function's bit-slice.
    /// Entry 0 is placed at the MSB so incrementing raw bits traverses TLC odometer order.
    #[inline(always)]
    fn entry_shift(&self, idx: usize) -> u32 {
        ((self.dom.len() - 1 - idx) as u32) * self.entry_bits
    }

    fn decode<W: PackedWord>(&self, s: W, var_shift: u32) -> Value {
        let emask = mask64(self.entry_bits);
        let mut vals = Vec::with_capacity(self.dom.len());
        for i in 0..self.dom.len() {
            let code = s.get_u64(var_shift + self.entry_shift(i), emask);
            vals.push(self.val_dom.decode(code));
        }
        if self.shape_is_tuple {
            Value::Tuple(TupleV::rc(vals))
        } else if let Some(names) = &self.shape_rec_names {
            Value::Record(Rc::new(RecordV::new(names.clone(), vals)))
        } else {
            Value::Fcn(Rc::new(FcnV::new(self.shape_dom_rc.as_ref().unwrap().clone(), vals)))
        }
    }
}

#[derive(Clone)]
struct SeqDom {
    elem_dom: ScalarDom,
    max_len: usize,
    len_bits: u32,
    elem_bits: u32,
    total_bits: u32,
}

impl SeqDom {
    fn new(elem_dom: ScalarDom, max_len: usize) -> Option<Self> {
        if max_len == 0 || max_len > 30 {
            return None;
        }
        let elem_bits = elem_dom.bits().max(1);
        let len_bits = bits_for((max_len + 1) as u64);
        let total_bits = len_bits.checked_add((max_len as u32).checked_mul(elem_bits)?)?;
        if total_bits > 63 {
            return None;
        }
        Some(SeqDom { elem_dom, max_len, len_bits, elem_bits, total_bits })
    }

    fn decode(&self, raw: u64) -> Value {
        let len = (raw & mask64(self.len_bits)) as usize;
        if len == 0 {
            return empty_tuple();
        }
        let emask = mask64(self.elem_bits);
        let mut vals = Vec::with_capacity(len);
        for i in 0..len {
            let code = (raw >> (self.len_bits + (i as u32) * self.elem_bits)) & emask;
            vals.push(self.elem_dom.decode(code));
        }
        Value::Tuple(TupleV::rc(vals))
    }
}

/// Checks if a SetV contains any lazy FilterSet (whose membership checks have base-set error semantics).
fn has_filter_set(s: &SetV) -> bool {
    match &s.k {
        SetK::Filter(_) => true,
        SetK::Enum(_) | SetK::Interval(..) | SetK::Inf(_) | SetK::Any => false,
        SetK::Subset(b) | SetK::Seq(b) | SetK::KSubset(_, b) => has_filter_set(b),
        SetK::FcnSet(d, r) | SetK::Cup(d, r) | SetK::Cap(d, r) | SetK::Diff(d, r) => has_filter_set(d) || has_filter_set(r),
        SetK::RecSet(_, ss) | SetK::Cross(ss) | SetK::Union(ss) => ss.iter().any(|x| has_filter_set(x)),
    }
}

#[derive(Clone)]
enum VarDom {
    Scalar(ScalarDom),
    Subset(SubsetDom),
    Fcn(FcnDom),
    Seq(SeqDom),
}

impl VarDom {
    fn bits(&self) -> u32 {
        match self {
            VarDom::Scalar(s) => s.bits(),
            VarDom::Subset(s) => s.bits,
            VarDom::Fcn(f) => f.total_bits,
            VarDom::Seq(s) => s.total_bits,
        }
    }
}

#[derive(Clone)]
struct VarInfo {
    dom: VarDom,
    shift: u32,
    bits: u32,
    /// Table index inside `Layout` (dom_id / sub_id / fcn_id / seq_id)
    table_id: usize,
}

#[derive(Clone)]
struct StateLayout {
    vars: Vec<VarInfo>,
    total_bits: u32,
    scalar_doms: Vec<ScalarDom>,
    subset_doms: Vec<SubsetDom>,
    fcn_doms: Vec<FcnDom>,
    seq_doms: Vec<SeqDom>,
}

impl StateLayout {
    fn encode_state<W: PackedWord>(&self, s: &StateRef) -> Option<W> {
        let mut word = W::ZERO;
        s.with(|vals| {
            if vals.len() < self.vars.len() {
                return None;
            }
            for (vi, info) in self.vars.iter().enumerate() {
                let v = &vals[vi];
                match &info.dom {
                    VarDom::Scalar(sd) => {
                        let code = sd.encode(v)?;
                        word = word.set_u64(info.shift, mask64(info.bits), code);
                    }
                    VarDom::Subset(sub) => {
                        let sv = match v {
                            Value::Set(s) if !has_filter_set(s) && s.enumerable() => s,
                            _ => return None,
                        };
                        if cheap_enum_cost(sv).is_none_or(|c| c > 256) {
                            return None;
                        }
                        let mut m = 0u64;
                        for elem in sv.elems().ok()? {
                            let idx = sub.index_of(elem).ok()??;
                            m |= 1u64 << idx;
                        }
                        word = word.set_u64(info.shift, mask64(info.bits), m);
                    }
                    VarDom::Fcn(fd) => {
                        let dom_e = domain_elems(v).ok()?;
                        if dom_e.len() != fd.dom.len() {
                            return None;
                        }
                        for (a, b) in dom_e.iter().zip(fd.dom.iter()) {
                            if !matches!(val_eq(a, b), Ok(true)) {
                                return None;
                            }
                        }
                        let fvals = fcn_values(v).ok()?;
                        let emask = mask64(fd.entry_bits);
                        for (idx, fv) in fvals.iter().enumerate() {
                            let code = fd.val_dom.encode(fv)?;
                            word = word.set_u64(info.shift + fd.entry_shift(idx), emask, code);
                        }
                    }
                    VarDom::Seq(sd) => {
                        let t = match v {
                            Value::Tuple(t) => t,
                            _ => return None,
                        };
                        if t.len() > sd.max_len {
                            return None;
                        }
                        let mut raw = t.len() as u64;
                        for (idx, elem) in t.iter().enumerate() {
                            let code = sd.elem_dom.encode(elem)?;
                            raw |= code << (sd.len_bits + (idx as u32) * sd.elem_bits);
                        }
                        word = word.set_u64(info.shift, mask64(info.bits), raw);
                    }
                }
            }
            Some(word)
        })
    }

    fn decode_state<W: PackedWord>(&self, w: W) -> StateRef {
        let mut vals = Vec::with_capacity(self.vars.len());
        for info in &self.vars {
            let v = match &info.dom {
                VarDom::Scalar(sd) => sd.decode(w.get_u64(info.shift, mask64(info.bits))),
                VarDom::Subset(sub) => sub.decode(w.get_u64(info.shift, mask64(info.bits))),
                VarDom::Fcn(fd) => fd.decode(w, info.shift),
                VarDom::Seq(sd) => sd.decode(w.get_u64(info.shift, mask64(info.bits))),
            };
            vals.push(v);
        }
        StateData::new(vals)
    }
}

// ---- Advisory Domain Inference ----

fn eval_const_node(ev: &Evaluator, n: N, ctx: &C) -> Option<Value> {
    if level_of(n) != 0 || impure(n, &mut HashSet::new()) {
        return None;
    }
    ev.set_state(&StateData::blank(0), None);
    ev.init_mode.set(false);
    ev.prime_depth.set(0);
    ev.call_depth.set(0);
    ev.n_assigned.set(0);
    let v = ev.eval(n, ctx).ok()?;
    if captures_ctx(&v) {
        return None;
    }
    Some(v)
}

fn plain_var_idx(n: N) -> Option<usize> {
    if let E::App { args, sel: None, r, .. } = &n.e {
        if args.is_empty() {
            if let Res::Decl(d) = r.get() {
                if d.is_var && d.idx.get() >= 0 && d.subst.get().is_none() {
                    return Some(d.idx.get() as usize);
                }
            }
        }
    }
    None
}

fn flatten_conj(n: N, stack: &mut Vec<usize>, out: &mut Vec<N>) {
    match &n.e {
        E::Op(K::And, xs) => {
            for x in xs {
                flatten_conj(x, stack, out);
            }
        }
        E::App { args, sel: None, r, .. } if args.is_empty() => {
            if let Res::Def(d) = r.get() {
                let d = d.resolved();
                let id = d as *const Def as usize;
                if d.builtin.get().is_none() && d.inst.is_none() && d.params.is_empty() && !stack.contains(&id) {
                    if let Some(b) = d.body.get() {
                        stack.push(id);
                        flatten_conj(b, stack, out);
                        stack.pop();
                        return;
                    }
                }
            }
            out.push(n);
        }
        _ => out.push(n),
    }
}

struct DomHints {
    dom: Option<VarDom>,
    seq_base: Option<ScalarDom>,
    seq_len_bound: Option<usize>,
    int_lo: Option<i64>,
    int_hi: Option<i64>,
    is_bool: bool,
    enum_vals: Vec<Value>,
}

impl Default for DomHints {
    fn default() -> Self {
        Self {
            dom: None,
            seq_base: None,
            seq_len_bound: None,
            int_lo: None,
            int_hi: None,
            is_bool: false,
            enum_vals: vec![],
        }
    }
}

fn note_int(h: &mut DomHints, x: i64) {
    h.int_lo = Some(h.int_lo.map_or(x, |a| a.min(x)));
    h.int_hi = Some(h.int_hi.map_or(x, |a| a.max(x)));
}

fn eval_dom_const_node(ev: &Evaluator, n: N, ctx: &C, advisory: bool) -> Option<Value> {
    if advisory && !advisory_const_expr_safe(n, 0, &mut HashSet::new()) {
        return None;
    }
    eval_const_node(ev, n, ctx)
}

fn collect_dom_from_pred(ev: &Evaluator, n: N, ctx: &C, hints: &mut [DomHints], advisory: bool) {
    let mut conjs = Vec::new();
    flatten_conj(n, &mut Vec::new(), &mut conjs);
    for c in conjs {
        match &c.e {
            E::Op(K::In, a) if a.len() == 2 => {
                if let Some(vi) = plain_var_idx(&a[0]) {
                    if let Some(Value::Set(sv)) = eval_dom_const_node(ev, &a[1], ctx, advisory) {
                        if has_filter_set(&sv) {
                            continue;
                        }
                        match &sv.k {
                            SetK::FcnSet(d, r) => {
                                if hints[vi].dom.is_none() {
                                    if let Some(fd) = FcnDom::from_sets(d, r) {
                                        hints[vi].dom = Some(VarDom::Fcn(fd));
                                    }
                                }
                            }
                            SetK::Subset(b) => {
                                if hints[vi].dom.is_none() {
                                    if let Some(sd) = SubsetDom::from_set(b) {
                                        hints[vi].dom = Some(VarDom::Subset(sd));
                                    }
                                }
                            }
                            SetK::Seq(b) => {
                                if hints[vi].seq_base.is_none() {
                                    hints[vi].seq_base = ScalarDom::from_set(b);
                                }
                            }
                            _ => {
                                if hints[vi].dom.is_none() {
                                    if let Some(sd) = ScalarDom::from_set(&sv) {
                                        hints[vi].dom = Some(VarDom::Scalar(sd));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            E::Op(K::Subseteq, a) if a.len() == 2 => {
                if let Some(vi) = plain_var_idx(&a[0]) {
                    if hints[vi].dom.is_none() {
                        if let Some(Value::Set(sv)) = eval_dom_const_node(ev, &a[1], ctx, advisory) {
                            if let Some(sd) = SubsetDom::from_set(&sv) {
                                hints[vi].dom = Some(VarDom::Subset(sd));
                            }
                        }
                    }
                }
            }
            E::Op(K::Eq, a) if a.len() == 2 => {
                if let Some(vi) = plain_var_idx(&a[0]) {
                    if let Some(val) = eval_dom_const_node(ev, &a[1], ctx, advisory) {
                        match &val {
                            Value::Bool(_) => hints[vi].is_bool = true,
                            Value::Int(i) => note_int(&mut hints[vi], *i),
                            Value::Str(_) | Value::Model(_) => hints[vi].enum_vals.push(val),
                            _ => {}
                        }
                    }
                }
            }
            E::App { args, sel: None, r, .. } if args.len() == 2 => {
                // Check `Len(v) <= C` or `Len(v) < C`
                if let Res::Def(d) = r.get() {
                    let d = d.resolved();
                    let op = name_str(d.name);
                    if matches!(op.as_ref(), "<=" | "<") {
                        if let E::App { args: largs, sel: None, r: lr, .. } = &args[0].e {
                            if largs.len() == 1 {
                                if let Res::Def(ld) = lr.get() {
                                    if name_str(ld.resolved().name).as_ref() == "Len" {
                                        if let Some(vi) = plain_var_idx(&largs[0]) {
                                            if let Some(Value::Int(bound)) = eval_dom_const_node(ev, &args[1], ctx, advisory) {
                                                let max_l = if op.as_ref() == "<" { bound.saturating_sub(1) } else { bound };
                                                if max_l >= 0 && max_l <= 24 {
                                                    let cur = hints[vi].seq_len_bound.unwrap_or(0);
                                                    hints[vi].seq_len_bound = Some(cur.max(max_l as usize));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            E::Quant { forall: true, bounds, body } if bounds.len() == 1 => {
                // Recognize `\A i \in 1..Len(v) : v[i] \in S` and `\A i \in DOMAIN v : v[i] \in S`
                let b = &bounds[0];
                if let (Some(names), None, Some(bset)) = (&b.names, &b.tuple, &b.set) {
                    if names.len() == 1 {
                        let idx_name = names[0];
                        let seq_vi = match &bset.e {
                            E::Op(K::Domain, da) if da.len() == 1 => plain_var_idx(&da[0]),
                            E::App { args: ra, sel: None, r: rr, .. } if ra.len() == 2 => {
                                let is_dotdot = matches!(rr.get(), Res::Def(rd) if name_str(rd.resolved().name).as_ref() == "..");
                                if is_dotdot && matches!(eval_dom_const_node(ev, &ra[0], ctx, advisory), Some(Value::Int(1))) {
                                    if let E::App { args: largs, sel: None, r: lr, .. } = &ra[1].e {
                                        if largs.len() == 1 {
                                            if let Res::Def(ld) = lr.get() {
                                                if name_str(ld.resolved().name).as_ref() == "Len" {
                                                    plain_var_idx(&largs[0])
                                                } else {
                                                    None
                                                }
                                            } else {
                                                None
                                            }
                                        } else {
                                            None
                                        }
                                    } else {
                                        None
                                    }
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        };
                        if let Some(vi) = seq_vi {
                            if hints[vi].seq_base.is_none() {
                                if let E::Op(K::In, ia) = &body.e {
                                    if ia.len() == 2 {
                                        let is_vi_idx = match &ia[0].e {
                                            E::FnApp { f, args: fargs } if fargs.len() == 1 => {
                                                plain_var_idx(f) == Some(vi)
                                                    && matches!(
                                                        &fargs[0].e,
                                                        E::App { name: an, args: aa, sel: None, r: ar, .. }
                                                        if aa.is_empty() && matches!(ar.get(), Res::Local) && *an == idx_name
                                                    )
                                            }
                                            _ => false,
                                        };
                                        if is_vi_idx {
                                            if let Some(Value::Set(sv)) = eval_dom_const_node(ev, &ia[1], ctx, advisory) {
                                                if !has_filter_set(&sv) {
                                                    hints[vi].seq_base = ScalarDom::from_set(&sv);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

fn collect_action_hints(ev: &Evaluator, n: N, ctx: &C, hints: &mut [DomHints], seen: &mut HashSet<usize>) {
    match &n.e {
        E::Op(K::Eq, a) if a.len() == 2 => {
            if let E::Op(K::Prime, p) = &a[0].e {
                if let Some(vi) = plain_var_idx(&p[0]) {
                    if let Some(val) = eval_const_node(ev, &a[1], ctx) {
                        match &val {
                            Value::Bool(_) => hints[vi].is_bool = true,
                            Value::Int(i) => note_int(&mut hints[vi], *i),
                            Value::Str(_) | Value::Model(_) => hints[vi].enum_vals.push(val),
                            _ => {}
                        }
                    }
                }
            }
        }
        E::App { args, sel: None, r, .. } => {
            if args.len() == 2 {
                if let Res::Def(d) = r.get() {
                    let d = d.resolved();
                    let op = name_str(d.name);
                    if matches!(op.as_ref(), "<" | "<=" | ">" | ">=") {
                        if let Some(vi) = plain_var_idx(&args[0]) {
                            if let Some(Value::Int(c)) = eval_const_node(ev, &args[1], ctx) {
                                note_int(&mut hints[vi], c);
                                note_int(&mut hints[vi], c.saturating_add(1));
                            }
                        }
                    }
                }
            }
            if let Res::Def(d) = r.get() {
                let d = d.resolved();
                if d.builtin.get().is_none() && d.inst.is_none() && seen.insert(d as *const Def as usize) {
                    if let Some(b) = d.body.get() {
                        collect_action_hints(ev, b, &None, hints, seen);
                    }
                }
            }
        }
        _ => {}
    }
    for_children(n, &mut |c| collect_action_hints(ev, c, ctx, hints, seen));
}

fn infer_layout(model: &Model) -> Option<StateLayout> {
    let nv = model.vars.len();
    if nv == 0 || nv > 128 {
        return None;
    }
    let mut hints: Vec<DomHints> = (0..nv).map(|_| DomHints::default()).collect();
    for inv in &model.invariants {
        collect_dom_from_pred(model.ev, inv.e, &inv.ctx, &mut hints, false);
    }
    for con in &model.constraints {
        collect_dom_from_pred(model.ev, con.e, &con.ctx, &mut hints, false);
    }
    for init in &model.inits {
        collect_dom_from_pred(model.ev, init.e, &init.ctx, &mut hints, false);
    }
    let mut seen = HashSet::new();
    for act in &model.actions {
        collect_action_hints(model.ev, act.e, &act.ctx, &mut hints, &mut seen);
    }
    // If `.cfg` omits `TypeOK` (common in reachability / property-only configs), consult any
    // pure state-level module definition named `TypeOK` / `TypeInv` / `TypeInvariant` strictly
    // as an ADVISORY hint. Soundness is preserved because every runtime write/index/append checks
    // exact bounds and bails cleanly to the general Checker on any out-of-domain value, and
    // `advisory = true` refuses to evaluate or materialize expensive/huge constant set expressions.
    let needs_more_hints = hints.iter().any(|h| h.dom.is_none() && h.seq_base.is_none());
    if needs_more_hints {
        for (nm, sym) in &model.root.syms.items {
            if !matches!(name_str(*nm).as_ref(), "TypeOK" | "TypeOk" | "TypeInv" | "TypeInvariant" | "TypeCheck") {
                continue;
            }
            if let crate::modules::Sym::Def(d) = sym {
                let d = d.resolved();
                if d.params.is_empty() && d.builtin.get().is_none() && d.inst.is_none() {
                    if let Some(b) = d.body.get() {
                        if level_of(b) <= 1 && !impure(b, &mut HashSet::new()) {
                            collect_dom_from_pred(model.ev, b, &None, &mut hints, true);
                        }
                    }
                }
            }
        }
    }

    let mut scalar_doms = Vec::new();
    let mut subset_doms = Vec::new();
    let mut fcn_doms = Vec::new();
    let mut seq_doms = Vec::new();
    let mut vars = Vec::with_capacity(nv);
    let mut total_bits = 0u32;

    for h in hints {
        let dom = if let Some(d) = h.dom {
            d
        } else if let Some(base) = h.seq_base {
            // Add +2 slack so constraint-rejected states (e.g. Len(received) == 6 when bound is 5)
            // still pack without bailing.
            let max_len = h.seq_len_bound.map(|l| l + 2).unwrap_or(6);
            VarDom::Seq(SeqDom::new(base, max_len)?)
        } else if h.is_bool && h.int_lo.is_none() && h.enum_vals.is_empty() {
            VarDom::Scalar(ScalarDom::Bool)
        } else if let (Some(lo), Some(hi)) = (h.int_lo, h.int_hi) {
            if !h.enum_vals.is_empty() || h.is_bool {
                return None;
            }
            let span = (hi as i128) - (lo as i128) + 1;
            if span <= 0 || span > 1024 {
                return None;
            }
            VarDom::Scalar(ScalarDom::IntRange { lo, hi, bits: bits_for(span as u64) })
        } else if !h.enum_vals.is_empty() {
            let vals = sort_dedup(h.enum_vals).ok()?;
            let kind = uniform_kind(&vals)?;
            let bits = bits_for(vals.len() as u64);
            VarDom::Scalar(ScalarDom::Enum { vals, kind, bits })
        } else {
            return None;
        };

        let bits = dom.bits();
        let shift = total_bits;
        total_bits = total_bits.checked_add(bits)?;
        if total_bits > 127 {
            return None;
        }
        let table_id = match &dom {
            VarDom::Scalar(sd) => {
                let id = scalar_doms.len();
                scalar_doms.push(sd.clone());
                id
            }
            VarDom::Subset(sd) => {
                let id = subset_doms.len();
                subset_doms.push(sd.clone());
                id
            }
            VarDom::Fcn(fd) => {
                let id = fcn_doms.len();
                fcn_doms.push(fd.clone());
                id
            }
            VarDom::Seq(sd) => {
                let id = seq_doms.len();
                seq_doms.push(sd.clone());
                id
            }
        };
        vars.push(VarInfo { dom, shift, bits, table_id });
    }

    Some(StateLayout { vars, total_bits, scalar_doms, subset_doms, fcn_doms, seq_doms })
}

// ============================================================================
// 3. Typed Bitpack IR (Send + Sync, Zero Rc / Heap Alloc during Eval)
// ============================================================================

#[derive(Clone)]
enum BoolExpr<W: PackedWord> {
    Const(bool),
    Bail,
    /// `((state >> pos) & 1) != 0`
    Bit(u32),
    /// `((state >> shift) & mask) == target`
    FieldEq { shift: u32, mask: u64, target: u64 },
    /// `((state >> shift) & mask) != target`
    FieldNe { shift: u32, mask: u64, target: u64 },
    /// `((state >> shift) & mask) == 0`
    FieldZero { shift: u32, mask: u64 },
    /// Compiled truth-table rule over one bit + one popcount mask (zero branches / zero pointer chasing)
    PopRule { self_bit: u32, nbr_mask: W, alive_lut: u64, dead_lut: u64 },
    Not(Box<BoolExpr<W>>),
    And(Vec<BoolExpr<W>>),
    Or(Vec<BoolExpr<W>>),
    Imp(Box<BoolExpr<W>>, Box<BoolExpr<W>>),
    Eqv(Box<BoolExpr<W>>, Box<BoolExpr<W>>),
    If(Box<BoolExpr<W>>, Box<BoolExpr<W>>, Box<BoolExpr<W>>),
    BoolEq(Box<BoolExpr<W>>, Box<BoolExpr<W>>),
    IntCmp { op: IntCmpOp, a: Box<IntExpr<W>>, b: Box<IntExpr<W>> },
    IntInRange { e: Box<IntExpr<W>>, lo: i64, hi: i64 },
    /// Fast membership in a dense small integer set: `lo <= x <= lo+63 && (mask >> (x - lo)) & 1 != 0`
    IntInBitMask { e: Box<IntExpr<W>>, lo: i64, mask: u64 },
    IntInList { e: Box<IntExpr<W>>, vals: Vec<i64> },
    EnumEq(Box<EnumExpr<W>>, Box<EnumExpr<W>>),
    EnumInMask { e: Box<EnumExpr<W>>, mask: u64 },
    SetEq(Box<SetExpr<W>>, Box<SetExpr<W>>),
    SetSubseteq(Box<SetExpr<W>>, Box<SetExpr<W>>),
    SetBitTest(Box<SetExpr<W>>, u32),
    SetHasInt { elem: Box<IntExpr<W>>, set: Box<SetExpr<W>>, lo: i64, hi: i64 },
    SetHasEnum { elem: Box<EnumExpr<W>>, set: Box<SetExpr<W>>, map: Vec<i8> },
    SeqEq(Box<SeqExpr<W>>, Box<SeqExpr<W>>),
    SeqNonEmpty(Box<SeqExpr<W>>, u64),
    FcnEq(Box<FcnExpr<W>>, Box<FcnExpr<W>>),
    /// `\A` or `\E` over integer interval `lo..=hi` binding `locals[slot]`
    QuantInt { forall: bool, lo: i64, hi: i64, slot: usize, body: Box<BoolExpr<W>> },
    /// `\A` or `\E` over index range `0..count` binding `locals[slot]`
    QuantIdx { forall: bool, count: u32, slot: usize, body: Box<BoolExpr<W>> },
    /// `\A` or `\E` over runtime Subset bitmask `set` binding element value (int or idx) into `locals[slot]`
    QuantSet { forall: bool, set: Box<SetExpr<W>>, elem_vals: Option<Vec<i64>>, slot: usize, body: Box<BoolExpr<W>> },
}

#[derive(Clone, Copy)]
enum IntCmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Clone)]
enum IntExpr<W: PackedWord> {
    Const(i64),
    Bail,
    Local(usize),
    /// `(state >> pos) & 1` as 0 or 1
    Bit(u32),
    /// `(state & mask).count_ones() as i64`
    PopCount(W),
    /// `lo + ((state >> shift) & mask) as i64`
    Field { shift: u32, mask: u64, lo: i64 },
    /// Lookup in an Enum of integers (`vals[(state >> shift) & mask]`)
    EnumTable { expr: Box<EnumExpr<W>>, vals: Vec<i64> },
    /// Dynamic index into a Fcn variable whose range is IntRange
    FcnIndexInt {
        var_shift: u32,
        dom_len: usize,
        entry_bits: u32,
        dom_lo: i64,
        dom_hi: i64,
        val_lo: i64,
        key: Box<IntExpr<W>>,
    },
    FcnIndexEnum {
        var_shift: u32,
        dom_len: usize,
        entry_bits: u32,
        val_lo: i64,
        key: Box<EnumExpr<W>>,
    },
    Neg(Box<IntExpr<W>>),
    Add(Box<IntExpr<W>>, Box<IntExpr<W>>),
    Sub(Box<IntExpr<W>>, Box<IntExpr<W>>),
    Mul(Box<IntExpr<W>>, Box<IntExpr<W>>),
    Div(Box<IntExpr<W>>, Box<IntExpr<W>>),
    Mod(Box<IntExpr<W>>, Box<IntExpr<W>>),
    If(Box<BoolExpr<W>>, Box<IntExpr<W>>, Box<IntExpr<W>>),
    SeqLen { seq: Box<SeqExpr<W>>, len_mask: u64 },
    SeqHeadInt { seq: Box<SeqExpr<W>>, len_mask: u64, len_bits: u32, elem_mask: u64, lo: i64 },
    SeqIndexInt { seq: Box<SeqExpr<W>>, len_mask: u64, len_bits: u32, elem_bits: u32, elem_mask: u64, lo: i64, idx: Box<IntExpr<W>> },
    SetCard(Box<SetExpr<W>>),
}

#[derive(Clone)]
enum EnumExpr<W: PackedWord> {
    Const(u32),
    Bail,
    Local(usize),
    Field { shift: u32, mask: u64 },
    /// Dynamic index into a Fcn variable whose range is Enum
    FcnIndexInt {
        var_shift: u32,
        dom_len: usize,
        entry_bits: u32,
        dom_lo: i64,
        dom_hi: i64,
        key: Box<IntExpr<W>>,
    },
    FcnIndexEnum {
        var_shift: u32,
        dom_len: usize,
        entry_bits: u32,
        key: Box<EnumExpr<W>>,
    },
    SeqHead { seq: Box<SeqExpr<W>>, len_mask: u64, len_bits: u32, elem_mask: u64 },
    SeqIndex { seq: Box<SeqExpr<W>>, len_mask: u64, len_bits: u32, elem_bits: u32, elem_mask: u64, idx: Box<IntExpr<W>> },
    If(Box<BoolExpr<W>>, Box<EnumExpr<W>>, Box<EnumExpr<W>>),
}

#[derive(Clone)]
enum SetExpr<W: PackedWord> {
    Const(u64),
    Bail,
    Field { shift: u32, mask: u64 },
    Union(Box<SetExpr<W>>, Box<SetExpr<W>>),
    Inter(Box<SetExpr<W>>, Box<SetExpr<W>>),
    Diff(Box<SetExpr<W>>, Box<SetExpr<W>>),
    OrBit(Box<SetExpr<W>>, u64),
    ClearBit(Box<SetExpr<W>>, u64),
    AddInt { base: Box<SetExpr<W>>, elem: Box<IntExpr<W>>, lo: i64, hi: i64 },
    RemInt { base: Box<SetExpr<W>>, elem: Box<IntExpr<W>>, lo: i64, hi: i64 },
    AddEnum { base: Box<SetExpr<W>>, elem: Box<EnumExpr<W>>, map: Vec<i8> },
    RemEnum { base: Box<SetExpr<W>>, elem: Box<EnumExpr<W>>, map: Vec<i8> },
    If(Box<BoolExpr<W>>, Box<SetExpr<W>>, Box<SetExpr<W>>),
}

#[derive(Clone)]
enum SeqExpr<W: PackedWord> {
    Const(u64),
    Bail,
    Field { shift: u32, mask: u64 },
    AppendEnum { seq: Box<SeqExpr<W>>, elem: Box<EnumExpr<W>>, max_len: usize, len_bits: u32, elem_bits: u32 },
    AppendInt { seq: Box<SeqExpr<W>>, elem: Box<IntExpr<W>>, max_len: usize, len_bits: u32, elem_bits: u32, lo: i64, hi: i64 },
    AppendBool { seq: Box<SeqExpr<W>>, elem: Box<BoolExpr<W>>, max_len: usize, len_bits: u32, elem_bits: u32 },
    Tail { seq: Box<SeqExpr<W>>, len_bits: u32, elem_bits: u32 },
    If(Box<BoolExpr<W>>, Box<SeqExpr<W>>, Box<SeqExpr<W>>),
}

#[derive(Clone)]
enum FcnEntryExpr<W: PackedWord> {
    Bool(BoolExpr<W>),
    IntRange { expr: IntExpr<W>, lo: i64, hi: i64 },
    Enum(EnumExpr<W>),
}

#[derive(Clone)]
enum FcnUpdateKey<W: PackedWord> {
    ConstIdx(usize),
    IntKey { key: IntExpr<W>, dom_lo: i64, dom_hi: i64 },
    EnumKey { key: EnumExpr<W> },
}

#[derive(Clone, Copy)]
struct PopGridCell<W: PackedWord> {
    dst_bit: u32,
    self_bit: u32,
    nbr_mask: W,
    alive_lut: u64,
    dead_lut: u64,
}

#[derive(Clone)]
enum FcnExpr<W: PackedWord> {
    Const(W),
    Bail,
    /// Full function bits shifted down to bit 0
    Var { shift: u32, mask: W },
    /// Unrolled `[p \in D |-> body(p)]`: one entry expression per domain element (in domain order 0..dom_len)
    Construct { dom_len: usize, entry_bits: u32, entries: Vec<FcnEntryExpr<W>> },
    /// Specialized contiguous boolean popcount-rule grid (`entry_bits == 1` for every entry)
    BoolPopGrid { cells: Vec<PopGridCell<W>> },
    /// `[base EXCEPT ![k1] = v1, ...]` with optional `@` local slot
    Except {
        base: Box<FcnExpr<W>>,
        dom_len: usize,
        entry_bits: u32,
        at_slot: Option<usize>,
        /// For IntRange val_dom, `at_int_lo` lets `@` be loaded as `i64` instead of raw code
        at_int_lo: Option<i64>,
        updates: Vec<(FcnUpdateKey<W>, FcnEntryExpr<W>)>,
    },
    If(Box<BoolExpr<W>>, Box<FcnExpr<W>>, Box<FcnExpr<W>>),
}

#[derive(Clone)]
enum VarExpr<W: PackedWord> {
    Bool(BoolExpr<W>),
    IntRange { expr: IntExpr<W>, lo: i64, hi: i64 },
    Enum(EnumExpr<W>),
    Subset(SetExpr<W>),
    Seq(SeqExpr<W>),
    Fcn(FcnExpr<W>),
    /// Fast in-place single-entry update of a Fcn variable (`[v EXCEPT ![const_idx] = val]`):
    /// updates ONLY `entry_bits` bits directly at `var_shift + entry_shift`!
    FcnPatchConst {
        src_var_shift: u32,
        src_mask: W,
        entry_shift: u32,
        entry_bits: u32,
        at_slot: Option<usize>,
        at_int_lo: Option<i64>,
        val: FcnEntryExpr<W>,
    },
}

#[derive(Clone)]
enum DetStep<W: PackedWord> {
    Guard(BoolExpr<W>),
    Write { shift: u32, mask: W, expr: VarExpr<W> },
    /// In-place single-field patch on `nxt` (for `[v EXCEPT ![k] = val]` on `v` itself!)
    PatchEntry {
        shift: u32,
        entry_bits: u32,
        at_slot: Option<usize>,
        at_int_lo: Option<i64>,
        val: FcnEntryExpr<W>,
    },
    /// In-place bit OR on `nxt` (for `v' = v \cup {const_elem}`)
    OrBit { bit_pos: u32 },
    /// In-place bit clear on `nxt` (for `v' = v \ {const_elem}`)
    ClearBit { bit_pos: u32 },
}

#[derive(Clone)]
enum BAction<W: PackedWord> {
    /// Pure constant bitmask transition (4 CPU instructions, zero pointer derefs!):
    /// Enabled iff `(cur & guard_mask) == guard_val`; next state is `(cur & write_keep) | write_set`.
    BitRule {
        guard_mask: W,
        guard_val: W,
        write_keep: W,
        write_set: W,
        writes_mask: u128,
        all_vars_mask: u128,
    },
    Det {
        /// Absorbed contiguous leading pure bit-guard prefix (`(cur & fast_mask) == fast_val`)
        fast_mask: W,
        fast_val: W,
        steps: Vec<DetStep<W>>,
        writes_mask: u128,
        all_vars_mask: u128,
    },
    And(Vec<BAction<W>>),
    Or(Vec<BAction<W>>),
    Guard(BoolExpr<W>),
    If(BoolExpr<W>, Box<BAction<W>>, Box<BAction<W>>),
    ExistsInt { lo: i64, hi: i64, slot: usize, body: Box<BAction<W>> },
    ExistsIdx { count: u32, slot: usize, body: Box<BAction<W>> },
    ExistsSet { set: SetExpr<W>, elem_vals: Option<Vec<i64>>, slot: usize, body: Box<BAction<W>> },
    Assign { var_idx: usize, shift: u32, mask: W, expr: VarExpr<W> },
    AssignInRange { var_idx: usize, shift: u32, mask: W, lo: u64, hi: u64 },
    AssignInVals { var_idx: usize, shift: u32, mask: W, vals: Vec<u64> },
    Unchanged { var_mask: u128, bit_mask: W, vars: Vec<(usize, u32, W)> },
}

#[derive(Clone)]
enum BInit<W: PackedWord> {
    And(Vec<BInit<W>>),
    Or(Vec<BInit<W>>),
    Guard(BoolExpr<W>),
    AssignConst { var_idx: usize, shift: u32, mask: W, val: W },
    AssignRange { var_idx: usize, shift: u32, mask: W, lo: u64, hi: u64 },
    AssignVals { var_idx: usize, shift: u32, mask: W, vals: Vec<W> },
    /// `[dom -> rng]` odometer enumeration
    AssignFcnSet { var_idx: usize, shift: u32, dom_len: usize, entry_bits: u32, codes: Vec<u64> },
}

#[derive(Clone)]
struct InvConj<W: PackedWord> {
    expr: BoolExpr<W>,
    reads: u128,
}

struct CompiledModel<W: PackedWord> {
    total_bits: u32,
    all_vars_mask: u128,
    check_deadlock: bool,
    init_states: Option<Vec<W>>,
    init_plan: Option<BInit<W>>,
    actions: Vec<BAction<W>>,
    /// Compact L1-resident `(mask, val)` fast-guard filter for every action (`(0, 0)` if unguarded).
    fast_guards: Vec<(W, W)>,
    /// Flat contiguous bitmask transition table when EVERY action is a pure `BAction::BitRule`
    flat_rules: Option<Vec<(W, W, W, W, bool)>>,
    constraints: Vec<BoolExpr<W>>,
    invariants: Vec<InvConj<W>>,
    implied_inits: Vec<BoolExpr<W>>,
    /// Per-action pre-filtered invariant conjunct indices that depend on `action_writes[ai]`
    action_invs: Vec<Vec<usize>>,
    has_constraints: bool,
    has_invariants: bool,
}

// ============================================================================
// 4. Read-Mask Computation & Evaluator for Typed IR
// ============================================================================

impl<W: PackedWord> BoolExpr<W> {
    fn reads(&self, layout: &StateLayout) -> u128 {
        match self {
            BoolExpr::Const(_) | BoolExpr::Bail => 0,
            BoolExpr::Bit(pos) => var_at_bit(layout, *pos),
            BoolExpr::FieldEq { shift, .. } | BoolExpr::FieldNe { shift, .. } | BoolExpr::FieldZero { shift, .. } => {
                var_at_bit(layout, *shift)
            }
            BoolExpr::PopRule { self_bit, nbr_mask, alive_lut, dead_lut } => {
                let mut m = vars_in_mask(layout, *nbr_mask);
                if alive_lut != dead_lut {
                    m |= var_at_bit(layout, *self_bit);
                }
                m
            }
            BoolExpr::Not(x) => x.reads(layout),
            BoolExpr::And(xs) | BoolExpr::Or(xs) => xs.iter().fold(0, |a, x| a | x.reads(layout)),
            BoolExpr::Imp(a, b) | BoolExpr::Eqv(a, b) | BoolExpr::BoolEq(a, b) => a.reads(layout) | b.reads(layout),
            BoolExpr::If(c, t, e) => c.reads(layout) | t.reads(layout) | e.reads(layout),
            BoolExpr::IntCmp { a, b, .. } => a.reads(layout) | b.reads(layout),
            BoolExpr::IntInRange { e, .. } | BoolExpr::IntInBitMask { e, .. } | BoolExpr::IntInList { e, .. } => e.reads(layout),
            BoolExpr::EnumEq(a, b) => a.reads(layout) | b.reads(layout),
            BoolExpr::EnumInMask { e, .. } => e.reads(layout),
            BoolExpr::SetEq(a, b) | BoolExpr::SetSubseteq(a, b) => a.reads(layout) | b.reads(layout),
            BoolExpr::SetBitTest(s, _) => s.reads(layout),
            BoolExpr::SetHasInt { elem, set, .. } => elem.reads(layout) | set.reads(layout),
            BoolExpr::SetHasEnum { elem, set, .. } => elem.reads(layout) | set.reads(layout),
            BoolExpr::SeqEq(a, b) => a.reads(layout) | b.reads(layout),
            BoolExpr::SeqNonEmpty(s, _) => s.reads(layout),
            BoolExpr::FcnEq(a, b) => a.reads(layout) | b.reads(layout),
            BoolExpr::QuantInt { body, .. } | BoolExpr::QuantIdx { body, .. } => body.reads(layout),
            BoolExpr::QuantSet { set, body, .. } => set.reads(layout) | body.reads(layout),
        }
    }

    #[inline]
    fn eval(&self, s: W, locals: &mut [u64; 16]) -> BR<bool> {
        match self {
            BoolExpr::Const(b) => Ok(*b),
            BoolExpr::Bail => Err(Bail),
            BoolExpr::Bit(pos) => Ok(s.bit_test(*pos)),
            BoolExpr::FieldEq { shift, mask, target } => Ok(s.get_u64(*shift, *mask) == *target),
            BoolExpr::FieldNe { shift, mask, target } => Ok(s.get_u64(*shift, *mask) != *target),
            BoolExpr::FieldZero { shift, mask } => Ok(s.get_u64(*shift, *mask) == 0),
            BoolExpr::PopRule { self_bit, nbr_mask, alive_lut, dead_lut } => {
                let cnt = s.mask_popcnt(*nbr_mask);
                let lut = if s.bit_test(*self_bit) { *alive_lut } else { *dead_lut };
                Ok(((lut >> cnt) & 1) != 0)
            }
            BoolExpr::Not(x) => Ok(!x.eval(s, locals)?),
            BoolExpr::And(xs) => {
                for x in xs {
                    if !x.eval(s, locals)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            BoolExpr::Or(xs) => {
                for x in xs {
                    if x.eval(s, locals)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            BoolExpr::Imp(a, b) => Ok(!a.eval(s, locals)? || b.eval(s, locals)?),
            BoolExpr::Eqv(a, b) => Ok(a.eval(s, locals)? == b.eval(s, locals)?),
            BoolExpr::If(c, t, e) => if c.eval(s, locals)? { t.eval(s, locals) } else { e.eval(s, locals) },
            BoolExpr::BoolEq(a, b) => Ok(a.eval(s, locals)? == b.eval(s, locals)?),
            BoolExpr::IntCmp { op, a, b } => {
                let x = a.eval(s, locals)?;
                let y = b.eval(s, locals)?;
                Ok(match op {
                    IntCmpOp::Eq => x == y,
                    IntCmpOp::Ne => x != y,
                    IntCmpOp::Lt => x < y,
                    IntCmpOp::Le => x <= y,
                    IntCmpOp::Gt => x > y,
                    IntCmpOp::Ge => x >= y,
                })
            }
            BoolExpr::IntInRange { e, lo, hi } => {
                let x = e.eval(s, locals)?;
                Ok(x >= *lo && x <= *hi)
            }
            BoolExpr::IntInBitMask { e, lo, mask } => {
                let x = e.eval(s, locals)?;
                let d = x.wrapping_sub(*lo);
                Ok((0..64).contains(&d) && ((*mask >> (d as u32)) & 1) != 0)
            }
            BoolExpr::IntInList { e, vals } => {
                let x = e.eval(s, locals)?;
                Ok(vals.binary_search(&x).is_ok())
            }
            BoolExpr::EnumEq(a, b) => Ok(a.eval(s, locals)? == b.eval(s, locals)?),
            BoolExpr::EnumInMask { e, mask } => {
                let c = e.eval(s, locals)?;
                Ok(c < 64 && ((*mask >> c) & 1) != 0)
            }
            BoolExpr::SetEq(a, b) => Ok(a.eval(s, locals)? == b.eval(s, locals)?),
            BoolExpr::SetSubseteq(a, b) => {
                let x = a.eval(s, locals)?;
                let y = b.eval(s, locals)?;
                Ok((x & !y) == 0)
            }
            BoolExpr::SetBitTest(set, bit) => Ok(((set.eval(s, locals)? >> *bit) & 1) != 0),
            BoolExpr::SetHasInt { elem, set, lo, hi } => {
                let x = elem.eval(s, locals)?;
                let m = set.eval(s, locals)?;
                Ok(x >= *lo && x <= *hi && ((m >> ((x - *lo) as u32)) & 1) != 0)
            }
            BoolExpr::SetHasEnum { elem, set, map } => {
                let c = elem.eval(s, locals)? as usize;
                let m = set.eval(s, locals)?;
                let bit = *map.get(c).ok_or(Bail)?;
                Ok(bit >= 0 && ((m >> (bit as u32)) & 1) != 0)
            }
            BoolExpr::SeqEq(a, b) => Ok(a.eval(s, locals)? == b.eval(s, locals)?),
            BoolExpr::SeqNonEmpty(seq, len_mask) => Ok((seq.eval(s, locals)? & *len_mask) != 0),
            BoolExpr::FcnEq(a, b) => Ok(a.eval(s, locals)? == b.eval(s, locals)?),
            BoolExpr::QuantInt { forall, lo, hi, slot, body } => {
                let prev = locals[*slot];
                for x in *lo..=*hi {
                    locals[*slot] = x as u64;
                    let r = body.eval(s, locals)?;
                    if r != *forall {
                        locals[*slot] = prev;
                        return Ok(!*forall);
                    }
                }
                locals[*slot] = prev;
                Ok(*forall)
            }
            BoolExpr::QuantIdx { forall, count, slot, body } => {
                let prev = locals[*slot];
                for i in 0..*count {
                    locals[*slot] = i as u64;
                    let r = body.eval(s, locals)?;
                    if r != *forall {
                        locals[*slot] = prev;
                        return Ok(!*forall);
                    }
                }
                locals[*slot] = prev;
                Ok(*forall)
            }
            BoolExpr::QuantSet { forall, set, elem_vals, slot, body } => {
                let mut m = set.eval(s, locals)?;
                let prev = locals[*slot];
                while m != 0 {
                    let idx = m.trailing_zeros() as usize;
                    m &= m - 1;
                    locals[*slot] = match elem_vals {
                        Some(vs) => vs[idx] as u64,
                        None => idx as u64,
                    };
                    let r = body.eval(s, locals)?;
                    if r != *forall {
                        locals[*slot] = prev;
                        return Ok(!*forall);
                    }
                }
                locals[*slot] = prev;
                Ok(*forall)
            }
        }
    }
}

impl<W: PackedWord> IntExpr<W> {
    fn reads(&self, layout: &StateLayout) -> u128 {
        match self {
            IntExpr::Const(_) | IntExpr::Bail | IntExpr::Local(_) => 0,
            IntExpr::Bit(pos) => var_at_bit(layout, *pos),
            IntExpr::PopCount(mask) => vars_in_mask(layout, *mask),
            IntExpr::Field { shift, .. } => var_at_bit(layout, *shift),
            IntExpr::EnumTable { expr, .. } => expr.reads(layout),
            IntExpr::FcnIndexInt { var_shift, key, .. } => var_at_bit(layout, *var_shift) | key.reads(layout),
            IntExpr::FcnIndexEnum { var_shift, key, .. } => var_at_bit(layout, *var_shift) | key.reads(layout),
            IntExpr::Neg(x) => x.reads(layout),
            IntExpr::Add(a, b) | IntExpr::Sub(a, b) | IntExpr::Mul(a, b) | IntExpr::Div(a, b) | IntExpr::Mod(a, b) => {
                a.reads(layout) | b.reads(layout)
            }
            IntExpr::If(c, t, e) => c.reads(layout) | t.reads(layout) | e.reads(layout),
            IntExpr::SeqLen { seq, .. } | IntExpr::SeqHeadInt { seq, .. } => seq.reads(layout),
            IntExpr::SeqIndexInt { seq, idx, .. } => seq.reads(layout) | idx.reads(layout),
            IntExpr::SetCard(s) => s.reads(layout),
        }
    }

    #[inline]
    fn eval(&self, s: W, locals: &mut [u64; 16]) -> BR<i64> {
        match self {
            IntExpr::Const(v) => Ok(*v),
            IntExpr::Bail => Err(Bail),
            IntExpr::Local(slot) => Ok(locals[*slot] as i64),
            IntExpr::Bit(pos) => Ok(s.bit_test(*pos) as i64),
            IntExpr::PopCount(mask) => Ok(s.mask_popcnt(*mask) as i64),
            IntExpr::Field { shift, mask, lo } => Ok(*lo + s.get_u64(*shift, *mask) as i64),
            IntExpr::EnumTable { expr, vals } => {
                let c = expr.eval(s, locals)? as usize;
                vals.get(c).copied().ok_or(Bail)
            }
            IntExpr::FcnIndexInt { var_shift, dom_len, entry_bits, dom_lo, dom_hi, val_lo, key } => {
                let k = key.eval(s, locals)?;
                if k < *dom_lo || k > *dom_hi {
                    return Err(Bail);
                }
                let idx = (k - *dom_lo) as usize;
                let eshift = ((*dom_len - 1 - idx) as u32) * *entry_bits;
                let raw = s.get_u64(*var_shift + eshift, mask64(*entry_bits));
                Ok(*val_lo + raw as i64)
            }
            IntExpr::FcnIndexEnum { var_shift, dom_len, entry_bits, val_lo, key } => {
                let idx = key.eval(s, locals)? as usize;
                if idx >= *dom_len {
                    return Err(Bail);
                }
                let eshift = ((*dom_len - 1 - idx) as u32) * *entry_bits;
                let raw = s.get_u64(*var_shift + eshift, mask64(*entry_bits));
                Ok(*val_lo + raw as i64)
            }
            IntExpr::Neg(x) => {
                let r = x.eval(s, locals)?.checked_neg().ok_or(Bail)?;
                check_i32(r)
            }
            IntExpr::Add(a, b) => {
                let r = a.eval(s, locals)?.checked_add(b.eval(s, locals)?).ok_or(Bail)?;
                check_i32(r)
            }
            IntExpr::Sub(a, b) => {
                let r = a.eval(s, locals)?.checked_sub(b.eval(s, locals)?).ok_or(Bail)?;
                check_i32(r)
            }
            IntExpr::Mul(a, b) => {
                let r = a.eval(s, locals)?.checked_mul(b.eval(s, locals)?).ok_or(Bail)?;
                check_i32(r)
            }
            IntExpr::Div(a, b) => {
                let x = a.eval(s, locals)?;
                let y = b.eval(s, locals)?;
                if y == 0 {
                    return Err(Bail);
                }
                let q = x.checked_div(y).ok_or(Bail)?;
                let rem = x.checked_rem(y).ok_or(Bail)?;
                let r = if rem != 0 && ((x < 0) != (y < 0)) { q.checked_sub(1).ok_or(Bail)? } else { q };
                check_i32(r)
            }
            IntExpr::Mod(a, b) => {
                let x = a.eval(s, locals)?;
                let y = b.eval(s, locals)?;
                if y <= 0 {
                    return Err(Bail);
                }
                let r = x % y;
                Ok(if r < 0 { r + y } else { r })
            }
            IntExpr::If(c, t, e) => if c.eval(s, locals)? { t.eval(s, locals) } else { e.eval(s, locals) },
            IntExpr::SeqLen { seq, len_mask } => Ok((seq.eval(s, locals)? & *len_mask) as i64),
            IntExpr::SeqHeadInt { seq, len_mask, len_bits, elem_mask, lo } => {
                let raw = seq.eval(s, locals)?;
                if (raw & *len_mask) == 0 {
                    return Err(Bail);
                }
                let code = (raw >> *len_bits) & *elem_mask;
                Ok(*lo + code as i64)
            }
            IntExpr::SeqIndexInt { seq, len_mask, len_bits, elem_bits, elem_mask, lo, idx } => {
                let raw = seq.eval(s, locals)?;
                let len = (raw & *len_mask) as i64;
                let i = idx.eval(s, locals)?;
                if i < 1 || i > len {
                    return Err(Bail);
                }
                let code = (raw >> (*len_bits + ((i - 1) as u32) * *elem_bits)) & *elem_mask;
                Ok(*lo + code as i64)
            }
            IntExpr::SetCard(set) => Ok(set.eval(s, locals)?.count_ones() as i64),
        }
    }
}

#[inline(always)]
fn check_i32(r: i64) -> BR<i64> {
    if (-2_147_483_648..=2_147_483_647).contains(&r) {
        Ok(r)
    } else {
        Err(Bail)
    }
}

impl<W: PackedWord> EnumExpr<W> {
    fn reads(&self, layout: &StateLayout) -> u128 {
        match self {
            EnumExpr::Const(_) | EnumExpr::Bail | EnumExpr::Local(_) => 0,
            EnumExpr::Field { shift, .. } => var_at_bit(layout, *shift),
            EnumExpr::FcnIndexInt { var_shift, key, .. } => var_at_bit(layout, *var_shift) | key.reads(layout),
            EnumExpr::FcnIndexEnum { var_shift, key, .. } => var_at_bit(layout, *var_shift) | key.reads(layout),
            EnumExpr::SeqHead { seq, .. } => seq.reads(layout),
            EnumExpr::SeqIndex { seq, idx, .. } => seq.reads(layout) | idx.reads(layout),
            EnumExpr::If(c, t, e) => c.reads(layout) | t.reads(layout) | e.reads(layout),
        }
    }

    #[inline]
    fn eval(&self, s: W, locals: &mut [u64; 16]) -> BR<u32> {
        match self {
            EnumExpr::Const(c) => Ok(*c),
            EnumExpr::Bail => Err(Bail),
            EnumExpr::Local(slot) => Ok(locals[*slot] as u32),
            EnumExpr::Field { shift, mask } => Ok(s.get_u64(*shift, *mask) as u32),
            EnumExpr::FcnIndexInt { var_shift, dom_len, entry_bits, dom_lo, dom_hi, key } => {
                let k = key.eval(s, locals)?;
                if k < *dom_lo || k > *dom_hi {
                    return Err(Bail);
                }
                let idx = (k - *dom_lo) as usize;
                let eshift = ((*dom_len - 1 - idx) as u32) * *entry_bits;
                Ok(s.get_u64(*var_shift + eshift, mask64(*entry_bits)) as u32)
            }
            EnumExpr::FcnIndexEnum { var_shift, dom_len, entry_bits, key } => {
                let idx = key.eval(s, locals)? as usize;
                if idx >= *dom_len {
                    return Err(Bail);
                }
                let eshift = ((*dom_len - 1 - idx) as u32) * *entry_bits;
                Ok(s.get_u64(*var_shift + eshift, mask64(*entry_bits)) as u32)
            }
            EnumExpr::SeqHead { seq, len_mask, len_bits, elem_mask } => {
                let raw = seq.eval(s, locals)?;
                if (raw & *len_mask) == 0 {
                    return Err(Bail);
                }
                Ok(((raw >> *len_bits) & *elem_mask) as u32)
            }
            EnumExpr::SeqIndex { seq, len_mask, len_bits, elem_bits, elem_mask, idx } => {
                let raw = seq.eval(s, locals)?;
                let len = (raw & *len_mask) as i64;
                let i = idx.eval(s, locals)?;
                if i < 1 || i > len {
                    return Err(Bail);
                }
                Ok(((raw >> (*len_bits + ((i - 1) as u32) * *elem_bits)) & *elem_mask) as u32)
            }
            EnumExpr::If(c, t, e) => if c.eval(s, locals)? { t.eval(s, locals) } else { e.eval(s, locals) },
        }
    }
}

impl<W: PackedWord> SetExpr<W> {
    fn reads(&self, layout: &StateLayout) -> u128 {
        match self {
            SetExpr::Const(_) | SetExpr::Bail => 0,
            SetExpr::Field { shift, .. } => var_at_bit(layout, *shift),
            SetExpr::Union(a, b) | SetExpr::Inter(a, b) | SetExpr::Diff(a, b) => a.reads(layout) | b.reads(layout),
            SetExpr::OrBit(a, _) | SetExpr::ClearBit(a, _) => a.reads(layout),
            SetExpr::AddInt { base, elem, .. } | SetExpr::RemInt { base, elem, .. } => base.reads(layout) | elem.reads(layout),
            SetExpr::AddEnum { base, elem, .. } | SetExpr::RemEnum { base, elem, .. } => base.reads(layout) | elem.reads(layout),
            SetExpr::If(c, t, e) => c.reads(layout) | t.reads(layout) | e.reads(layout),
        }
    }

    #[inline]
    fn eval(&self, s: W, locals: &mut [u64; 16]) -> BR<u64> {
        match self {
            SetExpr::Const(m) => Ok(*m),
            SetExpr::Bail => Err(Bail),
            SetExpr::Field { shift, mask } => Ok(s.get_u64(*shift, *mask)),
            SetExpr::Union(a, b) => Ok(a.eval(s, locals)? | b.eval(s, locals)?),
            SetExpr::Inter(a, b) => Ok(a.eval(s, locals)? & b.eval(s, locals)?),
            SetExpr::Diff(a, b) => Ok(a.eval(s, locals)? & !b.eval(s, locals)?),
            SetExpr::OrBit(a, bit) => Ok(a.eval(s, locals)? | *bit),
            SetExpr::ClearBit(a, bit) => Ok(a.eval(s, locals)? & !*bit),
            SetExpr::AddInt { base, elem, lo, hi } => {
                let m = base.eval(s, locals)?;
                let x = elem.eval(s, locals)?;
                if x < *lo || x > *hi {
                    return Err(Bail);
                }
                Ok(m | (1u64 << ((x - *lo) as u32)))
            }
            SetExpr::RemInt { base, elem, lo, hi } => {
                let m = base.eval(s, locals)?;
                let x = elem.eval(s, locals)?;
                if x >= *lo && x <= *hi {
                    Ok(m & !(1u64 << ((x - *lo) as u32)))
                } else {
                    Ok(m)
                }
            }
            SetExpr::AddEnum { base, elem, map } => {
                let m = base.eval(s, locals)?;
                let c = elem.eval(s, locals)? as usize;
                let bit = *map.get(c).ok_or(Bail)?;
                if bit < 0 {
                    return Err(Bail);
                }
                Ok(m | (1u64 << (bit as u32)))
            }
            SetExpr::RemEnum { base, elem, map } => {
                let m = base.eval(s, locals)?;
                let c = elem.eval(s, locals)? as usize;
                let bit = *map.get(c).ok_or(Bail)?;
                if bit >= 0 {
                    Ok(m & !(1u64 << (bit as u32)))
                } else {
                    Ok(m)
                }
            }
            SetExpr::If(c, t, e) => if c.eval(s, locals)? { t.eval(s, locals) } else { e.eval(s, locals) },
        }
    }
}

impl<W: PackedWord> SeqExpr<W> {
    fn reads(&self, layout: &StateLayout) -> u128 {
        match self {
            SeqExpr::Const(_) | SeqExpr::Bail => 0,
            SeqExpr::Field { shift, .. } => var_at_bit(layout, *shift),
            SeqExpr::AppendEnum { seq, elem, .. } => seq.reads(layout) | elem.reads(layout),
            SeqExpr::AppendInt { seq, elem, .. } => seq.reads(layout) | elem.reads(layout),
            SeqExpr::AppendBool { seq, elem, .. } => seq.reads(layout) | elem.reads(layout),
            SeqExpr::Tail { seq, .. } => seq.reads(layout),
            SeqExpr::If(c, t, e) => c.reads(layout) | t.reads(layout) | e.reads(layout),
        }
    }

    #[inline]
    fn eval(&self, s: W, locals: &mut [u64; 16]) -> BR<u64> {
        match self {
            SeqExpr::Const(raw) => Ok(*raw),
            SeqExpr::Bail => Err(Bail),
            SeqExpr::Field { shift, mask } => Ok(s.get_u64(*shift, *mask)),
            SeqExpr::AppendEnum { seq, elem, max_len, len_bits, elem_bits } => {
                let raw = seq.eval(s, locals)?;
                let code = elem.eval(s, locals)? as u64;
                let lmask = mask64(*len_bits);
                let len = (raw & lmask) as usize;
                if len >= *max_len {
                    return Err(Bail);
                }
                let shift = *len_bits + (len as u32) * *elem_bits;
                Ok((raw & !lmask) | ((len + 1) as u64) | (code << shift))
            }
            SeqExpr::AppendInt { seq, elem, max_len, len_bits, elem_bits, lo, hi } => {
                let raw = seq.eval(s, locals)?;
                let x = elem.eval(s, locals)?;
                if x < *lo || x > *hi {
                    return Err(Bail);
                }
                let code = (x - *lo) as u64;
                let lmask = mask64(*len_bits);
                let len = (raw & lmask) as usize;
                if len >= *max_len {
                    return Err(Bail);
                }
                let shift = *len_bits + (len as u32) * *elem_bits;
                Ok((raw & !lmask) | ((len + 1) as u64) | (code << shift))
            }
            SeqExpr::AppendBool { seq, elem, max_len, len_bits, elem_bits } => {
                let raw = seq.eval(s, locals)?;
                let b = elem.eval(s, locals)? as u64;
                let lmask = mask64(*len_bits);
                let len = (raw & lmask) as usize;
                if len >= *max_len {
                    return Err(Bail);
                }
                let shift = *len_bits + (len as u32) * *elem_bits;
                Ok((raw & !lmask) | ((len + 1) as u64) | (b << shift))
            }
            SeqExpr::Tail { seq, len_bits, elem_bits } => {
                let raw = seq.eval(s, locals)?;
                let lmask = mask64(*len_bits);
                let len = raw & lmask;
                if len == 0 {
                    return Err(Bail);
                }
                let new_elems = raw >> (*len_bits + *elem_bits);
                Ok((len - 1) | (new_elems << *len_bits))
            }
            SeqExpr::If(c, t, e) => if c.eval(s, locals)? { t.eval(s, locals) } else { e.eval(s, locals) },
        }
    }
}

impl<W: PackedWord> FcnEntryExpr<W> {
    fn reads(&self, layout: &StateLayout) -> u128 {
        match self {
            FcnEntryExpr::Bool(b) => b.reads(layout),
            FcnEntryExpr::IntRange { expr, .. } => expr.reads(layout),
            FcnEntryExpr::Enum(e) => e.reads(layout),
        }
    }

    #[inline(always)]
    fn eval(&self, s: W, locals: &mut [u64; 16]) -> BR<u64> {
        match self {
            FcnEntryExpr::Bool(b) => Ok(b.eval(s, locals)? as u64),
            FcnEntryExpr::IntRange { expr, lo, hi } => {
                let x = expr.eval(s, locals)?;
                if x < *lo || x > *hi {
                    return Err(Bail);
                }
                Ok((x - *lo) as u64)
            }
            FcnEntryExpr::Enum(e) => Ok(e.eval(s, locals)? as u64),
        }
    }
}

impl<W: PackedWord> FcnExpr<W> {
    fn reads(&self, layout: &StateLayout) -> u128 {
        match self {
            FcnExpr::Const(_) | FcnExpr::Bail => 0,
            FcnExpr::Var { shift, .. } => var_at_bit(layout, *shift),
            FcnExpr::Construct { entries, .. } => entries.iter().fold(0, |a, e| a | e.reads(layout)),
            FcnExpr::BoolPopGrid { cells } => {
                let mut m = 0u128;
                for c in cells {
                    m |= vars_in_mask(layout, c.nbr_mask);
                    if c.alive_lut != c.dead_lut {
                        m |= var_at_bit(layout, c.self_bit);
                    }
                }
                m
            }
            FcnExpr::Except { base, updates, .. } => {
                let mut m = base.reads(layout);
                for (k, v) in updates {
                    m |= match k {
                        FcnUpdateKey::ConstIdx(_) => 0,
                        FcnUpdateKey::IntKey { key, .. } => key.reads(layout),
                        FcnUpdateKey::EnumKey { key } => key.reads(layout),
                    };
                    m |= v.reads(layout);
                }
                m
            }
            FcnExpr::If(c, t, e) => c.reads(layout) | t.reads(layout) | e.reads(layout),
        }
    }

    #[inline]
    fn eval(&self, s: W, locals: &mut [u64; 16]) -> BR<W> {
        match self {
            FcnExpr::Const(w) => Ok(*w),
            FcnExpr::Bail => Err(Bail),
            FcnExpr::Var { shift, mask } => Ok(s.shr(*shift).bitand(*mask)),
            FcnExpr::Construct { dom_len, entry_bits, entries } => {
                let mut out = W::ZERO;
                let emask = mask64(*entry_bits);
                for (i, e) in entries.iter().enumerate() {
                    let code = e.eval(s, locals)?;
                    let eshift = ((*dom_len - 1 - i) as u32) * *entry_bits;
                    out = out.set_u64(eshift, emask, code);
                }
                Ok(out)
            }
            FcnExpr::BoolPopGrid { cells } => {
                let mut out = W::ZERO;
                for c in cells {
                    let cnt = s.mask_popcnt(c.nbr_mask);
                    let lut = if s.bit_test(c.self_bit) { c.alive_lut } else { c.dead_lut };
                    if ((lut >> cnt) & 1) != 0 {
                        out = out.set_bit(c.dst_bit);
                    }
                }
                Ok(out)
            }
            FcnExpr::Except { base, dom_len, entry_bits, at_slot, at_int_lo, updates } => {
                let mut cur = base.eval(s, locals)?;
                let emask = mask64(*entry_bits);
                for (k, val_e) in updates {
                    let idx = match k {
                        FcnUpdateKey::ConstIdx(i) => *i,
                        FcnUpdateKey::IntKey { key, dom_lo, dom_hi } => {
                            let kv = key.eval(s, locals)?;
                            if kv < *dom_lo || kv > *dom_hi {
                                return Err(Bail);
                            }
                            (kv - *dom_lo) as usize
                        }
                        FcnUpdateKey::EnumKey { key } => {
                            let kv = key.eval(s, locals)? as usize;
                            if kv >= *dom_len {
                                return Err(Bail);
                            }
                            kv
                        }
                    };
                    let eshift = ((*dom_len - 1 - idx) as u32) * *entry_bits;
                    let saved = if let Some(slot) = *at_slot {
                        let prev = locals[slot];
                        let old_raw = cur.get_u64(eshift, emask);
                        locals[slot] = match *at_int_lo {
                            Some(lo) => (lo + old_raw as i64) as u64,
                            None => old_raw,
                        };
                        Some((slot, prev))
                    } else {
                        None
                    };
                    let nv = val_e.eval(s, locals);
                    if let Some((slot, prev)) = saved {
                        locals[slot] = prev;
                    }
                    cur = cur.set_u64(eshift, emask, nv?);
                }
                Ok(cur)
            }
            FcnExpr::If(c, t, e) => if c.eval(s, locals)? { t.eval(s, locals) } else { e.eval(s, locals) },
        }
    }
}

impl<W: PackedWord> VarExpr<W> {
    #[inline]
    fn eval(&self, s: W, locals: &mut [u64; 16]) -> BR<W> {
        match self {
            VarExpr::Bool(b) => Ok(W::from_u64(b.eval(s, locals)? as u64)),
            VarExpr::IntRange { expr, lo, hi } => {
                let x = expr.eval(s, locals)?;
                if x < *lo || x > *hi {
                    return Err(Bail);
                }
                Ok(W::from_u64((x - *lo) as u64))
            }
            VarExpr::Enum(e) => Ok(W::from_u64(e.eval(s, locals)? as u64)),
            VarExpr::Subset(se) => Ok(W::from_u64(se.eval(s, locals)?)),
            VarExpr::Seq(se) => Ok(W::from_u64(se.eval(s, locals)?)),
            VarExpr::Fcn(fe) => fe.eval(s, locals),
            VarExpr::FcnPatchConst { src_var_shift, src_mask, entry_shift, entry_bits, at_slot, at_int_lo, val } => {
                let cur = s.shr(*src_var_shift).bitand(*src_mask);
                let emask = mask64(*entry_bits);
                let saved = if let Some(slot) = *at_slot {
                    let prev = locals[slot];
                    let old_raw = cur.get_u64(*entry_shift, emask);
                    locals[slot] = match *at_int_lo {
                        Some(lo) => (lo + old_raw as i64) as u64,
                        None => old_raw,
                    };
                    Some((slot, prev))
                } else {
                    None
                };
                let nv = val.eval(s, locals);
                if let Some((slot, prev)) = saved {
                    locals[slot] = prev;
                }
                Ok(cur.set_u64(*entry_shift, emask, nv?))
            }
        }
    }
}

fn var_at_bit(layout: &StateLayout, bit: u32) -> u128 {
    for (vi, info) in layout.vars.iter().enumerate() {
        if bit >= info.shift && bit < info.shift + info.bits {
            return 1u128 << vi;
        }
    }
    u128::MAX
}

fn vars_in_mask<W: PackedWord>(layout: &StateLayout, mask: W) -> u128 {
    let mut r = 0u128;
    for (vi, info) in layout.vars.iter().enumerate() {
        let vm = word_mask::<W>(info.bits).shl(info.shift);
        if mask.bitand(vm) != W::ZERO {
            r |= 1u128 << vi;
        }
    }
    r
}

fn word_mask<W: PackedWord>(bits: u32) -> W {
    if bits == 0 {
        W::ZERO
    } else if bits >= 128 {
        W::EMPTY
    } else {
        W::from_u128_lossy((1u128 << bits) - 1)
    }
}

// ============================================================================
// 5. Partial-Evaluation Compiler (`BpComp<W>`)
// ============================================================================

#[derive(Clone)]
enum ScopeBind {
    Const(Value),
    IntSlot(usize),
    EnumSlot { slot: usize, dom_id: usize },
    /// By-name parameter or zero-arg LET definition
    Thk { node: N, scope: Rc<BScope> },
    /// LET operator with parameters
    LetOp { def: &'static DefNode, head: Rc<BScope> },
    /// `@` inside EXCEPT
    At { slot: usize, dom: ScalarDom, dom_id: usize },
}

enum BScope {
    Empty,
    Bind { name: Name, bind: ScopeBind, next: Rc<BScope> },
    At { bind: ScopeBind, next: Rc<BScope> },
}

impl BScope {
    fn push(next: &Rc<Self>, name: Name, bind: ScopeBind) -> Rc<Self> {
        Rc::new(BScope::Bind { name, bind, next: next.clone() })
    }
    fn push_at(next: &Rc<Self>, bind: ScopeBind) -> Rc<Self> {
        Rc::new(BScope::At { bind, next: next.clone() })
    }
    fn lookup(&self, target: Name) -> Option<ScopeBind> {
        let mut cur = self;
        loop {
            match cur {
                BScope::Empty => return None,
                BScope::Bind { name, bind, next } => {
                    if *name == target {
                        return Some(bind.clone());
                    }
                    cur = next;
                }
                BScope::At { next, .. } => cur = next,
            }
        }
    }
    fn lookup_at(&self) -> Option<ScopeBind> {
        let mut cur = self;
        loop {
            match cur {
                BScope::Empty => return None,
                BScope::At { bind, .. } => return Some(bind.clone()),
                BScope::Bind { next, .. } => cur = next,
            }
        }
    }
}

enum TypedExpr<W: PackedWord> {
    Const(Value),
    Bail,
    Bool(BoolExpr<W>),
    Int(IntExpr<W>),
    Enum { dom_id: usize, expr: EnumExpr<W> },
    Subset { sub_id: usize, expr: SetExpr<W> },
    Seq { seq_id: usize, expr: SeqExpr<W> },
    Fcn { fcn_id: usize, expr: FcnExpr<W> },
}

struct BpComp<'a, W: PackedWord> {
    model: &'a Model,
    layout: &'a mut StateLayout,
    nslots: usize,
    stack: Vec<usize>,
    budget: i64,
    /// Bitmask of all state variable indices (including 0-bit singleton vars) read while compiling
    read_vars: u128,
    _ph: std::marker::PhantomData<W>,
}

impl<'a, W: PackedWord> BpComp<'a, W> {
    fn new(model: &'a Model, layout: &'a mut StateLayout) -> Self {
        Self { model, layout, nslots: 0, stack: vec![], budget: 40_000, read_vars: 0, _ph: std::marker::PhantomData }
    }

    fn alloc_slot(&mut self) -> Option<usize> {
        if self.nslots >= 16 {
            return None;
        }
        let s = self.nslots;
        self.nslots += 1;
        Some(s)
    }

    fn compile_bool(&mut self, n: N, sc: &Rc<BScope>) -> Option<BoolExpr<W>> {
        let te = self.compile_expr(n, sc)?;
        self.as_bool(te)
    }

    fn compile_int(&mut self, n: N, sc: &Rc<BScope>) -> Option<IntExpr<W>> {
        let te = self.compile_expr(n, sc)?;
        self.as_int(te)
    }

    fn root_scope(&self, ctx: &C) -> Option<Rc<BScope>> {
        let mut nodes: Vec<&Rc<Ctx>> = vec![];
        let mut cur = ctx.as_ref();
        while let Some(node) = cur {
            if node.env || node.base.is_some() {
                return None;
            }
            nodes.push(node);
            cur = node.next.as_ref();
        }
        let mut sc = Rc::new(BScope::Empty);
        let mut i = nodes.len();
        while i > 0 {
            i -= 1;
            let node = nodes[i];
            match &node.val {
                Bind::Val(v) if is_plain_const(v) => {
                    sc = BScope::push(&sc, node.name, ScopeBind::Const(v.clone()));
                }
                Bind::LetLazy { d, .. } | Bind::LetOp(d) => {
                    if impure(&d.body, &mut HashSet::new()) {
                        return None;
                    }
                    // Build group scope conservatively: decline root LETs with mutual refs for simplicity
                    if d.params.is_empty() {
                        let snap = sc.clone();
                        sc = BScope::push(&sc, node.name, ScopeBind::Thk { node: &d.body, scope: snap });
                    } else {
                        let snap = sc.clone();
                        sc = BScope::push(&sc, node.name, ScopeBind::LetOp { def: d, head: snap });
                    }
                }
                _ => return None,
            }
        }
        Some(sc)
    }

    /// Reconstructs a `C` context if every binding in `sc` referenced by `n` is constant,
    /// OR evaluates a closed level-0 node with `model.ev`.
    fn try_eval_const_in_scope(&self, n: N, sc: &Rc<BScope>) -> Option<Result<Value, Bail>> {
        // Only evaluate pure level-0 expressions with all local references bound to constants
        if level_of(n) != 0 || impure(n, &mut HashSet::new()) {
            return None;
        }
        let ctx = self.const_ctx_for(n, sc)?;
        let ev = self.model.ev;
        ev.set_state(&StateData::blank(0), None);
        ev.init_mode.set(false);
        ev.prime_depth.set(0);
        ev.call_depth.set(0);
        ev.n_assigned.set(0);
        match ev.eval(n, &ctx) {
            Ok(v) => {
                if matches!(v, Value::Closure(_) | Value::LazyFcn(_) | Value::DefRef(_) | Value::Thunk(_) | Value::Undef) {
                    return None;
                }
                // Note: FilterSet is allowed as an intermediate Const inside BpComp so closed
                // SetMap/eval over filtered sets (like `nbrs` -> `points`) folds cleanly via
                // `ev.eval`, while all membership/equality/domain consumers reject `has_filter_set`.
                Some(Ok(v))
            }
            Err(_) => Some(Err(Bail)),
        }
    }

    fn const_ctx_for(&self, n: N, sc: &Rc<BScope>) -> Option<C> {
        let mut free: Vec<Name> = Vec::new();
        let mut ok = true;
        fn collect(n: N, bound: &mut Vec<Name>, free: &mut Vec<Name>, ok: &mut bool) {
            if !*ok {
                return;
            }
            let mark = bound.len();
            match &n.e {
                E::At => {
                    *ok = false;
                }
                E::App { name, args, sel, r, .. } => {
                    if sel.is_some() {
                        *ok = false;
                        return;
                    }
                    if matches!(r.get(), Res::Local) && !bound.contains(name) {
                        if !free.contains(name) {
                            free.push(*name);
                        }
                    }
                    for a in args {
                        collect(a, bound, free, ok);
                    }
                }
                E::Quant { bounds, body, .. } | E::FnDef { bounds, body, .. } => {
                    for b in bounds {
                        if let Some(s) = &b.set {
                            collect(s, bound, free, ok);
                        }
                    }
                    if let E::FnDef { recname: Some(rn), .. } = &n.e {
                        bound.push(*rn);
                    }
                    for b in bounds {
                        if let Some(ns) = &b.names {
                            bound.extend(ns.iter().copied());
                        }
                        if let Some(ns) = &b.tuple {
                            bound.extend(ns.iter().copied());
                        }
                    }
                    collect(body, bound, free, ok);
                }
                E::SetMap { e, bounds } => {
                    for b in bounds {
                        if let Some(s) = &b.set {
                            collect(s, bound, free, ok);
                        }
                    }
                    for b in bounds {
                        if let Some(ns) = &b.names {
                            bound.extend(ns.iter().copied());
                        }
                        if let Some(ns) = &b.tuple {
                            bound.extend(ns.iter().copied());
                        }
                    }
                    collect(e, bound, free, ok);
                }
                E::Choose { bound: b, body } | E::SetFilter { bound: b, pred: body } => {
                    if let Some(s) = &b.set {
                        collect(s, bound, free, ok);
                    }
                    if let Some(ns) = &b.names {
                        bound.extend(ns.iter().copied());
                    }
                    if let Some(ns) = &b.tuple {
                        bound.extend(ns.iter().copied());
                    }
                    collect(body, bound, free, ok);
                }
                E::Lambda { params, body } => {
                    bound.extend(params.iter().map(|p| p.name));
                    collect(body, bound, free, ok);
                }
                E::Let { defs, body, .. } => {
                    for d in defs.iter() {
                        match d {
                            LetDef::Inst(_) => {
                                *ok = false;
                                break;
                            }
                            LetDef::Def(d) => {
                                bound.push(d.name);
                                let m2 = bound.len();
                                bound.extend(d.params.iter().map(|p| p.name));
                                collect(&d.body, bound, free, ok);
                                bound.truncate(m2);
                            }
                        }
                    }
                    collect(body, bound, free, ok);
                }
                _ => {
                    for_children(n, &mut |c| collect(c, bound, free, ok));
                }
            }
            bound.truncate(mark);
        }
        collect(n, &mut Vec::new(), &mut free, &mut ok);
        if !ok {
            return None;
        }
        let mut ctx: C = None;
        for nm in free {
            match sc.lookup(nm)? {
                ScopeBind::Const(v) => {
                    ctx = crate::eval::cons(nm, v, &ctx);
                }
                ScopeBind::Thk { node, scope } => {
                    let v = self.try_eval_const_in_scope(node, &scope)?.ok()?;
                    ctx = crate::eval::cons(nm, v, &ctx);
                }
                _ => return None,
            }
        }
        Some(ctx)
    }

    fn resolve_fndef(&self, f: N, sc: &Rc<BScope>, depth: usize) -> Option<(&'static [Bound], N, Rc<BScope>)> {
        if depth > 16 {
            return None;
        }
        match &f.e {
            E::FnDef { bounds, body, is_rec, .. } if !is_rec.get() => Some((bounds, body, sc.clone())),
            E::App { name, args, sel: None, r, .. } if args.is_empty() => match r.get() {
                Res::Def(d) => {
                    let d = d.resolved();
                    if d.builtin.get().is_none() && d.inst.is_none() && d.params.is_empty() {
                        if let Some(b) = d.body.get() {
                            return self.resolve_fndef(b, &Rc::new(BScope::Empty), depth + 1);
                        }
                    }
                    None
                }
                Res::Local => match sc.lookup(*name)? {
                    ScopeBind::Thk { node, scope } => self.resolve_fndef(node, &scope, depth + 1),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    }

    fn as_bool(&self, te: TypedExpr<W>) -> Option<BoolExpr<W>> {
        match te {
            TypedExpr::Bool(b) => Some(b),
            TypedExpr::Const(Value::Bool(b)) => Some(BoolExpr::Const(b)),
            TypedExpr::Const(_) | TypedExpr::Bail => Some(BoolExpr::Bail),
            _ => None,
        }
    }

    fn as_int(&self, te: TypedExpr<W>) -> Option<IntExpr<W>> {
        match te {
            TypedExpr::Int(i) => Some(i),
            TypedExpr::Const(Value::Int(i)) => Some(IntExpr::Const(i)),
            TypedExpr::Enum { dom_id, expr } => {
                if let ScalarDom::Enum { vals, kind: ValKind::Int, .. } = &self.layout.scalar_doms[dom_id] {
                    let ivs: Vec<i64> = vals
                        .iter()
                        .map(|v| match v {
                            Value::Int(i) => *i,
                            _ => unreachable!(),
                        })
                        .collect();
                    Some(IntExpr::EnumTable { expr: Box::new(expr), vals: ivs })
                } else {
                    Some(IntExpr::Bail)
                }
            }
            TypedExpr::Const(_) | TypedExpr::Bail => Some(IntExpr::Bail),
            _ => None,
        }
    }

    fn as_fcn_entry(&self, te: TypedExpr<W>, val_dom: &ScalarDom, expected_dom_id: Option<usize>) -> Option<FcnEntryExpr<W>> {
        match val_dom {
            ScalarDom::Bool => Some(FcnEntryExpr::Bool(self.as_bool(te)?)),
            ScalarDom::IntRange { lo, hi, .. } => Some(FcnEntryExpr::IntRange { expr: self.as_int(te)?, lo: *lo, hi: *hi }),
            ScalarDom::Enum { .. } => match te {
                TypedExpr::Enum { dom_id, expr } if Some(dom_id) == expected_dom_id || self.same_enum_dom(dom_id, val_dom) => {
                    Some(FcnEntryExpr::Enum(expr))
                }
                TypedExpr::Const(v) => match val_dom.encode(&v) {
                    Some(code) => Some(FcnEntryExpr::Enum(EnumExpr::Const(code as u32))),
                    None => Some(FcnEntryExpr::Enum(EnumExpr::Bail)),
                },
                TypedExpr::Bail => Some(FcnEntryExpr::Enum(EnumExpr::Bail)),
                _ => None,
            },
        }
    }

    fn same_enum_dom(&self, dom_id: usize, other: &ScalarDom) -> bool {
        match (&self.layout.scalar_doms[dom_id], other) {
            (ScalarDom::Enum { vals: a, kind: ka, .. }, ScalarDom::Enum { vals: b, kind: kb, .. }) => {
                ka == kb && a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| matches!(val_eq(x, y), Ok(true)))
            }
            _ => false,
        }
    }

    fn register_scalar_dom(&mut self, sd: ScalarDom) -> usize {
        for (i, existing) in self.layout.scalar_doms.iter().enumerate() {
            if match (existing, &sd) {
                (ScalarDom::Bool, ScalarDom::Bool) => true,
                (ScalarDom::IntRange { lo: l1, hi: h1, .. }, ScalarDom::IntRange { lo: l2, hi: h2, .. }) => l1 == l2 && h1 == h2,
                (ScalarDom::Enum { vals: a, kind: ka, .. }, ScalarDom::Enum { vals: b, kind: kb, .. }) => {
                    ka == kb && a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| matches!(val_eq(x, y), Ok(true)))
                }
                _ => false,
            } {
                return i;
            }
        }
        let id = self.layout.scalar_doms.len();
        self.layout.scalar_doms.push(sd);
        id
    }

    fn compile_expr(&mut self, n: N, sc: &Rc<BScope>) -> Option<TypedExpr<W>> {
        self.budget -= 1;
        if self.budget < 0 {
            return None;
        }
        // Fast path: pure closed constant subexpression (preserving FilterSet / error semantics)
        if !matches!(n.e, E::Num(_) | E::Bool(_) | E::Str(..) | E::At) {
            if let Some(res) = self.try_eval_const_in_scope(n, sc) {
                return Some(match res {
                    Ok(v) => TypedExpr::Const(v),
                    Err(Bail) => TypedExpr::Bail,
                });
            }
        }

        match &n.e {
            E::Num(v) => Some(TypedExpr::Const(Value::Int(*v))),
            E::Bool(b) => Some(TypedExpr::Const(Value::Bool(*b))),
            E::Str(s, id) => Some(TypedExpr::Const(Value::Str(self.model.ev.str_node(s, id)))),
            E::At => match sc.lookup_at()? {
                ScopeBind::At { slot, dom, dom_id } => match dom {
                    ScalarDom::Bool => Some(TypedExpr::Bool(BoolExpr::IntCmp {
                        op: IntCmpOp::Ne,
                        a: Box::new(IntExpr::Local(slot)),
                        b: Box::new(IntExpr::Const(0)),
                    })),
                    ScalarDom::IntRange { .. } => Some(TypedExpr::Int(IntExpr::Local(slot))),
                    ScalarDom::Enum { .. } => Some(TypedExpr::Enum { dom_id, expr: EnumExpr::Local(slot) }),
                },
                _ => None,
            },
            E::App { name, args, sel, r, .. } => {
                if sel.is_some() {
                    return None;
                }
                match r.get() {
                    Res::Local => match sc.lookup(*name)? {
                        ScopeBind::Const(v) if args.is_empty() => Some(TypedExpr::Const(v)),
                        ScopeBind::IntSlot(slot) if args.is_empty() => Some(TypedExpr::Int(IntExpr::Local(slot))),
                        ScopeBind::EnumSlot { slot, dom_id } if args.is_empty() => {
                            Some(TypedExpr::Enum { dom_id, expr: EnumExpr::Local(slot) })
                        }
                        ScopeBind::Thk { node, scope } if args.is_empty() => self.compile_expr(node, &scope),
                        ScopeBind::LetOp { def, head } => self.compile_let_app(def, args, &head, sc),
                        _ => None,
                    },
                    Res::Decl(d) => {
                        if !args.is_empty() || d.subst.get().is_some() {
                            return None;
                        }
                        if d.is_var {
                            let vi = d.idx.get();
                            if vi < 0 {
                                return None;
                            }
                            let vi_u = vi as usize;
                            self.read_vars |= 1u128 << vi_u;
                            let info = &self.layout.vars[vi_u];
                            let shift = info.shift;
                            let bits = info.bits;
                            let tid = info.table_id;
                            return Some(match &info.dom {
                                VarDom::Scalar(ScalarDom::Bool) => TypedExpr::Bool(BoolExpr::Bit(shift)),
                                VarDom::Scalar(ScalarDom::IntRange { lo, .. }) => {
                                    TypedExpr::Int(IntExpr::Field { shift, mask: mask64(bits), lo: *lo })
                                }
                                VarDom::Scalar(ScalarDom::Enum { .. }) => {
                                    TypedExpr::Enum { dom_id: tid, expr: EnumExpr::Field { shift, mask: mask64(bits) } }
                                }
                                VarDom::Subset(_) => {
                                    TypedExpr::Subset { sub_id: tid, expr: SetExpr::Field { shift, mask: mask64(bits) } }
                                }
                                VarDom::Seq(_) => {
                                    TypedExpr::Seq { seq_id: tid, expr: SeqExpr::Field { shift, mask: mask64(bits) } }
                                }
                                VarDom::Fcn(_) => TypedExpr::Fcn {
                                    fcn_id: tid,
                                    expr: FcnExpr::Var { shift, mask: word_mask::<W>(bits) },
                                },
                            });
                        }
                        let v = d.value.borrow().clone()?;
                        if is_plain_const(&v) { Some(TypedExpr::Const(v)) } else { None }
                    }
                    Res::Def(d) => self.compile_def_app(n, d, args, sc),
                    Res::None => None,
                }
            }
            E::Op(k, a) => self.compile_op(*k, a, sc),
            E::Let { defs, body, .. } => {
                let mut inner = sc.clone();
                for ld in defs.iter() {
                    match ld {
                        LetDef::Inst(_) => return None,
                        LetDef::Def(d) => {
                            if d.params.is_empty() {
                                let snap = inner.clone();
                                if let Some(Ok(v)) = self.try_eval_const_in_scope(&d.body, &snap) {
                                    inner = BScope::push(&inner, d.name, ScopeBind::Const(v));
                                } else {
                                    inner = BScope::push(&inner, d.name, ScopeBind::Thk { node: &d.body, scope: snap });
                                }
                            } else {
                                let snap = inner.clone();
                                inner = BScope::push(&inner, d.name, ScopeBind::LetOp { def: d, head: snap });
                            }
                        }
                    }
                }
                self.compile_expr(body, &inner)
            }
            E::Case { arms, other } => {
                // Evaluate arms in order; short-circuit compile-time Const(true) / skip Const(false)!
                let mut active: Vec<(BoolExpr<W>, N)> = Vec::new();
                let mut forced_rhs: Option<N> = None;
                for (c, e) in arms {
                    let cond = self.compile_bool(c, sc)?;
                    match cond {
                        BoolExpr::Const(true) => {
                            forced_rhs = Some(e);
                            break;
                        }
                        BoolExpr::Const(false) => continue,
                        other_c => active.push((other_c, e)),
                    }
                }
                if active.is_empty() {
                    if let Some(e) = forced_rhs {
                        return self.compile_expr(e, sc);
                    }
                    return match other {
                        Some(o) => self.compile_expr(o, sc),
                        None => Some(TypedExpr::Bail),
                    };
                }
                // Build right-nested If chain
                let mut cur = if let Some(e) = forced_rhs {
                    self.compile_expr(e, sc)?
                } else {
                    match other {
                        Some(o) => self.compile_expr(o, sc)?,
                        None => TypedExpr::Bail,
                    }
                };
                for (cond, e) in active.into_iter().rev() {
                    let then_te = self.compile_expr(e, sc)?;
                    cur = self.make_if(cond, then_te, cur)?;
                }
                Some(cur)
            }
            E::FnApp { f, args } => self.compile_fn_app(f, args, sc),
            E::Except { base, updates } => self.compile_except(base, updates, sc),
            E::FnDef { bounds, body, is_rec, .. } if !is_rec.get() => {
                // Only unroll when bound set is a compile-time constant finite set matching a FcnDom
                // (usually compiled in assignment context via compile_fndef_for_var; here we try general)
                self.compile_fndef_general(bounds, body, sc)
            }
            E::Quant { forall, bounds, body } => self.compile_quant(*forall, bounds, body, sc),
            E::Choose { bound, body } => self.compile_choose(bound, body, sc),
            _ => None,
        }
    }

    fn compile_let_app(&mut self, d: &'static DefNode, args: &'static [Node], head: &Rc<BScope>, sc: &Rc<BScope>) -> Option<TypedExpr<W>> {
        if d.params.len() != args.len() || d.params.iter().any(|p| p.arity != 0) {
            return None;
        }
        let id = d as *const DefNode as usize;
        if self.stack.contains(&id) || self.stack.len() > 32 {
            return None;
        }
        let mut inner = head.clone();
        for (p, a) in d.params.iter().zip(args.iter()) {
            inner = BScope::push(&inner, p.name, ScopeBind::Thk { node: a, scope: sc.clone() });
        }
        self.stack.push(id);
        let r = self.compile_expr(&d.body, &inner);
        self.stack.pop();
        r
    }

    fn compile_def_app(&mut self, _n: N, d: &'static Def, args: &'static [Node], sc: &Rc<BScope>) -> Option<TypedExpr<W>> {
        let d = d.resolved();
        if let Some(bi) = d.builtin.get() {
            return self.compile_builtin(d, bi, args, sc);
        }
        if d.inst.is_some() {
            return None;
        }
        let body = d.body.get()?;
        if d.params.len() != args.len() || d.params.iter().any(|p| p.arity != 0) {
            return None;
        }
        // Check for set-fold recursion (e.g. `Sum(f, S)` when `S` is a compile-time constant set!)
        if let Some(res) = self.try_compile_set_fold(d, body, args, sc) {
            return Some(res);
        }
        let id = d as *const Def as usize;
        if self.stack.contains(&id) || self.stack.len() > 32 {
            return None;
        }
        let mut inner = Rc::new(BScope::Empty);
        for (p, a) in d.params.iter().zip(args.iter()) {
            // If argument is a compile-time constant in `sc`, bind directly as Const for partial eval!
            if let Some(Ok(v)) = self.try_eval_const_in_scope(a, sc) {
                inner = BScope::push(&inner, p.name, ScopeBind::Const(v));
            } else {
                inner = BScope::push(&inner, p.name, ScopeBind::Thk { node: a, scope: sc.clone() });
            }
        }
        self.stack.push(id);
        let r = self.compile_expr(body, &inner);
        self.stack.pop();
        r
    }

    /// Unrolls pure recursive set-summation folds (`IF S = {} THEN base ELSE LET x == CHOOSE x \in S : TRUE IN item(x) + Self(..., S \ {x})`)
    /// when `S` resolves to a compile-time constant finite set (e.g. `Sum(sc, points)` in `GameOfLife`).
    fn try_compile_set_fold(&mut self, d: &'static Def, body: N, args: &'static [Node], sc: &Rc<BScope>) -> Option<TypedExpr<W>> {
        // Match: IF S = {} THEN base ELSE LET x == CHOOSE x \in S : TRUE IN item + d(..., S \ {x})
        let (cond, then_e, else_e) = match &body.e {
            E::Op(K::If, a) if a.len() == 3 => (&a[0], &a[1], &a[2]),
            _ => return None,
        };
        let is_bare = |n: N, nm: Name| matches!(&n.e, E::App { name, args, sel: None, r, .. } if args.is_empty() && matches!(r.get(), Res::Local) && *name == nm);
        let var_idx = match &cond.e {
            E::Op(K::Eq, a) if a.len() == 2 => {
                let candidate = if matches!(&a[1].e, E::Op(K::SetEnum, es) if es.is_empty()) {
                    &a[0]
                } else if matches!(&a[0].e, E::Op(K::SetEnum, es) if es.is_empty()) {
                    &a[1]
                } else {
                    return None;
                };
                d.params.iter().position(|p| is_bare(candidate, p.name))?
            }
            _ => return None,
        };
        let var_name = d.params[var_idx].name;
        let (ld, let_body): (&'static DefNode, N) = match &else_e.e {
            E::Let { defs, body, .. } if defs.len() == 1 => match &defs[0] {
                LetDef::Def(ld) if ld.params.is_empty() => (ld, &**body),
                _ => return None,
            },
            _ => return None,
        };
        match &ld.body.e {
            E::Choose { bound, body: pred } if matches!(pred.e, E::Bool(true)) => {
                let cset = match (&bound.names, &bound.tuple, &bound.set) {
                    (Some(ns), None, Some(s)) if ns.len() == 1 => &**s,
                    _ => return None,
                };
                if !is_bare(cset, var_name) {
                    return None;
                }
            }
            _ => return None,
        }
        let x_name = ld.name;
        if x_name == var_name || d.params.iter().any(|p| p.name == x_name) {
            return None;
        }
        let (lhs_add, rhs_add) = match &let_body.e {
            E::App { args: aargs, sel: None, r, .. } if aargs.len() == 2 => {
                let opd = match r.get() {
                    Res::Def(opd) => opd.resolved(),
                    _ => return None,
                };
                let bi = opd.builtin.get()?;
                if bi.arith != 1 || bi.lazy || bi.ops != 0 {
                    return None;
                }
                (&aargs[0], &aargs[1])
            }
            _ => return None,
        };
        match &rhs_add.e {
            E::App { args: rargs, sel: None, r, .. } if rargs.len() == d.params.len() => {
                match r.get() {
                    Res::Def(rd) if std::ptr::eq(rd.resolved(), d) => {}
                    _ => return None,
                }
                for (pi, p) in d.params.iter().enumerate() {
                    if pi != var_idx && !is_bare(&rargs[pi], p.name) {
                        return None;
                    }
                }
                match &rargs[var_idx].e {
                    E::Op(K::Diff, da) if da.len() == 2 && is_bare(&da[0], var_name) => match &da[1].e {
                        E::Op(K::SetEnum, ea) if ea.len() == 1 && is_bare(&ea[0], x_name) => {}
                        _ => return None,
                    },
                    _ => return None,
                }
            }
            _ => return None,
        }
        // Only unroll if the set argument is a compile-time constant finite set!
        let set_res = self.try_eval_const_in_scope(&args[var_idx], sc)?;
        let sv = match set_res {
            Ok(Value::Set(sv)) if !has_filter_set(&sv) && sv.enumerable() => sv,
            Ok(_) | Err(Bail) => return Some(TypedExpr::Bail),
        };
        if cheap_enum_cost(&sv).is_none_or(|c| c > 64) {
            return None;
        }
        let elems = match sv.elems() {
            Ok(es) if es.len() <= 64 => es.to_vec(),
            Ok(_) => return None,
            Err(_) => return Some(TypedExpr::Bail),
        };
        let mut inner = Rc::new(BScope::Empty);
        for (pi, p) in d.params.iter().enumerate() {
            if pi == var_idx {
                continue;
            }
            if let Some(Ok(v)) = self.try_eval_const_in_scope(&args[pi], sc) {
                inner = BScope::push(&inner, p.name, ScopeBind::Const(v));
            } else {
                inner = BScope::push(&inner, p.name, ScopeBind::Thk { node: &args[pi], scope: sc.clone() });
            }
        }
        let base_ie = self.compile_int(then_e, &inner)?;
        if elems.is_empty() {
            return Some(TypedExpr::Int(base_ie));
        }
        // Evaluate items in exact left-to-right order, then combine right-associatively with `+`
        let mut items = Vec::with_capacity(elems.len());
        for elem in elems {
            let item_sc = BScope::push(&inner, x_name, ScopeBind::Const(elem));
            items.push(self.compile_int(lhs_add, &item_sc)?);
        }
        let mut acc = base_ie;
        for it in items.into_iter().rev() {
            acc = self.simplify_add(it, acc);
        }
        Some(TypedExpr::Int(acc))
    }

    fn simplify_add(&self, a: IntExpr<W>, b: IntExpr<W>) -> IntExpr<W> {
        match (a, b) {
            (IntExpr::Const(0), x) | (x, IntExpr::Const(0)) => x,
            (IntExpr::Const(x), IntExpr::Const(y)) => match x.checked_add(y).and_then(|r| check_i32(r).ok()) {
                Some(r) => IntExpr::Const(r),
                None => IntExpr::Bail,
            },
            // Sound popcount fusion: ONLY when bit positions are strictly DISJOINT!
            // Both operands are pure bit-reads (0..=64) that cannot error or overflow i32.
            (IntExpr::Bit(p1), IntExpr::Bit(p2)) if p1 != p2 => {
                IntExpr::PopCount(W::ZERO.set_bit(p1).set_bit(p2))
            }
            (IntExpr::PopCount(m), IntExpr::Bit(p)) | (IntExpr::Bit(p), IntExpr::PopCount(m))
                if !m.bit_test(p) =>
            {
                IntExpr::PopCount(m.set_bit(p))
            }
            (IntExpr::PopCount(m1), IntExpr::PopCount(m2)) if m1.bitand(m2) == W::ZERO => {
                IntExpr::PopCount(m1.bitor(m2))
            }
            (a, b) => IntExpr::Add(Box::new(a), Box::new(b)),
        }
    }

    fn compile_builtin(&mut self, d: &'static Def, bi: &'static crate::modules::Builtin, args: &'static [Node], sc: &Rc<BScope>) -> Option<TypedExpr<W>> {
        if bi.lazy || bi.ops != 0 {
            return None;
        }
        if let BFn::Const(v) = &bi.f {
            if args.is_empty() && is_plain_const(v) {
                return Some(TypedExpr::Const(v.clone()));
            }
        }
        let mname = name_str(d.module);
        let opname = name_str(d.name);
        match (mname.as_ref(), opname.as_ref(), args.len()) {
            ("Naturals" | "Integers" | "Reals", "+", 2) => {
                let a = self.compile_int(&args[0], sc)?;
                let b = self.compile_int(&args[1], sc)?;
                Some(TypedExpr::Int(self.simplify_add(a, b)))
            }
            ("Naturals" | "Integers" | "Reals", "-", 2) => {
                let a = self.compile_int(&args[0], sc)?;
                let b = self.compile_int(&args[1], sc)?;
                match (a, b) {
                    (IntExpr::Const(x), IntExpr::Const(y)) => Some(match x.checked_sub(y).and_then(|r| check_i32(r).ok()) {
                        Some(r) => TypedExpr::Const(Value::Int(r)),
                        None => TypedExpr::Bail,
                    }),
                    (x, IntExpr::Const(0)) => Some(TypedExpr::Int(x)),
                    (a, b) => Some(TypedExpr::Int(IntExpr::Sub(Box::new(a), Box::new(b)))),
                }
            }
            ("Naturals" | "Integers" | "Reals", "*", 2) => {
                let a = self.compile_int(&args[0], sc)?;
                let b = self.compile_int(&args[1], sc)?;
                Some(TypedExpr::Int(IntExpr::Mul(Box::new(a), Box::new(b))))
            }
            ("Naturals" | "Integers" | "Reals", "\\div", 2) => {
                let a = self.compile_int(&args[0], sc)?;
                let b = self.compile_int(&args[1], sc)?;
                Some(TypedExpr::Int(IntExpr::Div(Box::new(a), Box::new(b))))
            }
            ("Naturals" | "Integers" | "Reals", "%", 2) => {
                let a = self.compile_int(&args[0], sc)?;
                let b = self.compile_int(&args[1], sc)?;
                Some(TypedExpr::Int(IntExpr::Mod(Box::new(a), Box::new(b))))
            }
            ("Integers" | "Reals", "-.", 1) => {
                let a = self.compile_int(&args[0], sc)?;
                match a {
                    IntExpr::Const(x) => Some(match x.checked_neg().and_then(|r| check_i32(r).ok()) {
                        Some(r) => TypedExpr::Const(Value::Int(r)),
                        None => TypedExpr::Bail,
                    }),
                    a => Some(TypedExpr::Int(IntExpr::Neg(Box::new(a)))),
                }
            }
            ("Naturals" | "Integers" | "Reals", "<" | "<=" | ">" | ">=", 2) => {
                let a = self.compile_int(&args[0], sc)?;
                let b = self.compile_int(&args[1], sc)?;
                let op = match opname.as_ref() {
                    "<" => IntCmpOp::Lt,
                    "<=" => IntCmpOp::Le,
                    ">" => IntCmpOp::Gt,
                    _ => IntCmpOp::Ge,
                };
                if let (IntExpr::Const(x), IntExpr::Const(y)) = (&a, &b) {
                    let res = match op {
                        IntCmpOp::Lt => x < y,
                        IntCmpOp::Le => x <= y,
                        IntCmpOp::Gt => x > y,
                        IntCmpOp::Ge => x >= y,
                        _ => unreachable!(),
                    };
                    return Some(TypedExpr::Const(Value::Bool(res)));
                }
                Some(TypedExpr::Bool(BoolExpr::IntCmp { op, a: Box::new(a), b: Box::new(b) }))
            }
            ("Sequences", "Len", 1) => {
                let se = self.compile_expr(&args[0], sc)?;
                match se {
                    TypedExpr::Seq { seq_id, expr } => {
                        let lmask = mask64(self.layout.seq_doms[seq_id].len_bits);
                        Some(TypedExpr::Int(IntExpr::SeqLen { seq: Box::new(expr), len_mask: lmask }))
                    }
                    TypedExpr::Const(Value::Tuple(t)) => Some(TypedExpr::Const(Value::Int(t.len() as i64))),
                    _ => None,
                }
            }
            ("Sequences", "Head", 1) => {
                let se = self.compile_expr(&args[0], sc)?;
                match se {
                    TypedExpr::Seq { seq_id, expr } => {
                        let sd = self.layout.seq_doms[seq_id].clone();
                        let lmask = mask64(sd.len_bits);
                        let emask = mask64(sd.elem_bits);
                        match sd.elem_dom {
                            ScalarDom::IntRange { lo, .. } => Some(TypedExpr::Int(IntExpr::SeqHeadInt {
                                seq: Box::new(expr),
                                len_mask: lmask,
                                len_bits: sd.len_bits,
                                elem_mask: emask,
                                lo,
                            })),
                            ScalarDom::Enum { .. } => {
                                let dom_id = self.register_scalar_dom(sd.elem_dom.clone());
                                Some(TypedExpr::Enum {
                                    dom_id,
                                    expr: EnumExpr::SeqHead {
                                        seq: Box::new(expr),
                                        len_mask: lmask,
                                        len_bits: sd.len_bits,
                                        elem_mask: emask,
                                    },
                                })
                            }
                            _ => None,
                        }
                    }
                    _ => None,
                }
            }
            ("Sequences", "Tail", 1) => {
                let se = self.compile_expr(&args[0], sc)?;
                match se {
                    TypedExpr::Seq { seq_id, expr } => {
                        let sd = &self.layout.seq_doms[seq_id];
                        Some(TypedExpr::Seq {
                            seq_id,
                            expr: SeqExpr::Tail {
                                seq: Box::new(expr),
                                len_bits: sd.len_bits,
                                elem_bits: sd.elem_bits,
                            },
                        })
                    }
                    _ => None,
                }
            }
            ("Sequences", "Append", 2) => {
                let se = self.compile_expr(&args[0], sc)?;
                let el = self.compile_expr(&args[1], sc)?;
                match se {
                    TypedExpr::Seq { seq_id, expr } => {
                        let sd = self.layout.seq_doms[seq_id].clone();
                        match &sd.elem_dom {
                            ScalarDom::Bool => {
                                let b = self.as_bool(el)?;
                                Some(TypedExpr::Seq {
                                    seq_id,
                                    expr: SeqExpr::AppendBool {
                                        seq: Box::new(expr),
                                        elem: Box::new(b),
                                        max_len: sd.max_len,
                                        len_bits: sd.len_bits,
                                        elem_bits: sd.elem_bits,
                                    },
                                })
                            }
                            ScalarDom::IntRange { lo, hi, .. } => {
                                let ie = self.as_int(el)?;
                                Some(TypedExpr::Seq {
                                    seq_id,
                                    expr: SeqExpr::AppendInt {
                                        seq: Box::new(expr),
                                        elem: Box::new(ie),
                                        max_len: sd.max_len,
                                        len_bits: sd.len_bits,
                                        elem_bits: sd.elem_bits,
                                        lo: *lo,
                                        hi: *hi,
                                    },
                                })
                            }
                            ScalarDom::Enum { .. } => {
                                let ee = match el {
                                    TypedExpr::Enum { dom_id, expr } if self.same_enum_dom(dom_id, &sd.elem_dom) => expr,
                                    TypedExpr::Const(v) => match sd.elem_dom.encode(&v) {
                                        Some(c) => EnumExpr::Const(c as u32),
                                        None => EnumExpr::Bail,
                                    },
                                    TypedExpr::Bail => EnumExpr::Bail,
                                    _ => return None,
                                };
                                Some(TypedExpr::Seq {
                                    seq_id,
                                    expr: SeqExpr::AppendEnum {
                                        seq: Box::new(expr),
                                        elem: Box::new(ee),
                                        max_len: sd.max_len,
                                        len_bits: sd.len_bits,
                                        elem_bits: sd.elem_bits,
                                    },
                                })
                            }
                        }
                    }
                    _ => None,
                }
            }
            ("FiniteSets", "Cardinality", 1) => {
                let se = self.compile_expr(&args[0], sc)?;
                match se {
                    TypedExpr::Subset { expr, .. } => Some(TypedExpr::Int(IntExpr::SetCard(Box::new(expr)))),
                    TypedExpr::Const(Value::Set(sv)) if !has_filter_set(&sv) && sv.enumerable() => {
                        let sz = sv.size().ok()?;
                        Some(TypedExpr::Const(Value::Int(sz)))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn make_if(&self, cond: BoolExpr<W>, t: TypedExpr<W>, e: TypedExpr<W>) -> Option<TypedExpr<W>> {
        match cond {
            BoolExpr::Const(true) => return Some(t),
            BoolExpr::Const(false) => return Some(e),
            BoolExpr::Bail => return Some(TypedExpr::Bail),
            _ => {}
        }
        match (t, e) {
            (TypedExpr::Bool(tb), TypedExpr::Bool(eb)) => Some(TypedExpr::Bool(BoolExpr::If(Box::new(cond), Box::new(tb), Box::new(eb)))),
            (TypedExpr::Bool(tb), TypedExpr::Const(Value::Bool(eb))) => Some(TypedExpr::Bool(BoolExpr::If(Box::new(cond), Box::new(tb), Box::new(BoolExpr::Const(eb))))),
            (TypedExpr::Const(Value::Bool(tb)), TypedExpr::Bool(eb)) => Some(TypedExpr::Bool(BoolExpr::If(Box::new(cond), Box::new(BoolExpr::Const(tb)), Box::new(eb)))),
            (TypedExpr::Const(Value::Bool(true)), TypedExpr::Const(Value::Bool(false))) => Some(TypedExpr::Bool(cond)),
            (TypedExpr::Const(Value::Bool(false)), TypedExpr::Const(Value::Bool(true))) => Some(TypedExpr::Bool(self.simplify_not(cond))),
            (TypedExpr::Const(Value::Bool(tb)), TypedExpr::Const(Value::Bool(eb))) => {
                Some(TypedExpr::Bool(BoolExpr::If(Box::new(cond), Box::new(BoolExpr::Const(tb)), Box::new(BoolExpr::Const(eb)))))
            }
            // Peephole: `IF ~Bit(p) THEN 0 ELSE 1` -> `IntExpr::Bit(p)`!
            // Sound: Bit(p) is pure & error-free; IF FALSE THEN 0 ELSE 1 == 1, IF TRUE THEN 0 ELSE 1 == 0!
            (TypedExpr::Const(Value::Int(0)), TypedExpr::Const(Value::Int(1))) => match &cond {
                BoolExpr::Not(inner) => match inner.as_ref() {
                    BoolExpr::Bit(pos) => Some(TypedExpr::Int(IntExpr::Bit(*pos))),
                    _ => Some(TypedExpr::Int(IntExpr::If(Box::new(cond), Box::new(IntExpr::Const(0)), Box::new(IntExpr::Const(1))))),
                },
                _ => Some(TypedExpr::Int(IntExpr::If(Box::new(cond), Box::new(IntExpr::Const(0)), Box::new(IntExpr::Const(1))))),
            },
            (TypedExpr::Const(Value::Int(1)), TypedExpr::Const(Value::Int(0))) => match &cond {
                BoolExpr::Bit(pos) => Some(TypedExpr::Int(IntExpr::Bit(*pos))),
                _ => Some(TypedExpr::Int(IntExpr::If(Box::new(cond), Box::new(IntExpr::Const(1)), Box::new(IntExpr::Const(0))))),
            },
            (TypedExpr::Int(ti), TypedExpr::Int(ei)) => Some(TypedExpr::Int(IntExpr::If(Box::new(cond), Box::new(ti), Box::new(ei)))),
            (TypedExpr::Int(ti), TypedExpr::Const(Value::Int(ei))) => Some(TypedExpr::Int(IntExpr::If(Box::new(cond), Box::new(ti), Box::new(IntExpr::Const(ei))))),
            (TypedExpr::Const(Value::Int(ti)), TypedExpr::Int(ei)) => Some(TypedExpr::Int(IntExpr::If(Box::new(cond), Box::new(IntExpr::Const(ti)), Box::new(ei)))),
            (TypedExpr::Const(Value::Int(ti)), TypedExpr::Const(Value::Int(ei))) => {
                Some(TypedExpr::Int(IntExpr::If(Box::new(cond), Box::new(IntExpr::Const(ti)), Box::new(IntExpr::Const(ei)))))
            }
            (TypedExpr::Int(ti), TypedExpr::Bail) => Some(TypedExpr::Int(IntExpr::If(Box::new(cond), Box::new(ti), Box::new(IntExpr::Bail)))),
            (TypedExpr::Bail, TypedExpr::Int(ei)) => Some(TypedExpr::Int(IntExpr::If(Box::new(cond), Box::new(IntExpr::Bail), Box::new(ei)))),
            (TypedExpr::Const(Value::Int(ti)), TypedExpr::Bail) => Some(TypedExpr::Int(IntExpr::If(Box::new(cond), Box::new(IntExpr::Const(ti)), Box::new(IntExpr::Bail)))),
            (TypedExpr::Bail, TypedExpr::Const(Value::Int(ei))) => Some(TypedExpr::Int(IntExpr::If(Box::new(cond), Box::new(IntExpr::Bail), Box::new(IntExpr::Const(ei))))),
            (TypedExpr::Enum { dom_id: d1, expr: e1 }, TypedExpr::Enum { dom_id: d2, expr: e2 }) if d1 == d2 => {
                Some(TypedExpr::Enum { dom_id: d1, expr: EnumExpr::If(Box::new(cond), Box::new(e1), Box::new(e2)) })
            }
            (TypedExpr::Enum { dom_id, expr }, TypedExpr::Const(v)) => {
                let c = self.layout.scalar_doms[dom_id].encode(&v)? as u32;
                Some(TypedExpr::Enum { dom_id, expr: EnumExpr::If(Box::new(cond), Box::new(expr), Box::new(EnumExpr::Const(c))) })
            }
            (TypedExpr::Const(v), TypedExpr::Enum { dom_id, expr }) => {
                let c = self.layout.scalar_doms[dom_id].encode(&v)? as u32;
                Some(TypedExpr::Enum { dom_id, expr: EnumExpr::If(Box::new(cond), Box::new(EnumExpr::Const(c)), Box::new(expr)) })
            }
            (TypedExpr::Subset { sub_id: s1, expr: e1 }, TypedExpr::Subset { sub_id: s2, expr: e2 }) if s1 == s2 => {
                Some(TypedExpr::Subset { sub_id: s1, expr: SetExpr::If(Box::new(cond), Box::new(e1), Box::new(e2)) })
            }
            (TypedExpr::Seq { seq_id: s1, expr: e1 }, TypedExpr::Seq { seq_id: s2, expr: e2 }) if s1 == s2 => {
                Some(TypedExpr::Seq { seq_id: s1, expr: SeqExpr::If(Box::new(cond), Box::new(e1), Box::new(e2)) })
            }
            (TypedExpr::Fcn { fcn_id: f1, expr: e1 }, TypedExpr::Fcn { fcn_id: f2, expr: e2 }) if f1 == f2 => {
                Some(TypedExpr::Fcn { fcn_id: f1, expr: FcnExpr::If(Box::new(cond), Box::new(e1), Box::new(e2)) })
            }
            _ => None,
        }
    }

    fn simplify_not(&self, b: BoolExpr<W>) -> BoolExpr<W> {
        match b {
            BoolExpr::Const(v) => BoolExpr::Const(!v),
            BoolExpr::Not(inner) => *inner,
            BoolExpr::FieldEq { shift, mask, target } => BoolExpr::FieldNe { shift, mask, target },
            BoolExpr::FieldNe { shift, mask, target } => BoolExpr::FieldEq { shift, mask, target },
            BoolExpr::IntCmp { op, a, b } => {
                let nop = match op {
                    IntCmpOp::Eq => IntCmpOp::Ne,
                    IntCmpOp::Ne => IntCmpOp::Eq,
                    IntCmpOp::Lt => IntCmpOp::Ge,
                    IntCmpOp::Le => IntCmpOp::Gt,
                    IntCmpOp::Gt => IntCmpOp::Le,
                    IntCmpOp::Ge => IntCmpOp::Lt,
                };
                BoolExpr::IntCmp { op: nop, a, b }
            }
            other => BoolExpr::Not(Box::new(other)),
        }
    }

    fn compile_op(&mut self, k: K, a: &'static [Node], sc: &Rc<BScope>) -> Option<TypedExpr<W>> {
        match k {
            K::And => {
                let mut out = Vec::new();
                for x in a {
                    let b = self.compile_bool(x, sc)?;
                    match b {
                        BoolExpr::Const(true) => continue,
                        BoolExpr::Const(false) => {
                            if out.is_empty() {
                                return Some(TypedExpr::Const(Value::Bool(false)));
                            }
                            out.push(BoolExpr::Const(false));
                            break;
                        }
                        BoolExpr::And(sub) => out.extend(sub),
                        other => out.push(other),
                    }
                }
                Some(match out.len() {
                    0 => TypedExpr::Const(Value::Bool(true)),
                    1 => TypedExpr::Bool(out.pop().unwrap()),
                    _ => TypedExpr::Bool(BoolExpr::And(out)),
                })
            }
            K::Or => {
                let mut out = Vec::new();
                for x in a {
                    let b = self.compile_bool(x, sc)?;
                    match b {
                        BoolExpr::Const(false) => continue,
                        BoolExpr::Const(true) => {
                            if out.is_empty() {
                                return Some(TypedExpr::Const(Value::Bool(true)));
                            }
                            out.push(BoolExpr::Const(true));
                            break;
                        }
                        BoolExpr::Or(sub) => out.extend(sub),
                        other => out.push(other),
                    }
                }
                Some(match out.len() {
                    0 => TypedExpr::Const(Value::Bool(false)),
                    1 => TypedExpr::Bool(out.pop().unwrap()),
                    _ => TypedExpr::Bool(BoolExpr::Or(out)),
                })
            }
            K::Not => {
                let b = self.compile_bool(&a[0], sc)?;
                Some(TypedExpr::Bool(self.simplify_not(b)))
            }
            K::Imp => {
                let x = self.compile_bool(&a[0], sc)?;
                match x {
                    BoolExpr::Const(false) => Some(TypedExpr::Const(Value::Bool(true))),
                    BoolExpr::Const(true) => Some(TypedExpr::Bool(self.compile_bool(&a[1], sc)?)),
                    x => {
                        let y = self.compile_bool(&a[1], sc)?;
                        Some(TypedExpr::Bool(BoolExpr::Imp(Box::new(x), Box::new(y))))
                    }
                }
            }
            K::Eqv => {
                let x = self.compile_bool(&a[0], sc)?;
                let y = self.compile_bool(&a[1], sc)?;
                Some(TypedExpr::Bool(BoolExpr::Eqv(Box::new(x), Box::new(y))))
            }
            K::If => {
                let c = self.compile_bool(&a[0], sc)?;
                match c {
                    BoolExpr::Const(true) => self.compile_expr(&a[1], sc),
                    BoolExpr::Const(false) => self.compile_expr(&a[2], sc),
                    c => {
                        let t = self.compile_expr(&a[1], sc)?;
                        let e = self.compile_expr(&a[2], sc)?;
                        self.make_if(c, t, e)
                    }
                }
            }
            K::Eq | K::Ne => {
                let want_eq = k == K::Eq;
                let x = self.compile_expr(&a[0], sc)?;
                let y = self.compile_expr(&a[1], sc)?;
                let eq = self.compile_eq(x, y)?;
                Some(TypedExpr::Bool(if want_eq { eq } else { self.simplify_not(eq) }))
            }
            K::In | K::NotIn => {
                let want_in = k == K::In;
                let x = self.compile_expr(&a[0], sc)?;
                let y = self.compile_expr(&a[1], sc)?;
                let is_in = self.compile_in(x, y)?;
                Some(TypedExpr::Bool(if want_in { is_in } else { self.simplify_not(is_in) }))
            }
            K::Subseteq => {
                let x = self.compile_expr(&a[0], sc)?;
                let y = self.compile_expr(&a[1], sc)?;
                self.compile_subseteq(x, y).map(TypedExpr::Bool)
            }
            K::Cup | K::Diff | K::Cap => self.compile_set_op(k, &a[0], &a[1], sc),
            _ => None,
        }
    }

    fn compile_eq(&self, x: TypedExpr<W>, y: TypedExpr<W>) -> Option<BoolExpr<W>> {
        match (x, y) {
            (TypedExpr::Bail, _) | (_, TypedExpr::Bail) => Some(BoolExpr::Bail),
            (TypedExpr::Const(a), TypedExpr::Const(b)) => Some(match val_eq(&a, &b) {
                Ok(r) => BoolExpr::Const(r),
                Err(_) => BoolExpr::Bail,
            }),
            (TypedExpr::Bool(a), TypedExpr::Bool(b)) => Some(BoolExpr::BoolEq(Box::new(a), Box::new(b))),
            (TypedExpr::Bool(a), TypedExpr::Const(Value::Bool(b))) | (TypedExpr::Const(Value::Bool(b)), TypedExpr::Bool(a)) => {
                Some(if b { a } else { self.simplify_not(a) })
            }
            (TypedExpr::Bool(_), TypedExpr::Const(_)) | (TypedExpr::Const(_), TypedExpr::Bool(_)) => Some(BoolExpr::Bail),

            (TypedExpr::Int(a), TypedExpr::Int(b)) => Some(BoolExpr::IntCmp { op: IntCmpOp::Eq, a: Box::new(a), b: Box::new(b) }),
            (TypedExpr::Int(a), TypedExpr::Const(Value::Int(b))) | (TypedExpr::Const(Value::Int(b)), TypedExpr::Int(a)) => {
                if let IntExpr::Field { shift, mask, lo } = a {
                    let diff = b.checked_sub(lo);
                    if let Some(d) = diff {
                        if d >= 0 && (d as u64) <= mask {
                            return Some(BoolExpr::FieldEq { shift, mask, target: d as u64 });
                        }
                    }
                    return Some(BoolExpr::Const(false));
                }
                Some(BoolExpr::IntCmp { op: IntCmpOp::Eq, a: Box::new(a), b: Box::new(IntExpr::Const(b)) })
            }
            (TypedExpr::Int(_), TypedExpr::Const(_)) | (TypedExpr::Const(_), TypedExpr::Int(_)) => Some(BoolExpr::Bail),

            (TypedExpr::Enum { dom_id: d1, expr: e1 }, TypedExpr::Enum { dom_id: d2, expr: e2 }) if d1 == d2 => {
                Some(BoolExpr::EnumEq(Box::new(e1), Box::new(e2)))
            }
            (TypedExpr::Enum { dom_id, expr }, TypedExpr::Const(v)) | (TypedExpr::Const(v), TypedExpr::Enum { dom_id, expr }) => {
                let sd = &self.layout.scalar_doms[dom_id];
                if val_kind(&v) != Some(sd.kind()) {
                    return Some(BoolExpr::Bail);
                }
                match sd.encode(&v) {
                    Some(code) => {
                        if let EnumExpr::Field { shift, mask } = expr {
                            Some(BoolExpr::FieldEq { shift, mask, target: code })
                        } else {
                            Some(BoolExpr::EnumEq(Box::new(expr), Box::new(EnumExpr::Const(code as u32))))
                        }
                    }
                    None => {
                        if enum_infallible(&expr, &[]) {
                            Some(BoolExpr::Const(false))
                        } else {
                            None
                        }
                    }
                }
            }

            (TypedExpr::Subset { sub_id: s1, expr: e1 }, TypedExpr::Subset { sub_id: s2, expr: e2 }) if s1 == s2 => {
                Some(BoolExpr::SetEq(Box::new(e1), Box::new(e2)))
            }
            (TypedExpr::Subset { sub_id, expr }, TypedExpr::Const(Value::Set(sv)))
            | (TypedExpr::Const(Value::Set(sv)), TypedExpr::Subset { sub_id, expr }) => {
                if has_filter_set(&sv) || !sv.enumerable() {
                    return None;
                }
                let sub = &self.layout.subset_doms[sub_id];
                if let SetK::Interval(lo, hi) = &sv.k {
                    let iv_len = if hi < lo { 0i128 } else { (*hi as i128) - (*lo as i128) + 1 };
                    if iv_len > sub.elems.len() as i128 {
                        return if matches!(expr, SetExpr::Field { .. } | SetExpr::Const(_)) {
                            Some(BoolExpr::Const(false))
                        } else {
                            None
                        };
                    }
                }
                if cheap_enum_cost(&sv).is_none_or(|c| c > 256) {
                    return None;
                }
                let es = sv.elems().ok()?;
                let mut m = 0u64;
                let mut missing = false;
                for elem in es {
                    match sub.index_of(elem) {
                        Ok(Some(idx)) => m |= 1u64 << idx,
                        Ok(None) => missing = true,
                        Err(()) => return None, // mixed/incomparable type: let generic handle exact length-vs-elem semantics
                    }
                }
                if missing {
                    return if matches!(expr, SetExpr::Field { .. } | SetExpr::Const(_)) {
                        Some(BoolExpr::Const(false))
                    } else {
                        None
                    };
                }
                if let SetExpr::Field { shift, mask } = expr {
                    if m == 0 {
                        Some(BoolExpr::FieldZero { shift, mask })
                    } else {
                        Some(BoolExpr::FieldEq { shift, mask, target: m })
                    }
                } else {
                    Some(BoolExpr::SetEq(Box::new(expr), Box::new(SetExpr::Const(m))))
                }
            }
            (TypedExpr::Subset { .. }, TypedExpr::Const(_)) | (TypedExpr::Const(_), TypedExpr::Subset { .. }) => Some(BoolExpr::Bail),

            (TypedExpr::Seq { seq_id: s1, expr: e1 }, TypedExpr::Seq { seq_id: s2, expr: e2 }) if s1 == s2 => {
                Some(BoolExpr::SeqEq(Box::new(e1), Box::new(e2)))
            }
            (TypedExpr::Seq { seq_id, expr }, TypedExpr::Const(Value::Tuple(t)))
            | (TypedExpr::Const(Value::Tuple(t)), TypedExpr::Seq { seq_id, expr }) => {
                let sd = &self.layout.seq_doms[seq_id];
                if t.is_empty() {
                    let lmask = mask64(sd.len_bits);
                    if let SeqExpr::Field { shift, .. } = expr {
                        return Some(BoolExpr::FieldZero { shift, mask: lmask });
                    }
                    return Some(BoolExpr::Not(Box::new(BoolExpr::SeqNonEmpty(Box::new(expr), lmask))));
                }
                if t.len() > sd.max_len {
                    return if matches!(expr, SeqExpr::Field { .. } | SeqExpr::Const(_)) {
                        Some(BoolExpr::Const(false))
                    } else {
                        None
                    };
                }
                let mut raw = t.len() as u64;
                for (i, elem) in t.iter().enumerate() {
                    if val_kind(elem) != Some(sd.elem_dom.kind()) {
                        return None;
                    }
                    match sd.elem_dom.encode(elem) {
                        Some(code) => raw |= code << (sd.len_bits + (i as u32) * sd.elem_bits),
                        None => {
                            return if matches!(expr, SeqExpr::Field { .. } | SeqExpr::Const(_)) {
                                Some(BoolExpr::Const(false))
                            } else {
                                None
                            };
                        }
                    }
                }
                Some(BoolExpr::SeqEq(Box::new(expr), Box::new(SeqExpr::Const(raw))))
            }

            (TypedExpr::Fcn { fcn_id: f1, expr: e1 }, TypedExpr::Fcn { fcn_id: f2, expr: e2 }) if f1 == f2 => {
                Some(BoolExpr::FcnEq(Box::new(e1), Box::new(e2)))
            }
            _ => None,
        }
    }

    fn compile_in(&self, x: TypedExpr<W>, y: TypedExpr<W>) -> Option<BoolExpr<W>> {
        match (x, y) {
            (TypedExpr::Bail, _) | (_, TypedExpr::Bail) => Some(BoolExpr::Bail),
            (TypedExpr::Const(v), TypedExpr::Subset { sub_id, expr }) => {
                let sub = &self.layout.subset_doms[sub_id];
                match sub.index_of(&v) {
                    Ok(Some(idx)) => {
                        if let SetExpr::Field { shift, .. } = expr {
                            Some(BoolExpr::Bit(shift + idx as u32))
                        } else {
                            Some(BoolExpr::SetBitTest(Box::new(expr), idx as u32))
                        }
                    }
                    Ok(None) => {
                        if matches!(expr, SetExpr::Field { .. } | SetExpr::Const(_)) {
                            Some(BoolExpr::Const(false))
                        } else {
                            None
                        }
                    }
                    Err(()) => Some(BoolExpr::Bail),
                }
            }
            (TypedExpr::Int(ie), TypedExpr::Subset { sub_id, expr }) => {
                let sub = &self.layout.subset_doms[sub_id];
                if sub.elem_kind != ValKind::Int {
                    return Some(BoolExpr::Bail);
                }
                let (lo, hi) = sub.int_contig?;
                Some(BoolExpr::SetHasInt { elem: Box::new(ie), set: Box::new(expr), lo, hi })
            }
            (TypedExpr::Enum { dom_id, expr: ee }, TypedExpr::Subset { sub_id, expr: se }) => {
                let sd = &self.layout.scalar_doms[dom_id];
                let sub = &self.layout.subset_doms[sub_id];
                if sd.kind() != sub.elem_kind {
                    return Some(BoolExpr::Bail);
                }
                let mut map = Vec::with_capacity(sd.count());
                for v in sd.all_values() {
                    match sub.index_of(&v) {
                        Ok(Some(idx)) => map.push(idx as i8),
                        Ok(None) => map.push(-1),
                        Err(()) => return None,
                    }
                }
                Some(BoolExpr::SetHasEnum { elem: Box::new(ee), set: Box::new(se), map })
            }
            (lhs, TypedExpr::Const(Value::Set(sv))) => {
                if has_filter_set(&sv) {
                    return None;
                }
                match lhs {
                    TypedExpr::Bool(b) => match &sv.k {
                        SetK::Enum(es)
                            if es.len() == 2
                                && matches!((&es[0], &es[1]), (Value::Bool(false), Value::Bool(true)))
                                && bool_infallible(&b, &[]) =>
                        {
                            Some(BoolExpr::Const(true))
                        }
                        _ => None,
                    },
                    TypedExpr::Int(ie) => match &sv.k {
                        SetK::Interval(lo, hi) => Some(BoolExpr::IntInRange { e: Box::new(ie), lo: *lo, hi: *hi }),
                        SetK::Inf(Inf::Nat) => Some(BoolExpr::IntCmp { op: IntCmpOp::Ge, a: Box::new(ie), b: Box::new(IntExpr::Const(0)) }),
                        SetK::Inf(Inf::Int) | SetK::Inf(Inf::Real) => {
                            if int_infallible(&ie, &[]) {
                                Some(BoolExpr::Const(true))
                            } else {
                                None
                            }
                        }
                        _ if sv.enumerable() => {
                            // F-42 parity: do not swallow membership type errors for non-integer
                            // symbolic constructors (Cross, RecSet, FcnSet, Seq, Subset, KSubset).
                            if matches!(
                                sv.k,
                                SetK::Cross(_)
                                    | SetK::RecSet(..)
                                    | SetK::FcnSet(..)
                                    | SetK::Seq(_)
                                    | SetK::Subset(_)
                                    | SetK::KSubset(..)
                            ) {
                                return None;
                            }
                            if cheap_enum_cost(&sv).is_none_or(|c| c > 256) {
                                return None;
                            }
                            let es = sv.elems().ok()?;
                            if es.is_empty() {
                                if sv.contains(&Value::Int(0)).is_err() {
                                    return None;
                                }
                                return if int_infallible(&ie, &[]) {
                                    Some(BoolExpr::Const(false))
                                } else {
                                    None
                                };
                            }
                            if uniform_kind(es) != Some(ValKind::Int) {
                                return None;
                            }
                            let ivs: Vec<i64> = es.iter().map(|v| match v { Value::Int(i) => *i, _ => unreachable!() }).collect();
                            let lo = *ivs.first().unwrap();
                            let hi = *ivs.last().unwrap();
                            if hi - lo < 64 {
                                let mut m = 0u64;
                                for &x in &ivs {
                                    m |= 1u64 << ((x - lo) as u32);
                                }
                                Some(BoolExpr::IntInBitMask { e: Box::new(ie), lo, mask: m })
                            } else {
                                Some(BoolExpr::IntInList { e: Box::new(ie), vals: ivs })
                            }
                        }
                        _ => None,
                    },
                    TypedExpr::Enum { dom_id, expr } => {
                        let sd = &self.layout.scalar_doms[dom_id];
                        if sd.count() > 64 {
                            return None;
                        }
                        let mut m = 0u64;
                        for (i, v) in sd.all_values().iter().enumerate() {
                            match sv.contains(v) {
                                Ok(true) => m |= 1u64 << i,
                                Ok(false) => {}
                                Err(_) => return None,
                            }
                        }
                        let all_mask = mask64(sd.count() as u32);
                        if m == all_mask && enum_infallible(&expr, &[]) {
                            Some(BoolExpr::Const(true))
                        } else if m == 0 && enum_infallible(&expr, &[]) {
                            Some(BoolExpr::Const(false))
                        } else {
                            Some(BoolExpr::EnumInMask { e: Box::new(expr), mask: m })
                        }
                    }
                    TypedExpr::Fcn { fcn_id, expr } => {
                        if !matches!(expr, FcnExpr::Var { .. } | FcnExpr::Const(_)) {
                            return None;
                        }
                        let fd = &self.layout.fcn_doms[fcn_id];
                        match &sv.k {
                            SetK::FcnSet(d, r) if !has_filter_set(d) && !has_filter_set(r) && d.enumerable() => {
                                if cheap_enum_cost(d).is_none_or(|c| c > 256) {
                                    return None;
                                }
                                let de = d.elems().ok()?;
                                if de.len() != fd.dom.len() || !de.iter().zip(fd.dom.iter()).all(|(a, b)| matches!(val_eq(a, b), Ok(true))) {
                                    return None;
                                }
                                // Check whether every value representable in `fd.val_dom` is guaranteed in `r`!
                                if fd.val_dom.all_values().iter().all(|v| matches!(r.contains(v), Ok(true))) {
                                    Some(BoolExpr::Const(true))
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        }
                    }
                    TypedExpr::Seq { seq_id, expr } => {
                        if !matches!(expr, SeqExpr::Field { .. } | SeqExpr::Const(_)) {
                            return None;
                        }
                        let sd = &self.layout.seq_doms[seq_id];
                        match &sv.k {
                            SetK::Seq(base) if !has_filter_set(base) => {
                                if sd.elem_dom.all_values().iter().all(|v| matches!(base.contains(v), Ok(true))) {
                                    Some(BoolExpr::Const(true))
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        }
                    }
                    TypedExpr::Subset { sub_id, expr } => {
                        let sub = &self.layout.subset_doms[sub_id];
                        match &sv.k {
                            SetK::Subset(base) if !has_filter_set(base) => {
                                let mut allowed = 0u64;
                                for (i, elem) in sub.elems.iter().enumerate() {
                                    match base.contains(elem) {
                                        Ok(true) => allowed |= 1u64 << i,
                                        Ok(false) => {}
                                        Err(_) => return None,
                                    }
                                }
                                let all_m = mask64(sub.bits);
                                if allowed == all_m && matches!(expr, SetExpr::Field { .. } | SetExpr::Const(_)) {
                                    Some(BoolExpr::Const(true))
                                } else {
                                    Some(BoolExpr::SetSubseteq(Box::new(expr), Box::new(SetExpr::Const(allowed))))
                                }
                            }
                            _ => None,
                        }
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn compile_subseteq(&self, x: TypedExpr<W>, y: TypedExpr<W>) -> Option<BoolExpr<W>> {
        match (x, y) {
            (TypedExpr::Subset { sub_id: s1, expr: e1 }, TypedExpr::Subset { sub_id: s2, expr: e2 }) if s1 == s2 => {
                Some(BoolExpr::SetSubseteq(Box::new(e1), Box::new(e2)))
            }
            (TypedExpr::Subset { sub_id, expr }, TypedExpr::Const(Value::Set(sv))) => {
                if has_filter_set(&sv) {
                    return None;
                }
                let sub = &self.layout.subset_doms[sub_id];
                let mut allowed = 0u64;
                for (i, elem) in sub.elems.iter().enumerate() {
                    match sv.contains(elem) {
                        Ok(true) => allowed |= 1u64 << i,
                        Ok(false) => {}
                        Err(_) => return None,
                    }
                }
                let all_m = mask64(sub.bits);
                if allowed == all_m && matches!(expr, SetExpr::Field { .. } | SetExpr::Const(_)) {
                    Some(BoolExpr::Const(true))
                } else {
                    Some(BoolExpr::SetSubseteq(Box::new(expr), Box::new(SetExpr::Const(allowed))))
                }
            }
            _ => None,
        }
    }

    fn compile_set_op(&mut self, k: K, lhs: N, rhs: N, sc: &Rc<BScope>) -> Option<TypedExpr<W>> {
        // Fast path for `S \cup {e}` and `S \ {e}` on Subset variables/expressions
        let x = self.compile_expr(lhs, sc)?;
        if let TypedExpr::Subset { sub_id, expr } = x {
            if matches!(k, K::Cup | K::Diff) {
                if let E::Op(K::SetEnum, es) = &rhs.e {
                    if es.len() == 1 {
                        let elem = self.compile_expr(&es[0], sc)?;
                        let is_cup = k == K::Cup;
                        let sub = self.layout.subset_doms[sub_id].clone();
                        match elem {
                            TypedExpr::Const(v) => match sub.index_of(&v) {
                                Ok(Some(idx)) => {
                                    let bit = 1u64 << idx;
                                    let res = if is_cup {
                                        SetExpr::OrBit(Box::new(expr), bit)
                                    } else {
                                        SetExpr::ClearBit(Box::new(expr), bit)
                                    };
                                    return Some(TypedExpr::Subset { sub_id, expr: res });
                                }
                                Ok(None) => {
                                    return Some(if is_cup {
                                        TypedExpr::Subset { sub_id, expr: SetExpr::Bail }
                                    } else {
                                        TypedExpr::Subset { sub_id, expr }
                                    });
                                }
                                Err(()) => return Some(TypedExpr::Subset { sub_id, expr: SetExpr::Bail }),
                            },
                            TypedExpr::Int(ie) => {
                                if sub.elem_kind != ValKind::Int {
                                    return Some(TypedExpr::Subset { sub_id, expr: SetExpr::Bail });
                                }
                                let (lo, hi) = sub.int_contig?;
                                let res = if is_cup {
                                    SetExpr::AddInt { base: Box::new(expr), elem: Box::new(ie), lo, hi }
                                } else {
                                    SetExpr::RemInt { base: Box::new(expr), elem: Box::new(ie), lo, hi }
                                };
                                return Some(TypedExpr::Subset { sub_id, expr: res });
                            }
                            TypedExpr::Enum { dom_id, expr: ee } => {
                                let sd = &self.layout.scalar_doms[dom_id];
                                if sd.kind() != sub.elem_kind {
                                    return Some(TypedExpr::Subset { sub_id, expr: SetExpr::Bail });
                                }
                                let mut map = Vec::with_capacity(sd.count());
                                for v in sd.all_values() {
                                    match sub.index_of(&v) {
                                        Ok(Some(idx)) => map.push(idx as i8),
                                        Ok(None) => map.push(-1),
                                        Err(()) => return None,
                                    }
                                }
                                let res = if is_cup {
                                    SetExpr::AddEnum { base: Box::new(expr), elem: Box::new(ee), map }
                                } else {
                                    SetExpr::RemEnum { base: Box::new(expr), elem: Box::new(ee), map }
                                };
                                return Some(TypedExpr::Subset { sub_id, expr: res });
                            }
                            TypedExpr::Bail => return Some(TypedExpr::Subset { sub_id, expr: SetExpr::Bail }),
                            _ => return None,
                        }
                    }
                }
            }
            let y = self.compile_expr(rhs, sc)?;
            let rhs_expr = match y {
                TypedExpr::Subset { sub_id: s2, expr: e2 } if s2 == sub_id => e2,
                TypedExpr::Const(Value::Set(sv)) if !has_filter_set(&sv) && sv.enumerable() => {
                    if cheap_enum_cost(&sv).is_none_or(|c| c > 256) {
                        return None;
                    }
                    let sub = &self.layout.subset_doms[sub_id];
                    let mut m = 0u64;
                    for e in sv.elems().ok()? {
                        match sub.index_of(e) {
                            Ok(Some(idx)) => m |= 1u64 << idx,
                            Ok(None) if k != K::Cup => {}
                            _ => return Some(TypedExpr::Subset { sub_id, expr: SetExpr::Bail }),
                        }
                    }
                    SetExpr::Const(m)
                }
                _ => return None,
            };
            let res = match k {
                K::Cup => SetExpr::Union(Box::new(expr), Box::new(rhs_expr)),
                K::Cap => SetExpr::Inter(Box::new(expr), Box::new(rhs_expr)),
                K::Diff => SetExpr::Diff(Box::new(expr), Box::new(rhs_expr)),
                _ => unreachable!(),
            };
            return Some(TypedExpr::Subset { sub_id, expr: res });
        }
        None
    }

    fn compile_fn_app(&mut self, f: N, args: &'static [Node], sc: &Rc<BScope>) -> Option<TypedExpr<W>> {
        // 1. Direct partial evaluation of non-recursive function constructor `[p \in D |-> body][arg]`
        //    (e.g. `sc[<<x, y>>]` in `GameOfLife`) when `arg` is a compile-time constant!
        if let Some((fbounds, fbody, fsc)) = self.resolve_fndef(f, sc, 0) {
            if fbounds.len() == 1
                && fbounds[0].set.is_some()
                && (fbounds[0].tuple.is_some() || fbounds[0].names.as_ref().map_or(false, |ns| ns.len() == 1))
            {
                let mut arg_vals = Vec::with_capacity(args.len());
                let mut all_const = true;
                for a in args {
                    match self.try_eval_const_in_scope(a, sc) {
                        Some(Ok(v)) => arg_vals.push(v),
                        Some(Err(Bail)) => return Some(TypedExpr::Bail),
                        None => {
                            all_const = false;
                            break;
                        }
                    }
                }
                if all_const {
                    let arg_val = if arg_vals.len() == 1 {
                        arg_vals.pop().unwrap()
                    } else {
                        Value::Tuple(TupleV::rc(arg_vals))
                    };
                    let dom_node = fbounds[0].set.as_ref().unwrap();
                    let dom_val = match self.try_eval_const_in_scope(dom_node, &fsc)? {
                        Ok(Value::Set(sv)) if !has_filter_set(&sv) => sv,
                        Ok(_) | Err(Bail) => return Some(TypedExpr::Bail),
                    };
                    match dom_val.contains(&arg_val) {
                        Ok(true) => {}
                        Ok(false) | Err(_) => return Some(TypedExpr::Bail),
                    }
                    let mut inner = fsc;
                    if let Some(tp) = &fbounds[0].tuple {
                        if let Value::Tuple(t) = &arg_val {
                            if t.len() != tp.len() {
                                return Some(TypedExpr::Bail);
                            }
                            for (nm, v) in tp.iter().zip(t.iter()) {
                                inner = BScope::push(&inner, *nm, ScopeBind::Const(v.clone()));
                            }
                        } else {
                            return Some(TypedExpr::Bail);
                        }
                    } else {
                        let nm = fbounds[0].names.as_ref().unwrap()[0];
                        inner = BScope::push(&inner, nm, ScopeBind::Const(arg_val));
                    }
                    return self.compile_expr(fbody, &inner);
                }
            }
        }

        // 2. Function / Sequence state variable application: `v[arg]`
        if args.len() != 1 {
            // Multi-argument `f[a, b]` means `f[<<a, b>>]`: if all args are const, pack tuple!
            let mut arg_vals = Vec::with_capacity(args.len());
            for a in args {
                match self.try_eval_const_in_scope(a, sc)? {
                    Ok(v) => arg_vals.push(v),
                    Err(Bail) => return Some(TypedExpr::Bail),
                }
            }
            let tup = Value::Tuple(TupleV::rc(arg_vals));
            let fv = self.compile_expr(f, sc)?;
            return self.compile_fcn_apply_const(fv, tup);
        }

        let fv = self.compile_expr(f, sc)?;
        let av = self.compile_expr(&args[0], sc)?;

        if let TypedExpr::Const(kv) = av {
            return self.compile_fcn_apply_const(fv, kv);
        }

        match fv {
            TypedExpr::Fcn { fcn_id, expr: FcnExpr::Var { shift, .. } } => {
                let fd = self.layout.fcn_doms[fcn_id].clone();
                match av {
                    TypedExpr::Int(key) => {
                        if fd.dom_kind != ValKind::Int {
                            return Some(TypedExpr::Bail);
                        }
                        let (dom_lo, dom_hi) = fd.int_contig?;
                        match &fd.val_dom {
                            ScalarDom::IntRange { lo, .. } => Some(TypedExpr::Int(IntExpr::FcnIndexInt {
                                var_shift: shift,
                                dom_len: fd.dom.len(),
                                entry_bits: fd.entry_bits,
                                dom_lo,
                                dom_hi,
                                val_lo: *lo,
                                key: Box::new(key),
                            })),
                            ScalarDom::Enum { .. } => {
                                let dom_id = self.register_scalar_dom(fd.val_dom.clone());
                                Some(TypedExpr::Enum {
                                    dom_id,
                                    expr: EnumExpr::FcnIndexInt {
                                        var_shift: shift,
                                        dom_len: fd.dom.len(),
                                        entry_bits: fd.entry_bits,
                                        dom_lo,
                                        dom_hi,
                                        key: Box::new(key),
                                    },
                                })
                            }
                            ScalarDom::Bool => {
                                Some(TypedExpr::Bool(BoolExpr::IntCmp {
                                    op: IntCmpOp::Ne,
                                    a: Box::new(IntExpr::FcnIndexInt {
                                        var_shift: shift,
                                        dom_len: fd.dom.len(),
                                        entry_bits: fd.entry_bits,
                                        dom_lo,
                                        dom_hi,
                                        val_lo: 0,
                                        key: Box::new(key),
                                    }),
                                    b: Box::new(IntExpr::Const(0)),
                                }))
                            }
                        }
                    }
                    TypedExpr::Enum { dom_id: kdom, expr: key } => {
                        let ksd = &self.layout.scalar_doms[kdom];
                        if ksd.kind() != fd.dom_kind {
                            return Some(TypedExpr::Bail);
                        }
                        // Check 1-to-1 identity mapping between key enum domain and fcn.dom
                        if ksd.count() != fd.dom.len()
                            || !ksd.all_values().iter().zip(fd.dom.iter()).all(|(a, b)| matches!(val_eq(a, b), Ok(true)))
                        {
                            return None;
                        }
                        match &fd.val_dom {
                            ScalarDom::IntRange { lo, .. } => Some(TypedExpr::Int(IntExpr::FcnIndexEnum {
                                var_shift: shift,
                                dom_len: fd.dom.len(),
                                entry_bits: fd.entry_bits,
                                val_lo: *lo,
                                key: Box::new(key),
                            })),
                            ScalarDom::Enum { .. } => {
                                let dom_id = self.register_scalar_dom(fd.val_dom.clone());
                                Some(TypedExpr::Enum {
                                    dom_id,
                                    expr: EnumExpr::FcnIndexEnum {
                                        var_shift: shift,
                                        dom_len: fd.dom.len(),
                                        entry_bits: fd.entry_bits,
                                        key: Box::new(key),
                                    },
                                })
                            }
                            ScalarDom::Bool => Some(TypedExpr::Bool(BoolExpr::IntCmp {
                                op: IntCmpOp::Ne,
                                a: Box::new(IntExpr::FcnIndexEnum {
                                    var_shift: shift,
                                    dom_len: fd.dom.len(),
                                    entry_bits: fd.entry_bits,
                                    val_lo: 0,
                                    key: Box::new(key),
                                }),
                                b: Box::new(IntExpr::Const(0)),
                            })),
                        }
                    }
                    TypedExpr::Bail => Some(TypedExpr::Bail),
                    _ => None,
                }
            }
            TypedExpr::Seq { seq_id, expr } => {
                let idx = self.as_int(av)?;
                let sd = self.layout.seq_doms[seq_id].clone();
                let lmask = mask64(sd.len_bits);
                let emask = mask64(sd.elem_bits);
                match &sd.elem_dom {
                    ScalarDom::IntRange { lo, .. } => Some(TypedExpr::Int(IntExpr::SeqIndexInt {
                        seq: Box::new(expr),
                        len_mask: lmask,
                        len_bits: sd.len_bits,
                        elem_bits: sd.elem_bits,
                        elem_mask: emask,
                        lo: *lo,
                        idx: Box::new(idx),
                    })),
                    ScalarDom::Enum { .. } => {
                        let dom_id = self.register_scalar_dom(sd.elem_dom.clone());
                        Some(TypedExpr::Enum {
                            dom_id,
                            expr: EnumExpr::SeqIndex {
                                seq: Box::new(expr),
                                len_mask: lmask,
                                len_bits: sd.len_bits,
                                elem_bits: sd.elem_bits,
                                elem_mask: emask,
                                idx: Box::new(idx),
                            },
                        })
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn compile_fcn_apply_const(&mut self, fv: TypedExpr<W>, kv: Value) -> Option<TypedExpr<W>> {
        match fv {
            TypedExpr::Fcn { fcn_id, expr: FcnExpr::Var { shift, .. } } => {
                let fd = self.layout.fcn_doms[fcn_id].clone();
                if val_kind(&kv) != Some(fd.dom_kind) {
                    return Some(TypedExpr::Bail);
                }
                let idx = match bsearch(&fd.dom, &kv) {
                    Ok(Some(i)) => i,
                    Ok(None) | Err(_) => return Some(TypedExpr::Bail),
                };
                let eshift = shift + fd.entry_shift(idx);
                let emask = mask64(fd.entry_bits);
                match &fd.val_dom {
                    ScalarDom::Bool => Some(TypedExpr::Bool(BoolExpr::Bit(eshift))),
                    ScalarDom::IntRange { lo, .. } => Some(TypedExpr::Int(IntExpr::Field { shift: eshift, mask: emask, lo: *lo })),
                    ScalarDom::Enum { .. } => {
                        let dom_id = self.register_scalar_dom(fd.val_dom.clone());
                        Some(TypedExpr::Enum { dom_id, expr: EnumExpr::Field { shift: eshift, mask: emask } })
                    }
                }
            }
            TypedExpr::Seq { seq_id, expr } => {
                let i = match kv {
                    Value::Int(i) => i,
                    _ => return Some(TypedExpr::Bail),
                };
                let sd = self.layout.seq_doms[seq_id].clone();
                let lmask = mask64(sd.len_bits);
                let emask = mask64(sd.elem_bits);
                match &sd.elem_dom {
                    ScalarDom::IntRange { lo, .. } => Some(TypedExpr::Int(IntExpr::SeqIndexInt {
                        seq: Box::new(expr),
                        len_mask: lmask,
                        len_bits: sd.len_bits,
                        elem_bits: sd.elem_bits,
                        elem_mask: emask,
                        lo: *lo,
                        idx: Box::new(IntExpr::Const(i)),
                    })),
                    ScalarDom::Enum { .. } => {
                        let dom_id = self.register_scalar_dom(sd.elem_dom.clone());
                        Some(TypedExpr::Enum {
                            dom_id,
                            expr: EnumExpr::SeqIndex {
                                seq: Box::new(expr),
                                len_mask: lmask,
                                len_bits: sd.len_bits,
                                elem_bits: sd.elem_bits,
                                elem_mask: emask,
                                idx: Box::new(IntExpr::Const(i)),
                            },
                        })
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn compile_except(&mut self, base: N, updates: &'static [(Vec<Node>, Node)], sc: &Rc<BScope>) -> Option<TypedExpr<W>> {
        let base_te = self.compile_expr(base, sc)?;
        let (fcn_id, base_fe) = match base_te {
            TypedExpr::Fcn { fcn_id, expr } => (fcn_id, expr),
            _ => return None,
        };
        let fd = self.layout.fcn_doms[fcn_id].clone();
        let val_dom_id = self.register_scalar_dom(fd.val_dom.clone());
        let needs_at = updates.iter().any(|(_, v)| node_uses_at(v));
        let (at_slot, at_int_lo, val_sc) = if needs_at {
            let slot = self.alloc_slot()?;
            let int_lo = match &fd.val_dom {
                ScalarDom::IntRange { lo, .. } => Some(*lo),
                _ => None,
            };
            let sc2 = BScope::push_at(sc, ScopeBind::At { slot, dom: fd.val_dom.clone(), dom_id: val_dom_id });
            (Some(slot), int_lo, sc2)
        } else {
            (None, None, sc.clone())
        };

        let mut compiled_ups = Vec::with_capacity(updates.len());
        for (path, val_node) in updates {
            if path.len() != 1 {
                return None;
            }
            let key_te = self.compile_expr(&path[0], sc)?;
            let ukey = match key_te {
                TypedExpr::Const(kv) => {
                    if val_kind(&kv) != Some(fd.dom_kind) {
                        return None; // let generic Checker handle out-of-domain / type error
                    }
                    let idx = match bsearch(&fd.dom, &kv) {
                        Ok(Some(i)) => i,
                        _ => return None, // out-of-domain EXCEPT key -> decline so generic Checker handles exact semantics
                    };
                    FcnUpdateKey::ConstIdx(idx)
                }
                TypedExpr::Int(key) => {
                    if fd.dom_kind != ValKind::Int {
                        return None;
                    }
                    let (dom_lo, dom_hi) = fd.int_contig?;
                    FcnUpdateKey::IntKey { key, dom_lo, dom_hi }
                }
                TypedExpr::Enum { dom_id: kdom, expr: key } => {
                    let ksd = &self.layout.scalar_doms[kdom];
                    if ksd.kind() != fd.dom_kind
                        || ksd.count() != fd.dom.len()
                        || !ksd.all_values().iter().zip(fd.dom.iter()).all(|(a, b)| matches!(val_eq(a, b), Ok(true)))
                    {
                        return None;
                    }
                    FcnUpdateKey::EnumKey { key }
                }
                _ => return None,
            };
            let val_te = self.compile_expr(val_node, &val_sc)?;
            let entry = self.as_fcn_entry(val_te, &fd.val_dom, Some(val_dom_id))?;
            compiled_ups.push((ukey, entry));
        }

        Some(TypedExpr::Fcn {
            fcn_id,
            expr: FcnExpr::Except {
                base: Box::new(base_fe),
                dom_len: fd.dom.len(),
                entry_bits: fd.entry_bits,
                at_slot,
                at_int_lo,
                updates: compiled_ups,
            },
        })
    }

    fn compile_fndef_general(&mut self, bounds: &'static [Bound], body: N, sc: &Rc<BScope>) -> Option<TypedExpr<W>> {
        // Find if any FcnDom matches the bound set (only used when FnDef appears outside direct var assignment)
        if bounds.len() != 1 || bounds[0].set.is_none() {
            return None;
        }
        let dom_sv = match self.try_eval_const_in_scope(bounds[0].set.as_ref().unwrap(), sc)? {
            Ok(Value::Set(sv)) if !has_filter_set(&sv) && sv.enumerable() => sv,
            _ => return None,
        };
        if cheap_enum_cost(&dom_sv).is_none_or(|c| c > 256) {
            return None;
        }
        let dom_es = dom_sv.elems().ok()?;
        let fcn_id = self.layout.fcn_doms.iter().position(|fd| {
            fd.dom.len() == dom_es.len() && fd.dom.iter().zip(dom_es.iter()).all(|(a, b)| matches!(val_eq(a, b), Ok(true)))
        })?;
        self.compile_fndef_for_fcn(fcn_id, bounds, body, sc)
    }

    fn compile_fndef_for_fcn(&mut self, fcn_id: usize, bounds: &'static [Bound], body: N, sc: &Rc<BScope>) -> Option<TypedExpr<W>> {
        if bounds.len() != 1 || bounds[0].set.is_none() {
            return None;
        }
        let b = &bounds[0];
        if b.tuple.is_none() && !b.names.as_ref().map_or(false, |ns| ns.len() == 1) {
            return None;
        }
        let dom_sv = match self.try_eval_const_in_scope(b.set.as_ref().unwrap(), sc)? {
            Ok(Value::Set(sv)) if !has_filter_set(&sv) && sv.enumerable() => sv,
            _ => return None,
        };
        if cheap_enum_cost(&dom_sv).is_none_or(|c| c > 256) {
            return None;
        }
        let dom_es = dom_sv.elems().ok()?;
        let fd = self.layout.fcn_doms[fcn_id].clone();
        if dom_es.len() != fd.dom.len() || !dom_es.iter().zip(fd.dom.iter()).all(|(a, b)| matches!(val_eq(a, b), Ok(true))) {
            return None;
        }
        let val_dom_id = self.register_scalar_dom(fd.val_dom.clone());
        let mut entries = Vec::with_capacity(fd.dom.len());
        for d in &fd.dom {
            let mut inner = sc.clone();
            if let Some(tp) = &b.tuple {
                if let Value::Tuple(t) = d {
                    if t.len() != tp.len() {
                        return None;
                    }
                    for (nm, v) in tp.iter().zip(t.iter()) {
                        inner = BScope::push(&inner, *nm, ScopeBind::Const(v.clone()));
                    }
                } else {
                    return None;
                }
            } else {
                inner = BScope::push(&inner, b.names.as_ref().unwrap()[0], ScopeBind::Const(d.clone()));
            }
            let te = self.compile_expr(body, &inner)?;
            let mut ent = self.as_fcn_entry(te, &fd.val_dom, Some(val_dom_id))?;
            if let FcnEntryExpr::Bool(ref b) = ent {
                if let Some(pr) = try_fold_pop_rule(b) {
                    ent = FcnEntryExpr::Bool(pr);
                }
            }
            entries.push(ent);
        }
        if fd.entry_bits == 1 && !entries.is_empty() && entries.iter().all(|e| matches!(e, FcnEntryExpr::Bool(BoolExpr::PopRule { .. }))) {
            let mut cells = Vec::with_capacity(entries.len());
            for (i, e) in entries.into_iter().enumerate() {
                if let FcnEntryExpr::Bool(BoolExpr::PopRule { self_bit, nbr_mask, alive_lut, dead_lut }) = e {
                    let dst_bit = (fd.dom.len() - 1 - i) as u32;
                    cells.push(PopGridCell { dst_bit, self_bit, nbr_mask, alive_lut, dead_lut });
                }
            }
            return Some(TypedExpr::Fcn { fcn_id, expr: FcnExpr::BoolPopGrid { cells } });
        }
        Some(TypedExpr::Fcn {
            fcn_id,
            expr: FcnExpr::Construct { dom_len: fd.dom.len(), entry_bits: fd.entry_bits, entries },
        })
    }

    fn compile_quant(&mut self, forall: bool, bounds: &'static [Bound], body: N, sc: &Rc<BScope>) -> Option<TypedExpr<W>> {
        // Flatten multiple bounds/names in exact TLC order (first varies fastest -> last is outermost loop!)
        let mut flat: Vec<(Name, N)> = Vec::new();
        for b in bounds {
            if b.tuple.is_some() || b.set.is_none() {
                return None;
            }
            let snode = b.set.as_ref().unwrap();
            for &nm in b.names.as_ref()? {
                flat.push((nm, snode));
            }
        }
        if flat.is_empty() {
            return None;
        }
        let q = self.compile_quant_rec(forall, &flat, flat.len() - 1, body, sc)?;
        Some(TypedExpr::Bool(optimize_quant(q, &[])))
    }

    fn compile_quant_rec(&mut self, forall: bool, flat: &[(Name, N)], i: usize, body: N, sc: &Rc<BScope>) -> Option<BoolExpr<W>> {
        let (nm, snode) = flat[i];
        let set_te = self.compile_expr(snode, sc)?;
        match set_te {
            TypedExpr::Const(Value::Set(sv)) if !has_filter_set(&sv) && sv.enumerable() => {
                // Single-variable small constant domain: unroll directly so `owner[Left(seat)]` folds to `FieldEq`!
                // F-05: check cheap cardinality bound BEFORE calling `sv.elems()` so huge intervals
                // go straight to `SetK::Interval` without materializing.
                if flat.len() == 1 && cheap_enum_cost(&sv).is_some_and(|c| c <= 8) {
                    let elems = sv.elems().ok()?;
                    if elems.is_empty() {
                        return Some(BoolExpr::Const(forall));
                    }
                    if elems.len() <= 8 {
                        let elems_owned = elems.to_vec();
                        let mut parts = Vec::with_capacity(elems_owned.len());
                        for elem in elems_owned {
                            let inner = BScope::push(sc, nm, ScopeBind::Const(elem));
                            let b = self.compile_bool(body, &inner)?;
                            if forall {
                                match b {
                                    BoolExpr::Const(true) => continue,
                                    BoolExpr::Const(false) => {
                                        if parts.is_empty() {
                                            return Some(BoolExpr::Const(false));
                                        }
                                        parts.push(BoolExpr::Const(false));
                                        break;
                                    }
                                    other => parts.push(other),
                                }
                            } else {
                                match b {
                                    BoolExpr::Const(false) => continue,
                                    BoolExpr::Const(true) => {
                                        if parts.is_empty() {
                                            return Some(BoolExpr::Const(true));
                                        }
                                        parts.push(BoolExpr::Const(true));
                                        break;
                                    }
                                    other => parts.push(other),
                                }
                            }
                        }
                        return Some(match parts.len() {
                            0 => BoolExpr::Const(forall),
                            1 => parts.pop().unwrap(),
                            _ => if forall { BoolExpr::And(parts) } else { BoolExpr::Or(parts) },
                        });
                    }
                }
                if let SetK::Interval(lo, hi) = &sv.k {
                    let slot = self.alloc_slot()?;
                    let inner = BScope::push(sc, nm, ScopeBind::IntSlot(slot));
                    let b = if i == 0 {
                        self.compile_bool(body, &inner)?
                    } else {
                        self.compile_quant_rec(forall, flat, i - 1, body, &inner)?
                    };
                    return Some(BoolExpr::QuantInt { forall, lo: *lo, hi: *hi, slot, body: Box::new(b) });
                }
                if cheap_enum_cost(&sv).is_none_or(|c| c > 4096) {
                    return None;
                }
                let elems = sv.elems().ok()?.to_vec();
                if elems.is_empty() {
                    return Some(BoolExpr::Const(forall));
                }
                if let Some(sd) = ScalarDom::from_set(&sv) {
                    if let ScalarDom::IntRange { lo, hi, .. } = sd {
                        let slot = self.alloc_slot()?;
                        let inner = BScope::push(sc, nm, ScopeBind::IntSlot(slot));
                        let b = if i == 0 {
                            self.compile_bool(body, &inner)?
                        } else {
                            self.compile_quant_rec(forall, flat, i - 1, body, &inner)?
                        };
                        return Some(BoolExpr::QuantInt { forall, lo, hi, slot, body: Box::new(b) });
                    }
                    let count = sd.count() as u32;
                    let dom_id = self.register_scalar_dom(sd);
                    let slot = self.alloc_slot()?;
                    let inner = BScope::push(sc, nm, ScopeBind::EnumSlot { slot, dom_id });
                    let b = if i == 0 {
                        self.compile_bool(body, &inner)?
                    } else {
                        self.compile_quant_rec(forall, flat, i - 1, body, &inner)?
                    };
                    return Some(BoolExpr::QuantIdx { forall, count, slot, body: Box::new(b) });
                }
                // Small general constant set: unroll in canonical order
                if elems.len() <= 16 {
                    let mut parts = Vec::with_capacity(elems.len());
                    for elem in elems {
                        let inner = BScope::push(sc, nm, ScopeBind::Const(elem));
                        let b = if i == 0 {
                            self.compile_bool(body, &inner)?
                        } else {
                            self.compile_quant_rec(forall, flat, i - 1, body, &inner)?
                        };
                        parts.push(b);
                    }
                    return Some(if forall { BoolExpr::And(parts) } else { BoolExpr::Or(parts) });
                }
                None
            }
            TypedExpr::Subset { sub_id, expr } => {
                let sub = self.layout.subset_doms[sub_id].clone();
                let slot = self.alloc_slot()?;
                let (elem_vals, inner) = if sub.elem_kind == ValKind::Int {
                    let ivs: Vec<i64> = sub.elems.iter().map(|v| match v { Value::Int(x) => *x, _ => unreachable!() }).collect();
                    (Some(ivs), BScope::push(sc, nm, ScopeBind::IntSlot(slot)))
                } else {
                    let sd = ScalarDom::Enum { vals: sub.elems, kind: sub.elem_kind, bits: bits_for(sub.bits as u64) };
                    let dom_id = self.register_scalar_dom(sd);
                    (None, BScope::push(sc, nm, ScopeBind::EnumSlot { slot, dom_id }))
                };
                let b = if i == 0 {
                    self.compile_bool(body, &inner)?
                } else {
                    self.compile_quant_rec(forall, flat, i - 1, body, &inner)?
                };
                Some(BoolExpr::QuantSet { forall, set: Box::new(expr), elem_vals, slot, body: Box::new(b) })
            }
            _ => None,
        }
    }

    fn compile_choose(&mut self, bound: &'static Bound, body: N, sc: &Rc<BScope>) -> Option<TypedExpr<W>> {
        // If `CHOOSE x \in S : P(x)` has constant `S`, unroll/compile if small; otherwise decline
        let (nm, snode) = match (&bound.names, &bound.tuple, &bound.set) {
            (Some(ns), None, Some(s)) if ns.len() == 1 => (ns[0], &**s),
            _ => return None,
        };
        let sv = match self.try_eval_const_in_scope(snode, sc)? {
            Ok(Value::Set(sv)) if !has_filter_set(&sv) && sv.enumerable() => sv,
            Ok(_) | Err(Bail) => return Some(TypedExpr::Bail),
        };
        if cheap_enum_cost(&sv).is_none_or(|c| c > 16) {
            return None;
        }
        let elems = sv.elems().ok()?.to_vec();
        if elems.is_empty() {
            return Some(TypedExpr::Bail);
        }
        if elems.len() > 16 {
            return None;
        }
        let mut cur = TypedExpr::Bail;
        for elem in elems.into_iter().rev() {
            let inner = BScope::push(sc, nm, ScopeBind::Const(elem.clone()));
            let cond = self.compile_bool(body, &inner)?;
            cur = self.make_if(cond, TypedExpr::Const(elem), cur)?;
        }
        Some(cur)
    }

    fn compile_var_expr(&mut self, var_idx: usize, rhs: N, sc: &Rc<BScope>) -> Option<VarExpr<W>> {
        // Soundness: RHS of `v' = rhs` must not read primed variables (level <= 1)
        if level_of(rhs) >= 2 {
            return None;
        }
        let info = self.layout.vars[var_idx].clone();
        // Fast path: `[p \in D |-> body]` assigned directly to a Fcn variable
        if let VarDom::Fcn(_) = &info.dom {
            if let E::FnDef { bounds, body, is_rec, .. } = &rhs.e {
                if !is_rec.get() {
                    if let Some(TypedExpr::Fcn { expr, .. }) = self.compile_fndef_for_fcn(info.table_id, bounds, body, sc) {
                        return Some(VarExpr::Fcn(expr));
                    }
                }
            }
        }
        let te = self.compile_expr(rhs, sc)?;
        match &info.dom {
            VarDom::Scalar(ScalarDom::Bool) => Some(VarExpr::Bool(self.as_bool(te)?)),
            VarDom::Scalar(ScalarDom::IntRange { lo, hi, .. }) => {
                Some(VarExpr::IntRange { expr: self.as_int(te)?, lo: *lo, hi: *hi })
            }
            VarDom::Scalar(sd @ ScalarDom::Enum { .. }) => match te {
                TypedExpr::Enum { dom_id, expr } if dom_id == info.table_id || self.same_enum_dom(dom_id, sd) => {
                    Some(VarExpr::Enum(expr))
                }
                TypedExpr::Const(v) => match sd.encode(&v) {
                    Some(code) => Some(VarExpr::Enum(EnumExpr::Const(code as u32))),
                    None => Some(VarExpr::Enum(EnumExpr::Bail)),
                },
                TypedExpr::Bail => Some(VarExpr::Enum(EnumExpr::Bail)),
                _ => None,
            },
            VarDom::Subset(sub) => match te {
                TypedExpr::Subset { sub_id, expr } if sub_id == info.table_id => Some(VarExpr::Subset(expr)),
                TypedExpr::Const(Value::Set(sv)) if !has_filter_set(&sv) && sv.enumerable() => {
                    if cheap_enum_cost(&sv).is_none_or(|c| c > 256) {
                        return None;
                    }
                    let mut m = 0u64;
                    for e in sv.elems().ok()? {
                        match sub.index_of(e) {
                            Ok(Some(idx)) => m |= 1u64 << idx,
                            _ => return Some(VarExpr::Subset(SetExpr::Bail)),
                        }
                    }
                    Some(VarExpr::Subset(SetExpr::Const(m)))
                }
                TypedExpr::Bail => Some(VarExpr::Subset(SetExpr::Bail)),
                _ => None,
            },
            VarDom::Seq(sd) => match te {
                TypedExpr::Seq { seq_id, expr } if seq_id == info.table_id => Some(VarExpr::Seq(expr)),
                TypedExpr::Const(Value::Tuple(t)) => {
                    if t.len() > sd.max_len {
                        return Some(VarExpr::Seq(SeqExpr::Bail));
                    }
                    let mut raw = t.len() as u64;
                    for (i, e) in t.iter().enumerate() {
                        match sd.elem_dom.encode(e) {
                            Some(code) => raw |= code << (sd.len_bits + (i as u32) * sd.elem_bits),
                            None => return Some(VarExpr::Seq(SeqExpr::Bail)),
                        }
                    }
                    Some(VarExpr::Seq(SeqExpr::Const(raw)))
                }
                TypedExpr::Bail => Some(VarExpr::Seq(SeqExpr::Bail)),
                _ => None,
            },
            VarDom::Fcn(fd) => match te {
                TypedExpr::Fcn { fcn_id, expr } if fcn_id == info.table_id => {
                    // Optimize `[v EXCEPT ![const_idx] = val]` on `v` itself into `FcnPatchConst`!
                    if let FcnExpr::Except { base, dom_len, entry_bits, at_slot, at_int_lo, mut updates } = expr {
                        if updates.len() == 1 {
                            if let FcnExpr::Var { shift: src_shift, mask: src_mask } = *base {
                                if let FcnUpdateKey::ConstIdx(idx) = updates[0].0 {
                                    let eshift = ((dom_len - 1 - idx) as u32) * entry_bits;
                                    let (_, val) = updates.pop().unwrap();
                                    return Some(VarExpr::FcnPatchConst {
                                        src_var_shift: src_shift,
                                        src_mask,
                                        entry_shift: eshift,
                                        entry_bits,
                                        at_slot,
                                        at_int_lo,
                                        val,
                                    });
                                }
                            }
                        }
                        return Some(VarExpr::Fcn(FcnExpr::Except {
                            base,
                            dom_len,
                            entry_bits,
                            at_slot,
                            at_int_lo,
                            updates,
                        }));
                    }
                    Some(VarExpr::Fcn(expr))
                }
                TypedExpr::Const(v) => {
                    let dom_e = domain_elems(&v).ok()?;
                    if dom_e.len() != fd.dom.len() || !dom_e.iter().zip(fd.dom.iter()).all(|(a, b)| matches!(val_eq(a, b), Ok(true))) {
                        return Some(VarExpr::Fcn(FcnExpr::Bail));
                    }
                    let fvals = fcn_values(&v).ok()?;
                    let mut out = W::ZERO;
                    let emask = mask64(fd.entry_bits);
                    for (idx, fv) in fvals.iter().enumerate() {
                        match fd.val_dom.encode(fv) {
                            Some(code) => out = out.set_u64(fd.entry_shift(idx), emask, code),
                            None => return Some(VarExpr::Fcn(FcnExpr::Bail)),
                        }
                    }
                    Some(VarExpr::Fcn(FcnExpr::Const(out)))
                }
                TypedExpr::Bail => Some(VarExpr::Fcn(FcnExpr::Bail)),
                _ => None,
            },
        }
    }

    // ---- Action Compiler ----

    fn unchanged_vars(&self, e: N, out: &mut Vec<usize>, depth: u32) -> bool {
        if depth > 16 {
            return false;
        }
        if let Some(vi) = plain_var_idx(e) {
            out.push(vi);
            return true;
        }
        match &e.e {
            E::Op(K::Tuple, items) => items.iter().all(|x| self.unchanged_vars(x, out, depth + 1)),
            E::App { args, sel: None, r, .. } if args.is_empty() => match r.get() {
                Res::Def(d) => {
                    let d = d.resolved();
                    match d.body.get() {
                        Some(b) if d.builtin.get().is_none() && d.inst.is_none() && d.params.is_empty() && matches!(b.e, E::Op(K::Tuple, _)) => {
                            self.unchanged_vars(b, out, depth + 1)
                        }
                        _ => false,
                    }
                }
                _ => false,
            },
            _ => false,
        }
    }

    fn compile_action(&mut self, n: N, sc: &Rc<BScope>) -> Option<BAction<W>> {
        self.budget -= 1;
        if self.budget < 0 {
            return None;
        }
        match &n.e {
            E::Op(K::And, items) => {
                let mut compiled = Vec::with_capacity(items.len());
                for x in items {
                    let a = self.compile_action(x, sc)?;
                    match a {
                        BAction::And(sub) => compiled.extend(sub),
                        BAction::Guard(BoolExpr::Const(true)) => {}
                        other => compiled.push(other),
                    }
                }
                Some(self.try_fuse_det(compiled))
            }
            E::Op(K::Or, items) => {
                let mut out = Vec::with_capacity(items.len());
                for x in items {
                    out.push(self.compile_action(x, sc)?);
                }
                Some(BAction::Or(out))
            }
            E::Op(K::If, a) => {
                let c = self.compile_bool(&a[0], sc)?;
                match c {
                    BoolExpr::Const(true) => self.compile_action(&a[1], sc),
                    BoolExpr::Const(false) => self.compile_action(&a[2], sc),
                    c => {
                        let t = self.compile_action(&a[1], sc)?;
                        let e = self.compile_action(&a[2], sc)?;
                        Some(BAction::If(c, Box::new(t), Box::new(e)))
                    }
                }
            }
            E::Op(K::Eq, a) => {
                if let E::Op(K::Prime, p) = &a[0].e {
                    let vi = plain_var_idx(&p[0])?;
                    let info = &self.layout.vars[vi];
                    let shift = info.shift;
                    let mask = word_mask::<W>(info.bits);
                    let expr = self.compile_var_expr(vi, &a[1], sc)?;
                    return Some(BAction::Assign { var_idx: vi, shift, mask, expr });
                }
                if level_of(n) >= 2 {
                    return None;
                }
                Some(BAction::Guard(self.compile_bool(n, sc)?))
            }
            E::Op(K::In, a) => {
                if let E::Op(K::Prime, p) = &a[0].e {
                    let vi = plain_var_idx(&p[0])?;
                    let sv = match self.try_eval_const_in_scope(&a[1], sc)? {
                        Ok(Value::Set(sv)) if !has_filter_set(&sv) && sv.enumerable() => sv,
                        _ => return None,
                    };
                    let info = self.layout.vars[vi].clone();
                    let mask = word_mask::<W>(info.bits);
                    match &info.dom {
                        VarDom::Scalar(ScalarDom::Bool) => {
                            if cheap_enum_cost(&sv).is_none_or(|c| c > 64) {
                                return None;
                            }
                            let mut vals = Vec::new();
                            for e in sv.elems().ok()? {
                                if let Value::Bool(b) = e {
                                    vals.push(*b as u64);
                                } else {
                                    return None;
                                }
                            }
                            return Some(BAction::AssignInVals { var_idx: vi, shift: info.shift, mask, vals });
                        }
                        VarDom::Scalar(ScalarDom::IntRange { lo, hi, .. }) => {
                            if let SetK::Interval(slo, shi) = &sv.k {
                                if *slo > *shi {
                                    return Some(BAction::AssignInVals { var_idx: vi, shift: info.shift, mask, vals: Vec::new() });
                                }
                                if *slo >= *lo && *shi <= *hi {
                                    return Some(BAction::AssignInRange {
                                        var_idx: vi,
                                        shift: info.shift,
                                        mask,
                                        lo: (*slo - *lo) as u64,
                                        hi: (*shi - *lo) as u64,
                                    });
                                }
                                return None;
                            }
                            if cheap_enum_cost(&sv).is_none_or(|c| c > 1024) {
                                return None;
                            }
                            let mut vals = Vec::new();
                            for e in sv.elems().ok()? {
                                let code = match e {
                                    Value::Int(x) if *x >= *lo && *x <= *hi => (*x - *lo) as u64,
                                    _ => return None,
                                };
                                vals.push(code);
                            }
                            return Some(BAction::AssignInVals { var_idx: vi, shift: info.shift, mask, vals });
                        }
                        VarDom::Scalar(sd @ ScalarDom::Enum { .. }) => {
                            if cheap_enum_cost(&sv).is_none_or(|c| c > 1024) {
                                return None;
                            }
                            let mut vals = Vec::new();
                            for e in sv.elems().ok()? {
                                vals.push(sd.encode(e)?);
                            }
                            return Some(BAction::AssignInVals { var_idx: vi, shift: info.shift, mask, vals });
                        }
                        _ => return None,
                    }
                }
                if level_of(n) >= 2 {
                    return None;
                }
                Some(BAction::Guard(self.compile_bool(n, sc)?))
            }
            E::Op(K::Unchanged, a) => {
                let mut idxs = Vec::new();
                if !self.unchanged_vars(&a[0], &mut idxs, 0) {
                    return None;
                }
                let mut var_mask = 0u128;
                let mut bit_mask = W::ZERO;
                let mut vars = Vec::with_capacity(idxs.len());
                for vi in idxs {
                    let info = &self.layout.vars[vi];
                    let vm = word_mask::<W>(info.bits);
                    if (var_mask & (1u128 << vi)) == 0 {
                        var_mask |= 1u128 << vi;
                        bit_mask = bit_mask.bitor(vm.shl(info.shift));
                    }
                    vars.push((vi, info.shift, vm));
                }
                Some(BAction::Unchanged { var_mask, bit_mask, vars })
            }
            E::Op(K::Imp | K::Subseteq | K::BoxAct | K::AngleAct | K::Cdot, _) => None,
            E::Quant { forall: false, bounds, body } => {
                if bounds.len() != 1 || bounds[0].tuple.is_some() || bounds[0].set.is_none() {
                    return None;
                }
                let ns = bounds[0].names.as_ref()?;
                if ns.len() != 1 {
                    return None;
                }
                let nm = ns[0];
                let set_te = self.compile_expr(bounds[0].set.as_ref().unwrap(), sc)?;
                match set_te {
                    TypedExpr::Const(Value::Set(sv)) if !has_filter_set(&sv) && sv.enumerable() => {
                        if let SetK::Interval(lo, hi) = &sv.k {
                            let slot = self.alloc_slot()?;
                            let inner = BScope::push(sc, nm, ScopeBind::IntSlot(slot));
                            let b = self.compile_action(body, &inner)?;
                            return Some(BAction::ExistsInt { lo: *lo, hi: *hi, slot, body: Box::new(b) });
                        }
                        if let Some(sd) = ScalarDom::from_set(&sv) {
                            if let ScalarDom::IntRange { lo, hi, .. } = sd {
                                let slot = self.alloc_slot()?;
                                let inner = BScope::push(sc, nm, ScopeBind::IntSlot(slot));
                                let b = self.compile_action(body, &inner)?;
                                return Some(BAction::ExistsInt { lo, hi, slot, body: Box::new(b) });
                            }
                            let count = sd.count() as u32;
                            let dom_id = self.register_scalar_dom(sd);
                            let slot = self.alloc_slot()?;
                            let inner = BScope::push(sc, nm, ScopeBind::EnumSlot { slot, dom_id });
                            let b = self.compile_action(body, &inner)?;
                            return Some(BAction::ExistsIdx { count, slot, body: Box::new(b) });
                        }
                        // Unroll small general constant sets into BAction::Or
                        if cheap_enum_cost(&sv).is_none_or(|c| c > 16) {
                            return None;
                        }
                        let elems = sv.elems().ok()?.to_vec();
                        if elems.len() <= 16 {
                            let mut branches = Vec::with_capacity(elems.len());
                            for elem in elems {
                                let inner = BScope::push(sc, nm, ScopeBind::Const(elem));
                                branches.push(self.compile_action(body, &inner)?);
                            }
                            return Some(BAction::Or(branches));
                        }
                        None
                    }
                    TypedExpr::Subset { sub_id, expr } => {
                        let sub = self.layout.subset_doms[sub_id].clone();
                        let slot = self.alloc_slot()?;
                        let (elem_vals, inner) = if sub.elem_kind == ValKind::Int {
                            let ivs: Vec<i64> = sub.elems.iter().map(|v| match v { Value::Int(x) => *x, _ => unreachable!() }).collect();
                            (Some(ivs), BScope::push(sc, nm, ScopeBind::IntSlot(slot)))
                        } else {
                            let sd = ScalarDom::Enum { vals: sub.elems, kind: sub.elem_kind, bits: bits_for(sub.bits as u64) };
                            let dom_id = self.register_scalar_dom(sd);
                            (None, BScope::push(sc, nm, ScopeBind::EnumSlot { slot, dom_id }))
                        };
                        let b = self.compile_action(body, &inner)?;
                        Some(BAction::ExistsSet { set: expr, elem_vals, slot, body: Box::new(b) })
                    }
                    _ => None,
                }
            }
            E::Quant { forall: true, .. } => {
                if level_of(n) >= 2 {
                    return None;
                }
                Some(BAction::Guard(self.compile_bool(n, sc)?))
            }
            E::Let { defs, body, .. } => {
                let mut inner = sc.clone();
                for ld in defs.iter() {
                    match ld {
                        LetDef::Inst(_) => return None,
                        LetDef::Def(d) => {
                            if d.params.is_empty() {
                                let snap = inner.clone();
                                if let Some(Ok(v)) = self.try_eval_const_in_scope(&d.body, &snap) {
                                    inner = BScope::push(&inner, d.name, ScopeBind::Const(v));
                                } else {
                                    inner = BScope::push(&inner, d.name, ScopeBind::Thk { node: &d.body, scope: snap });
                                }
                            } else {
                                let snap = inner.clone();
                                inner = BScope::push(&inner, d.name, ScopeBind::LetOp { def: d, head: snap });
                            }
                        }
                    }
                }
                self.compile_action(body, &inner)
            }
            E::App { args, sel, r, .. } => {
                if sel.is_some() {
                    return None;
                }
                match r.get() {
                    Res::Def(d) => {
                        let d = d.resolved();
                        if d.builtin.get().is_some() {
                            if level_of(n) >= 2 {
                                return None;
                            }
                            return Some(BAction::Guard(self.compile_bool(n, sc)?));
                        }
                        if d.inst.is_some() || d.params.len() != args.len() || d.params.iter().any(|p| p.arity != 0) {
                            return None;
                        }
                        let body = d.body.get()?;
                        let id = d as *const Def as usize;
                        if self.stack.contains(&id) || self.stack.len() > 32 {
                            return None;
                        }
                        let mut inner = Rc::new(BScope::Empty);
                        for (p, a) in d.params.iter().zip(args.iter()) {
                            if let Some(Ok(v)) = self.try_eval_const_in_scope(a, sc) {
                                inner = BScope::push(&inner, p.name, ScopeBind::Const(v));
                            } else {
                                inner = BScope::push(&inner, p.name, ScopeBind::Thk { node: a, scope: sc.clone() });
                            }
                        }
                        self.stack.push(id);
                        let res = self.compile_action(body, &inner);
                        self.stack.pop();
                        res
                    }
                    Res::Decl(d) if d.subst.get().is_none() => {
                        Some(BAction::Guard(self.compile_bool(n, sc)?))
                    }
                    Res::Local if args.is_empty() && level_of(n) < 2 => {
                        Some(BAction::Guard(self.compile_bool(n, sc)?))
                    }
                    _ => None,
                }
            }
            _ => {
                if level_of(n) >= 2 {
                    return None;
                }
                Some(BAction::Guard(self.compile_bool(n, sc)?))
            }
        }
    }

    /// Fuses a flat deterministic conjunction into `BAction::BitRule` (pure 4-instruction constant
    /// bitmask rule) or `BAction::Det` (with absorbed leading pure bit-guard fast-reject prefix),
    /// iff every variable `0..nvars` is assigned or marked `UNCHANGED` **EXACTLY ONCE**, preserving
    /// exact left-to-right order of guards and writes so evaluation/error order matches TLC identically.
    fn try_fuse_det(&self, items: Vec<BAction<W>>) -> BAction<W> {
        let nv = self.layout.vars.len();
        let all_mask = if nv == 128 { u128::MAX } else { (1u128 << nv) - 1 };
        let mut seen_vars = 0u128;
        let mut writes_mask = 0u128;
        let mut can_fuse = true;
        for it in &items {
            match it {
                BAction::Guard(_) => {}
                BAction::Assign { var_idx, .. } => {
                    let b = 1u128 << *var_idx;
                    if (seen_vars & b) != 0 {
                        can_fuse = false;
                        break;
                    }
                    seen_vars |= b;
                    writes_mask |= b;
                }
                BAction::Unchanged { vars, .. } => {
                    for &(vi, _, _) in vars {
                        let b = 1u128 << vi;
                        if (seen_vars & b) != 0 {
                            can_fuse = false;
                            break;
                        }
                        seen_vars |= b;
                    }
                }
                _ => {
                    can_fuse = false;
                    break;
                }
            }
        }
        if !can_fuse || seen_vars != all_mask {
            return BAction::And(items);
        }
        let mut steps = Vec::with_capacity(items.len());
        for it in items {
            match it {
                BAction::Guard(BoolExpr::And(gs)) => {
                    for g in gs {
                        steps.push(DetStep::Guard(g));
                    }
                }
                BAction::Guard(g) => steps.push(DetStep::Guard(g)),
                BAction::Assign { shift, mask, expr, .. } => {
                    // Specialize in-place single-entry patch and single-bit set/clear on `v` itself!
                    match expr {
                        VarExpr::FcnPatchConst { src_var_shift, entry_shift, entry_bits, at_slot, at_int_lo, val, .. }
                            if src_var_shift == shift =>
                        {
                            steps.push(DetStep::PatchEntry {
                                shift: shift + entry_shift,
                                entry_bits,
                                at_slot,
                                at_int_lo,
                                val,
                            });
                        }
                        VarExpr::Subset(SetExpr::OrBit(ref base, bit))
                            if matches!(base.as_ref(), SetExpr::Field { shift: s2, .. } if *s2 == shift) && bit.count_ones() == 1 =>
                        {
                            steps.push(DetStep::OrBit { bit_pos: shift + bit.trailing_zeros() });
                        }
                        VarExpr::Subset(SetExpr::ClearBit(ref base, bit))
                            if matches!(base.as_ref(), SetExpr::Field { shift: s2, .. } if *s2 == shift) && bit.count_ones() == 1 =>
                        {
                            steps.push(DetStep::ClearBit { bit_pos: shift + bit.trailing_zeros() });
                        }
                        expr => steps.push(DetStep::Write { shift, mask, expr }),
                    }
                }
                BAction::Unchanged { .. } => {} // free! nxt starts as cur!
                _ => unreachable!(),
            }
        }
        // Absorb contiguous leading prefix of pure infallible bitmask guards into `(fast_mask, fast_val)`
        let mut fast_mask = W::ZERO;
        let mut fast_val = W::ZERO;
        let mut absorbed = 0usize;
        for step in &steps {
            match step {
                DetStep::Guard(g) => match try_bit_guard(g) {
                    BitGuard::AlwaysTrue => {
                        absorbed += 1;
                    }
                    BitGuard::AlwaysFalse => {
                        return BAction::Guard(BoolExpr::Const(false));
                    }
                    BitGuard::Mask(m, v) => {
                        let overlap = fast_mask.bitand(m);
                        if overlap.bitand(fast_val.bitxor(v)) != W::ZERO {
                            // Contradictory pure leading guards => action can never fire and never error!
                            return BAction::Guard(BoolExpr::Const(false));
                        }
                        fast_mask = fast_mask.bitor(m);
                        fast_val = fast_val.bitor(v);
                        absorbed += 1;
                    }
                    BitGuard::Dynamic => break,
                },
                _ => break,
            }
        }
        let rem_steps = if absorbed > 0 { steps.split_off(absorbed) } else { steps };

        // If ALL remaining steps are pure constant writes (no remaining guards or dynamic expressions),
        // collapse the entire action into a single 4-instruction `BAction::BitRule`!
        let mut all_const_writes = true;
        let mut clear_mask = W::ZERO;
        let mut set_mask = W::ZERO;
        for step in &rem_steps {
            if let Some((cm, sm)) = try_const_write(step) {
                clear_mask = clear_mask.bitor(cm);
                set_mask = set_mask.bitand(cm.bitnot()).bitor(sm);
            } else {
                all_const_writes = false;
                break;
            }
        }
        if all_const_writes {
            return BAction::BitRule {
                guard_mask: fast_mask,
                guard_val: fast_val,
                write_keep: clear_mask.bitnot(),
                write_set: set_mask,
                writes_mask,
                all_vars_mask: all_mask,
            };
        }

        BAction::Det { fast_mask, fast_val, steps: rem_steps, writes_mask, all_vars_mask: all_mask }
    }

    fn finalize_action(&self, act: BAction<W>) -> BAction<W> {
        match act {
            a @ BAction::Assign { .. } if self.layout.vars.len() == 1 => self.try_fuse_det(vec![a]),
            BAction::Or(xs) => BAction::Or(xs.into_iter().map(|x| self.finalize_action(x)).collect()),
            other => other,
        }
    }

    fn action_write_mask(act: &BAction<W>) -> u128 {
        match act {
            BAction::BitRule { writes_mask, .. } | BAction::Det { writes_mask, .. } => *writes_mask,
            BAction::And(xs) | BAction::Or(xs) => xs.iter().fold(0, |a, x| a | Self::action_write_mask(x)),
            BAction::Guard(_) | BAction::Unchanged { .. } => 0,
            BAction::If(_, t, e) => Self::action_write_mask(t) | Self::action_write_mask(e),
            BAction::ExistsInt { body, .. } | BAction::ExistsIdx { body, .. } | BAction::ExistsSet { body, .. } => {
                Self::action_write_mask(body)
            }
            BAction::Assign { var_idx, .. } | BAction::AssignInRange { var_idx, .. } | BAction::AssignInVals { var_idx, .. } => {
                1u128 << *var_idx
            }
        }
    }

    // ---- Init Compiler (fast path for large Init like GameOfLife `[Pos -> BOOLEAN]`) ----

    /// Compiles an `Init` predicate while tracking `assigned`: the bitmask of state variables
    /// statically guaranteed to have been assigned on every path reaching the current node.
    /// Any guard (`BInit::Guard`) referencing a variable not yet in `assigned` (including 0-bit
    /// singleton variables) declines compilation so `checker.enumerate_init()` runs with exact
    /// TLC undefined-variable / ordering semantics.
    fn compile_init_pred(&mut self, n: N, sc: &Rc<BScope>, assigned: &mut u128) -> Option<BInit<W>> {
        match &n.e {
            E::Op(K::And, xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(self.compile_init_pred(x, sc, assigned)?);
                }
                Some(BInit::And(out))
            }
            E::Op(K::Or, xs) => {
                if xs.is_empty() {
                    return None;
                }
                let in_mask = *assigned;
                let mut out_mask = u128::MAX;
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    let mut br = in_mask;
                    out.push(self.compile_init_pred(x, sc, &mut br)?);
                    out_mask &= br;
                }
                *assigned = out_mask;
                Some(BInit::Or(out))
            }
            E::Op(K::Eq, a) => {
                if let Some(vi) = plain_var_idx(&a[0]) {
                    let val = self.try_eval_const_in_scope(&a[1], sc)?.ok()?;
                    let info = &self.layout.vars[vi];
                    let encoded = self.encode_single_var(info, &val)?;
                    *assigned |= 1u128 << vi;
                    return Some(BInit::AssignConst {
                        var_idx: vi,
                        shift: info.shift,
                        mask: word_mask::<W>(info.bits),
                        val: encoded,
                    });
                }
                self.compile_init_guard(n, sc, *assigned)
            }
            E::Op(K::In, a) => {
                if let Some(vi) = plain_var_idx(&a[0]) {
                    let sv = match self.try_eval_const_in_scope(&a[1], sc)?.ok()? {
                        Value::Set(sv) if !has_filter_set(&sv) && sv.enumerable() => sv,
                        _ => return None,
                    };
                    let info = self.layout.vars[vi].clone();
                    let mask = word_mask::<W>(info.bits);
                    let res = match &info.dom {
                        VarDom::Fcn(fd) => {
                            if let SetK::FcnSet(d, r) = &sv.k {
                                if cheap_enum_cost(d).is_none_or(|c| c > 256) || cheap_enum_cost(r).is_none_or(|c| c > 1024) {
                                    return None;
                                }
                                let de = d.elems().ok()?;
                                if de.len() != fd.dom.len() || !de.iter().zip(fd.dom.iter()).all(|(a, b)| matches!(val_eq(a, b), Ok(true))) {
                                    return None;
                                }
                                let re = r.elems().ok()?;
                                let mut codes = Vec::with_capacity(re.len());
                                for rv in re {
                                    codes.push(fd.val_dom.encode(rv)?);
                                }
                                Some(BInit::AssignFcnSet {
                                    var_idx: vi,
                                    shift: info.shift,
                                    dom_len: fd.dom.len(),
                                    entry_bits: fd.entry_bits,
                                    codes,
                                })
                            } else {
                                None
                            }
                        }
                        VarDom::Scalar(ScalarDom::Bool) => {
                            if cheap_enum_cost(&sv).is_none_or(|c| c > 64) {
                                return None;
                            }
                            let mut vals = Vec::new();
                            for e in sv.elems().ok()? {
                                vals.push(self.encode_single_var(&info, e)?);
                            }
                            Some(BInit::AssignVals { var_idx: vi, shift: info.shift, mask, vals })
                        }
                        VarDom::Scalar(ScalarDom::IntRange { lo, hi, .. }) => {
                            if let SetK::Interval(slo, shi) = &sv.k {
                                if *slo > *shi {
                                    Some(BInit::AssignVals { var_idx: vi, shift: info.shift, mask, vals: Vec::new() })
                                } else if *slo >= *lo && *shi <= *hi {
                                    Some(BInit::AssignRange {
                                        var_idx: vi,
                                        shift: info.shift,
                                        mask,
                                        lo: (*slo - *lo) as u64,
                                        hi: (*shi - *lo) as u64,
                                    })
                                } else {
                                    None
                                }
                            } else {
                                if cheap_enum_cost(&sv).is_none_or(|c| c > 1024) {
                                    return None;
                                }
                                let mut vals = Vec::new();
                                for e in sv.elems().ok()? {
                                    vals.push(self.encode_single_var(&info, e)?);
                                }
                                Some(BInit::AssignVals { var_idx: vi, shift: info.shift, mask, vals })
                            }
                        }
                        VarDom::Scalar(ScalarDom::Enum { .. }) => {
                            if cheap_enum_cost(&sv).is_none_or(|c| c > 1024) {
                                return None;
                            }
                            let mut vals = Vec::new();
                            for e in sv.elems().ok()? {
                                vals.push(self.encode_single_var(&info, e)?);
                            }
                            Some(BInit::AssignVals { var_idx: vi, shift: info.shift, mask, vals })
                        }
                        _ => None,
                    }?;
                    *assigned |= 1u128 << vi;
                    return Some(res);
                }
                self.compile_init_guard(n, sc, *assigned)
            }
            E::App { args, sel: None, r, .. } if args.is_empty() => {
                if let Res::Def(d) = r.get() {
                    let d = d.resolved();
                    if d.builtin.get().is_none() && d.inst.is_none() && d.params.is_empty() {
                        if let Some(b) = d.body.get() {
                            let id = d as *const Def as usize;
                            if !self.stack.contains(&id) && self.stack.len() <= 20 {
                                self.stack.push(id);
                                let res = self.compile_init_pred(b, &Rc::new(BScope::Empty), assigned);
                                self.stack.pop();
                                return res;
                            }
                        }
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn compile_init_guard(&mut self, n: N, sc: &Rc<BScope>, assigned: u128) -> Option<BInit<W>> {
        let prev_reads = self.read_vars;
        self.read_vars = 0;
        let g = self.compile_bool(n, sc);
        let guard_reads = self.read_vars;
        self.read_vars |= prev_reads;
        let g = g?;
        // Decline if any variable referenced in the guard (including 0-bit singleton vars) is
        // not statically guaranteed assigned along every preceding Init path.
        if (guard_reads & !assigned) != 0 {
            return None;
        }
        Some(BInit::Guard(g))
    }

    fn encode_single_var(&self, info: &VarInfo, v: &Value) -> Option<W> {
        match &info.dom {
            VarDom::Scalar(sd) => Some(W::from_u64(sd.encode(v)?)),
            VarDom::Subset(sub) => {
                let sv = match v {
                    Value::Set(s) if !has_filter_set(s) && s.enumerable() => s,
                    _ => return None,
                };
                if cheap_enum_cost(sv).is_none_or(|c| c > 256) {
                    return None;
                }
                let mut m = 0u64;
                for elem in sv.elems().ok()? {
                    let idx = sub.index_of(elem).ok()??;
                    m |= 1u64 << idx;
                }
                Some(W::from_u64(m))
            }
            VarDom::Fcn(fd) => {
                let dom_e = domain_elems(v).ok()?;
                if dom_e.len() != fd.dom.len() || !dom_e.iter().zip(fd.dom.iter()).all(|(a, b)| matches!(val_eq(a, b), Ok(true))) {
                    return None;
                }
                let fvals = fcn_values(v).ok()?;
                let mut out = W::ZERO;
                let emask = mask64(fd.entry_bits);
                for (idx, fv) in fvals.iter().enumerate() {
                    let code = fd.val_dom.encode(fv)?;
                    out = out.set_u64(fd.entry_shift(idx), emask, code);
                }
                Some(out)
            }
            VarDom::Seq(sd) => {
                let t = match v {
                    Value::Tuple(t) => t,
                    _ => return None,
                };
                if t.len() > sd.max_len {
                    return None;
                }
                let mut raw = t.len() as u64;
                for (idx, elem) in t.iter().enumerate() {
                    let code = sd.elem_dom.encode(elem)?;
                    raw |= code << (sd.len_bits + (idx as u32) * sd.elem_bits);
                }
                Some(W::from_u64(raw))
            }
        }
    }
}

fn is_plain_const(v: &Value) -> bool {
    match v {
        Value::Int(_) | Value::Bool(_) | Value::Str(_) | Value::Model(_) | Value::Tuple(_) | Value::Record(_) | Value::Fcn(_) => true,
        Value::Set(s) => !has_filter_set(s) && s.reducible(),
        _ => false,
    }
}

fn node_uses_at(n: N) -> bool {
    if matches!(n.e, E::At) {
        return true;
    }
    let mut r = false;
    for_children(n, &mut |c| {
        if !r && node_uses_at(c) {
            r = true;
        }
    });
    r
}

// ============================================================================
// 6. Action & Init Execution
// ============================================================================

impl<W: PackedWord> BAction<W> {
    #[inline]
    fn exec_root(&self, cur: W, all_vars_mask: u128, locals: &mut [u64; 16], emit: &mut impl FnMut(W) -> BR<()>) -> BR<()> {
        match self {
            BAction::BitRule { guard_mask, guard_val, write_keep, write_set, .. } => {
                if cur.bitand(*guard_mask) == *guard_val {
                    return emit(cur.bitand(*write_keep).bitor(*write_set));
                }
                return Ok(());
            }
            BAction::Det { fast_mask, fast_val, steps, .. } => {
                if cur.bitand(*fast_mask) != *fast_val {
                    return Ok(());
                }
                let mut nxt = cur;
                for step in steps {
                    match step {
                        DetStep::Guard(g) => {
                            if !g.eval(cur, locals)? {
                                return Ok(());
                            }
                        }
                        DetStep::Write { shift, mask, expr } => {
                            let val = expr.eval(cur, locals)?;
                            let cleared = nxt.bitand(mask.shl(*shift).bitnot());
                            nxt = cleared.bitor(val.bitand(*mask).shl(*shift));
                        }
                        DetStep::PatchEntry { shift, entry_bits, at_slot, at_int_lo, val } => {
                            let emask = mask64(*entry_bits);
                            let saved = if let Some(slot) = *at_slot {
                                let prev = locals[slot];
                                let old_raw = cur.get_u64(*shift, emask);
                                locals[slot] = match *at_int_lo {
                                    Some(lo) => (lo + old_raw as i64) as u64,
                                    None => old_raw,
                                };
                                Some((slot, prev))
                            } else {
                                None
                            };
                            let nv = val.eval(cur, locals);
                            if let Some((slot, prev)) = saved {
                                locals[slot] = prev;
                            }
                            nxt = nxt.set_u64(*shift, emask, nv?);
                        }
                        DetStep::OrBit { bit_pos } => {
                            nxt = nxt.set_bit(*bit_pos);
                        }
                        DetStep::ClearBit { bit_pos } => {
                            nxt = nxt.clear_bit(*bit_pos);
                        }
                    }
                }
                return emit(nxt);
            }
            _ => {}
        }
        let mut nxt = W::ZERO;
        let mut assigned = 0u128;
        self.exec(cur, &mut nxt, &mut assigned, locals, &mut |final_nxt, final_assigned, _locals| {
            if final_assigned != all_vars_mask {
                return Err(Bail);
            }
            emit(final_nxt)
        })
    }

    fn exec(&self, cur: W, nxt: &mut W, assigned: &mut u128, locals: &mut [u64; 16], k: &mut dyn FnMut(W, u128, &mut [u64; 16]) -> BR<()>) -> BR<()> {
        match self {
            BAction::BitRule { guard_mask, guard_val, write_keep, write_set, all_vars_mask, .. } => {
                if *assigned == 0 {
                    if cur.bitand(*guard_mask) == *guard_val {
                        let out = cur.bitand(*write_keep).bitor(*write_set);
                        return k(out, *all_vars_mask, locals);
                    }
                    return Ok(());
                }
                Err(Bail)
            }
            BAction::Det { fast_mask, fast_val, steps, all_vars_mask, .. } => {
                // Nested Det inside Or / Exists / If
                let saved_nxt = *nxt;
                let saved_asgn = *assigned;
                if *assigned == 0 {
                    if cur.bitand(*fast_mask) != *fast_val {
                        return Ok(());
                    }
                    let mut out = cur;
                    for step in steps {
                        match step {
                            DetStep::Guard(g) => {
                                if !g.eval(cur, locals)? {
                                    return Ok(());
                                }
                            }
                            DetStep::Write { shift, mask, expr } => {
                                let val = expr.eval(cur, locals)?;
                                out = out.bitand(mask.shl(*shift).bitnot()).bitor(val.bitand(*mask).shl(*shift));
                            }
                            DetStep::PatchEntry { shift, entry_bits, at_slot, at_int_lo, val } => {
                                let emask = mask64(*entry_bits);
                                let saved = if let Some(slot) = *at_slot {
                                    let prev = locals[slot];
                                    let old_raw = cur.get_u64(*shift, emask);
                                    locals[slot] = match *at_int_lo {
                                        Some(lo) => (lo + old_raw as i64) as u64,
                                        None => old_raw,
                                    };
                                    Some((slot, prev))
                                } else {
                                    None
                                };
                                let nv = val.eval(cur, locals);
                                if let Some((slot, prev)) = saved {
                                    locals[slot] = prev;
                                }
                                out = out.set_u64(*shift, emask, nv?);
                            }
                            DetStep::OrBit { bit_pos } => out = out.set_bit(*bit_pos),
                            DetStep::ClearBit { bit_pos } => out = out.clear_bit(*bit_pos),
                        }
                    }
                    // All variables assigned!
                    let r = k(out, *all_vars_mask, locals);
                    *nxt = saved_nxt;
                    *assigned = saved_asgn;
                    return r;
                }
                Err(Bail)
            }
            BAction::Guard(g) => {
                if g.eval(cur, locals)? {
                    k(*nxt, *assigned, locals)
                } else {
                    Ok(())
                }
            }
            BAction::And(items) => {
                fn conj<W: PackedWord>(
                    items: &[BAction<W>],
                    i: usize,
                    cur: W,
                    nxt: &mut W,
                    assigned: &mut u128,
                    locals: &mut [u64; 16],
                    k: &mut dyn FnMut(W, u128, &mut [u64; 16]) -> BR<()>,
                ) -> BR<()> {
                    if i == items.len() {
                        return k(*nxt, *assigned, locals);
                    }
                    if i + 1 == items.len() {
                        return items[i].exec(cur, nxt, assigned, locals, k);
                    }
                    let mut res = Ok(());
                    let r = items[i].exec(cur, nxt, assigned, locals, &mut |n2, a2, locals2| {
                        let mut n3 = n2;
                        let mut a3 = a2;
                        res = conj(items, i + 1, cur, &mut n3, &mut a3, locals2, &mut *k);
                        res
                    });
                    r?;
                    res
                }
                conj(items, 0, cur, nxt, assigned, locals, k)
            }
            BAction::Or(items) => {
                for it in items {
                    it.exec(cur, nxt, assigned, locals, k)?;
                }
                Ok(())
            }
            BAction::If(c, t, e) => {
                if c.eval(cur, locals)? {
                    t.exec(cur, nxt, assigned, locals, k)
                } else {
                    e.exec(cur, nxt, assigned, locals, k)
                }
            }
            BAction::ExistsInt { lo, hi, slot, body } => {
                let prev = locals[*slot];
                for x in *lo..=*hi {
                    locals[*slot] = x as u64;
                    let r = body.exec(cur, nxt, assigned, locals, k);
                    if r.is_err() {
                        locals[*slot] = prev;
                        return r;
                    }
                }
                locals[*slot] = prev;
                Ok(())
            }
            BAction::ExistsIdx { count, slot, body } => {
                let prev = locals[*slot];
                for i in 0..*count {
                    locals[*slot] = i as u64;
                    let r = body.exec(cur, nxt, assigned, locals, k);
                    if r.is_err() {
                        locals[*slot] = prev;
                        return r;
                    }
                }
                locals[*slot] = prev;
                Ok(())
            }
            BAction::ExistsSet { set, elem_vals, slot, body } => {
                let mut m = set.eval(cur, locals)?;
                let prev = locals[*slot];
                while m != 0 {
                    let idx = m.trailing_zeros() as usize;
                    m &= m - 1;
                    locals[*slot] = match elem_vals {
                        Some(vs) => vs[idx] as u64,
                        None => idx as u64,
                    };
                    let r = body.exec(cur, nxt, assigned, locals, k);
                    if r.is_err() {
                        locals[*slot] = prev;
                        return r;
                    }
                }
                locals[*slot] = prev;
                Ok(())
            }
            BAction::Assign { var_idx, shift, mask, expr } => {
                let val = expr.eval(cur, locals)?;
                let bit = 1u128 << *var_idx;
                if (*assigned & bit) != 0 {
                    let existing = nxt.shr(*shift).bitand(*mask);
                    return if existing == val.bitand(*mask) { k(*nxt, *assigned, locals) } else { Ok(()) };
                }
                let old_nxt = *nxt;
                *nxt = nxt.bitand(mask.shl(*shift).bitnot()).bitor(val.bitand(*mask).shl(*shift));
                *assigned |= bit;
                let r = k(*nxt, *assigned, locals);
                *nxt = old_nxt;
                *assigned &= !bit;
                r
            }
            BAction::AssignInRange { var_idx, shift, mask, lo, hi } => {
                let bit = 1u128 << *var_idx;
                if (*assigned & bit) != 0 {
                    let existing = nxt.shr(*shift).bitand(*mask).to_u64();
                    return if existing >= *lo && existing <= *hi { k(*nxt, *assigned, locals) } else { Ok(()) };
                }
                let old_nxt = *nxt;
                let base = nxt.bitand(mask.shl(*shift).bitnot());
                *assigned |= bit;
                for v in *lo..=*hi {
                    *nxt = base.bitor(W::from_u64(v).bitand(*mask).shl(*shift));
                    if let Err(e) = k(*nxt, *assigned, locals) {
                        *nxt = old_nxt;
                        *assigned &= !bit;
                        return Err(e);
                    }
                }
                *nxt = old_nxt;
                *assigned &= !bit;
                Ok(())
            }
            BAction::AssignInVals { var_idx, shift, mask, vals } => {
                let bit = 1u128 << *var_idx;
                if (*assigned & bit) != 0 {
                    let existing = nxt.shr(*shift).bitand(*mask).to_u64();
                    return if vals.contains(&existing) { k(*nxt, *assigned, locals) } else { Ok(()) };
                }
                let old_nxt = *nxt;
                let base = nxt.bitand(mask.shl(*shift).bitnot());
                *assigned |= bit;
                for &v in vals {
                    *nxt = base.bitor(W::from_u64(v).bitand(*mask).shl(*shift));
                    if let Err(e) = k(*nxt, *assigned, locals) {
                        *nxt = old_nxt;
                        *assigned &= !bit;
                        return Err(e);
                    }
                }
                *nxt = old_nxt;
                *assigned &= !bit;
                Ok(())
            }
            BAction::Unchanged { var_mask, bit_mask, vars } => {
                if (*assigned & *var_mask) == 0 {
                    let old_nxt = *nxt;
                    *nxt = nxt.copy_masked(cur, *bit_mask);
                    *assigned |= *var_mask;
                    let r = k(*nxt, *assigned, locals);
                    *nxt = old_nxt;
                    *assigned &= !*var_mask;
                    return r;
                }
                // Slow path: overlapping already-assigned variables (e.g. AdvUnchanged36)
                let old_nxt = *nxt;
                let mut newly = 0u128;
                let mut ok = true;
                for &(vi, shift, vm) in vars {
                    let b = 1u128 << vi;
                    let cv = cur.shr(shift).bitand(vm);
                    if (*assigned & b) != 0 {
                        if nxt.shr(shift).bitand(vm) != cv {
                            ok = false;
                            break;
                        }
                    } else {
                        *nxt = nxt.bitand(vm.shl(shift).bitnot()).bitor(cv.shl(shift));
                        *assigned |= b;
                        newly |= b;
                    }
                }
                let r = if ok { k(*nxt, *assigned, locals) } else { Ok(()) };
                *nxt = old_nxt;
                *assigned &= !newly;
                r
            }
        }
    }
}

impl<W: PackedWord> BInit<W> {
    fn exec(&self, state: &mut W, assigned: &mut u128, locals: &mut [u64; 16], k: &mut dyn FnMut(W, u128, &mut [u64; 16]) -> BR<()>) -> BR<()> {
        match self {
            BInit::Guard(g) => {
                if g.eval(*state, locals)? {
                    k(*state, *assigned, locals)
                } else {
                    Ok(())
                }
            }
            BInit::And(items) => {
                fn conj<W: PackedWord>(
                    items: &[BInit<W>],
                    i: usize,
                    state: &mut W,
                    assigned: &mut u128,
                    locals: &mut [u64; 16],
                    k: &mut dyn FnMut(W, u128, &mut [u64; 16]) -> BR<()>,
                ) -> BR<()> {
                    if i == items.len() {
                        return k(*state, *assigned, locals);
                    }
                    if i + 1 == items.len() {
                        return items[i].exec(state, assigned, locals, k);
                    }
                    let mut res = Ok(());
                    let r = items[i].exec(state, assigned, locals, &mut |s2, a2, locals2| {
                        let mut s3 = s2;
                        let mut a3 = a2;
                        res = conj(items, i + 1, &mut s3, &mut a3, locals2, &mut *k);
                        res
                    });
                    r?;
                    res
                }
                conj(items, 0, state, assigned, locals, k)
            }
            BInit::Or(items) => {
                for it in items {
                    it.exec(state, assigned, locals, k)?;
                }
                Ok(())
            }
            BInit::AssignConst { var_idx, shift, mask, val } => {
                let bit = 1u128 << *var_idx;
                if (*assigned & bit) != 0 {
                    return if state.shr(*shift).bitand(*mask) == val.bitand(*mask) { k(*state, *assigned, locals) } else { Ok(()) };
                }
                let old = *state;
                *state = state.bitand(mask.shl(*shift).bitnot()).bitor(val.bitand(*mask).shl(*shift));
                *assigned |= bit;
                let r = k(*state, *assigned, locals);
                *state = old;
                *assigned &= !bit;
                r
            }
            BInit::AssignRange { var_idx, shift, mask, lo, hi } => {
                let bit = 1u128 << *var_idx;
                if (*assigned & bit) != 0 {
                    let ex = state.shr(*shift).bitand(*mask).to_u64();
                    return if ex >= *lo && ex <= *hi { k(*state, *assigned, locals) } else { Ok(()) };
                }
                let old = *state;
                let base = state.bitand(mask.shl(*shift).bitnot());
                *assigned |= bit;
                for v in *lo..=*hi {
                    *state = base.bitor(W::from_u64(v).bitand(*mask).shl(*shift));
                    if let Err(e) = k(*state, *assigned, locals) {
                        *state = old;
                        *assigned &= !bit;
                        return Err(e);
                    }
                }
                *state = old;
                *assigned &= !bit;
                Ok(())
            }
            BInit::AssignVals { var_idx, shift, mask, vals } => {
                let bit = 1u128 << *var_idx;
                if (*assigned & bit) != 0 {
                    let ex = state.shr(*shift).bitand(*mask);
                    return if vals.contains(&ex) { k(*state, *assigned, locals) } else { Ok(()) };
                }
                let old = *state;
                let base = state.bitand(mask.shl(*shift).bitnot());
                *assigned |= bit;
                for &v in vals {
                    *state = base.bitor(v.bitand(*mask).shl(*shift));
                    if let Err(e) = k(*state, *assigned, locals) {
                        *state = old;
                        *assigned &= !bit;
                        return Err(e);
                    }
                }
                *state = old;
                *assigned &= !bit;
                Ok(())
            }
            BInit::AssignFcnSet { var_idx, shift, dom_len, entry_bits, codes } => {
                let bit = 1u128 << *var_idx;
                if (*assigned & bit) != 0 {
                    return Err(Bail);
                }
                if codes.is_empty() {
                    return Ok(());
                }
                let total_bits = (*dom_len as u32) * *entry_bits;
                let old = *state;
                let fmask = word_mask::<W>(total_bits);
                let base = state.bitand(fmask.shl(*shift).bitnot());
                *assigned |= bit;
                // Fast path: full contiguous power-of-2 range (e.g. `[Pos -> BOOLEAN]`)
                // Because entry 0 is at the MSB, counting 0..(1<<total_bits) IS exact TLC odometer order!
                let is_full_pow2 = *entry_bits > 0
                    && codes.len() == (1usize << *entry_bits)
                    && codes.iter().enumerate().all(|(i, &c)| c == i as u64)
                    && total_bits <= 30;
                if is_full_pow2 {
                    let total = 1u64 << total_bits;
                    for raw in 0..total {
                        *state = base.bitor(W::from_u64(raw).shl(*shift));
                        if let Err(e) = k(*state, *assigned, locals) {
                            *state = old;
                            *assigned &= !bit;
                            return Err(e);
                        }
                    }
                } else {
                    let mut idx = vec![0usize; *dom_len];
                    let emask = mask64(*entry_bits);
                    loop {
                        let mut fw = W::ZERO;
                        for (di, &ci) in idx.iter().enumerate() {
                            let eshift = ((*dom_len - 1 - di) as u32) * *entry_bits;
                            fw = fw.set_u64(eshift, emask, codes[ci]);
                        }
                        *state = base.bitor(fw.shl(*shift));
                        if let Err(e) = k(*state, *assigned, locals) {
                            *state = old;
                            *assigned &= !bit;
                            return Err(e);
                        }
                        let mut pos = *dom_len as isize - 1;
                        while pos >= 0 {
                            idx[pos as usize] += 1;
                            if idx[pos as usize] == codes.len() {
                                idx[pos as usize] = 0;
                                pos -= 1;
                            } else {
                                break;
                            }
                        }
                        if pos < 0 {
                            break;
                        }
                    }
                }
                *state = old;
                *assigned &= !bit;
                Ok(())
            }
        }
    }
}

// ============================================================================
// 7. Sequential & Parallel Level-Synchronous BFS Engine
// ============================================================================

impl<W: PackedWord> CompiledModel<W> {
    #[inline(always)]
    fn check_constraints(&self, s: W, locals: &mut [u64; 16]) -> BR<bool> {
        for c in &self.constraints {
            if !c.eval(s, locals)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    #[inline(always)]
    fn check_all_invs(&self, s: W, locals: &mut [u64; 16]) -> BR<bool> {
        for inv in &self.invariants {
            if !inv.expr.eval(s, locals)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    #[inline(always)]
    fn check_action_invs(&self, ai: usize, s: W, locals: &mut [u64; 16]) -> BR<bool> {
        for &ii in &self.action_invs[ai] {
            if !self.invariants[ii].expr.eval(s, locals)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    #[inline(always)]
    fn check_implied_inits(&self, s: W, locals: &mut [u64; 16]) -> BR<bool> {
        for p in &self.implied_inits {
            if !p.eval(s, locals)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

struct BfsOutcome<W: PackedWord> {
    generated: u64,
    distinct: u64,
    depth: u32,
    init_generated: u64,
    init_distinct: u64,
    outdeg: Vec<u64>,
    // Only populated when record_graph == true
    all_states: Vec<W>,
    inits: Vec<u32>,
    parent: Vec<u32>,
    level: Vec<u32>,
    act: Vec<i32>,
    succ: Vec<Vec<u32>>,
    succ_act: Vec<Vec<u32>>,
}

/// Persistent thread pool for zero-serialization parallel level-synchronous BFS on `W`.
#[cfg(not(target_arch = "wasm32"))]
struct ParPool<W: PackedWord> {
    workers: usize,
    shared: Arc<ParShared<W>>,
    start_bar: Arc<Barrier>,
    end_bar: Arc<Barrier>,
    handles: Vec<std::thread::JoinHandle<()>>,
}

#[cfg(not(target_arch = "wasm32"))]
struct WorkerChunk<W: PackedWord> {
    start: usize,
    gen: u64,
    /// Per state in `[start..end]`: number of candidate entries emitted into `cands`
    counts: Vec<u32>,
    cands: Vec<W>,
}

#[cfg(not(target_arch = "wasm32"))]
struct WorkerSlot<W: PackedWord> {
    gen: u64,
    inserted: usize,
    next_frontier: Vec<W>,
    outdeg: Vec<u64>,
    overflow: Vec<(W, usize)>,
    overflow_fresh: Vec<u32>,
    chunks: Vec<WorkerChunk<W>>,
}

#[cfg(not(target_arch = "wasm32"))]
impl<W: PackedWord> Default for WorkerSlot<W> {
    fn default() -> Self {
        Self {
            gen: 0,
            inserted: 0,
            next_frontier: Vec::new(),
            outdeg: Vec::new(),
            overflow: Vec::new(),
            overflow_fresh: Vec::new(),
            chunks: Vec::new(),
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
struct ParShared<W: PackedWord> {
    model: Arc<CompiledModel<W>>,
    exit: AtomicBool,
    failed: AtomicBool,
    concurrent_seen: AtomicBool,
    next_chunk: AtomicUsize,
    chunk_size: AtomicUsize,
    /// Raw pointers to the frozen current frontier and active seen set for the active level.
    /// Safety: main thread updates them BEFORE `start_bar.wait()` and does not mutate until
    /// AFTER `end_bar.wait()`. Workers only access them between `start_bar.wait()` and `end_bar.wait()`.
    frontier_ptr: AtomicUsize,
    frontier_len: AtomicUsize,
    seen_ptr: AtomicUsize,
    slots: Vec<std::sync::Mutex<WorkerSlot<W>>>,
}

#[inline(always)]
fn bump_outdeg(outdeg: &mut Vec<u64>, d: u32) {
    let di = d as usize;
    if outdeg.len() <= di {
        outdeg.resize(di + 1, 0);
    }
    outdeg[di] += 1;
}

#[cfg(not(target_arch = "wasm32"))]
impl<W: PackedWord> ParPool<W> {
    fn new(workers: usize, model: Arc<CompiledModel<W>>) -> Self {
        let start_bar = Arc::new(Barrier::new(workers + 1));
        let end_bar = Arc::new(Barrier::new(workers + 1));
        let mut slots = Vec::with_capacity(workers);
        for _ in 0..workers {
            slots.push(std::sync::Mutex::new(WorkerSlot::default()));
        }
        let shared = Arc::new(ParShared {
            model,
            exit: AtomicBool::new(false),
            failed: AtomicBool::new(false),
            concurrent_seen: AtomicBool::new(false),
            next_chunk: AtomicUsize::new(0),
            chunk_size: AtomicUsize::new(256),
            frontier_ptr: AtomicUsize::new(0),
            frontier_len: AtomicUsize::new(0),
            seen_ptr: AtomicUsize::new(0),
            slots,
        });
        let mut handles = Vec::with_capacity(workers);
        for wid in 0..workers {
            let sh = shared.clone();
            let sb = start_bar.clone();
            let eb = end_bar.clone();
            handles.push(std::thread::spawn(move || {
                let mut local_seen: Option<PackedSet<W>> = None;
                let mut act_locals = [0u64; 16];
                let mut inv_locals = [0u64; 16];
                let mut batch: Vec<(W, u16, bool)> = Vec::with_capacity(256);
                let mut batch_ends: [usize; 16] = [0; 16];
                let mut my_next: Vec<W> = Vec::with_capacity(4096);
                let mut my_outdeg: Vec<u64> = Vec::with_capacity(64);
                let mut my_overflow: Vec<(W, usize)> = Vec::new();
                let mut my_overflow_fresh: Vec<u32> = Vec::new();
                let mut my_chunks: Vec<WorkerChunk<W>> = Vec::new();
                const PF: usize = 12;

                loop {
                    sb.wait();
                    if sh.exit.load(Ordering::Acquire) {
                        break;
                    }
                    let conc = sh.concurrent_seen.load(Ordering::Relaxed);
                    let flen = sh.frontier_len.load(Ordering::Relaxed);
                    let fptr = sh.frontier_ptr.load(Ordering::Relaxed) as *const W;
                    let sptr = sh.seen_ptr.load(Ordering::Relaxed) as *const SeenSet<W>;
                    let csz = sh.chunk_size.load(Ordering::Relaxed);
                    let frontier: &[W] = unsafe { std::slice::from_raw_parts(fptr, flen) };
                    let seen: &SeenSet<W> = unsafe { &*sptr };
                    let m = &*sh.model;
                    let n_acts = m.actions.len();
                    let check_deadlock = m.check_deadlock;
                    let has_cons = m.has_constraints;
                    let has_invs = m.has_invariants;

                    if conc {
                        my_next.clear();
                        my_outdeg.clear();
                        my_overflow.clear();
                        my_overflow_fresh.clear();
                        let mut my_gen = 0u64;
                        let mut my_inserted = 0usize;
                        let mut bad = false;

                        'chunks_c: loop {
                            if sh.failed.load(Ordering::Relaxed) {
                                break;
                            }
                            let start = sh.next_chunk.fetch_add(1, Ordering::Relaxed).saturating_mul(csz);
                            if start >= flen {
                                break;
                            }
                            let end = (start + csz).min(flen);
                            let mut pos = start;
                            while pos < end {
                                let bend = (pos + 16).min(end);
                                let bstates = bend - pos;
                                batch.clear();
                                if let Some(rules) = m.flat_rules.as_deref() {
                                    for si in 0..bstates {
                                        let cur = unsafe { *frontier.get_unchecked(pos + si) };
                                        let b0 = batch.len();
                                        for (ai, &(gm, gv, wk, ws, check_inv)) in rules.iter().enumerate() {
                                            if cur.bitand(gm) == gv {
                                                batch.push((cur.bitand(wk).bitor(ws), ai as u16, check_inv));
                                            }
                                        }
                                        let cnt = batch.len() - b0;
                                        if check_deadlock && cnt == 0 {
                                            bad = true;
                                            break 'chunks_c;
                                        }
                                        batch_ends[si] = batch.len();
                                    }
                                } else {
                                    let fg = &m.fast_guards;
                                    for si in 0..bstates {
                                        let cur = unsafe { *frontier.get_unchecked(pos + si) };
                                        let b0 = batch.len();
                                        for ai in 0..n_acts {
                                            let (gm, gv) = unsafe { *fg.get_unchecked(ai) };
                                            if cur.bitand(gm) != gv {
                                                continue;
                                            }
                                            let res = m.actions[ai].exec_root(cur, m.all_vars_mask, &mut act_locals, &mut |nxt| {
                                                batch.push((nxt, ai as u16, has_invs));
                                                Ok(())
                                            });
                                            if res.is_err() {
                                                bad = true;
                                                break 'chunks_c;
                                            }
                                        }
                                        let cnt = batch.len() - b0;
                                        if check_deadlock && cnt == 0 {
                                            bad = true;
                                            break 'chunks_c;
                                        }
                                        batch_ends[si] = batch.len();
                                    }
                                }

                                let total_b = batch.len();
                                my_gen += total_b as u64;
                                let pf_init = PF.min(total_b);
                                for k in 0..pf_init {
                                    seen.prefetch(unsafe { batch.get_unchecked(k).0 });
                                }
                                let mut bi = 0usize;
                                for si in 0..bstates {
                                    let s_end = batch_ends[si];
                                    let mut fresh = 0u32;
                                    let mut ov_slot: Option<usize> = None;
                                    while bi < s_end {
                                        if bi + PF < total_b {
                                            seen.prefetch(unsafe { batch.get_unchecked(bi + PF).0 });
                                        }
                                        let (nxt, ai, check_inv) = unsafe { *batch.get_unchecked(bi) };
                                        bi += 1;
                                        if has_cons {
                                            match m.check_constraints(nxt, &mut inv_locals) {
                                                Ok(true) => {}
                                                Ok(false) => {
                                                    if check_inv && !matches!(m.check_action_invs(ai as usize, nxt, &mut inv_locals), Ok(true)) {
                                                        bad = true;
                                                        break 'chunks_c;
                                                    }
                                                    continue;
                                                }
                                                Err(Bail) => {
                                                    bad = true;
                                                    break 'chunks_c;
                                                }
                                            }
                                        }
                                        match seen.insert_concurrent(nxt) {
                                            ConcInsert::AlreadySeen => {}
                                            ConcInsert::Inserted => {
                                                if check_inv && !matches!(m.check_action_invs(ai as usize, nxt, &mut inv_locals), Ok(true)) {
                                                    bad = true;
                                                    break 'chunks_c;
                                                }
                                                my_next.push(nxt);
                                                my_inserted += 1;
                                                fresh += 1;
                                            }
                                            ConcInsert::Full => {
                                                if check_inv && !matches!(m.check_action_invs(ai as usize, nxt, &mut inv_locals), Ok(true)) {
                                                    bad = true;
                                                    break 'chunks_c;
                                                }
                                                let idx = *ov_slot.get_or_insert_with(|| {
                                                    let idx = my_overflow_fresh.len();
                                                    my_overflow_fresh.push(0);
                                                    idx
                                                });
                                                my_overflow.push((nxt, idx));
                                            }
                                        }
                                    }
                                    if let Some(idx) = ov_slot {
                                        my_overflow_fresh[idx] = fresh;
                                    } else {
                                        bump_outdeg(&mut my_outdeg, fresh);
                                    }
                                }
                                pos = bend;
                            }
                        }

                        if bad {
                            sh.failed.store(true, Ordering::Release);
                        } else {
                            let mut slot = sh.slots[wid].lock().unwrap();
                            slot.gen = my_gen;
                            slot.inserted = my_inserted;
                            std::mem::swap(&mut slot.next_frontier, &mut my_next);
                            std::mem::swap(&mut slot.outdeg, &mut my_outdeg);
                            std::mem::swap(&mut slot.overflow, &mut my_overflow);
                            std::mem::swap(&mut slot.overflow_fresh, &mut my_overflow_fresh);
                        }
                        eb.wait();
                    } else {
                        // u128 fallback path (non-atomic SeenSet::Hash)
                        let ls = local_seen.get_or_insert_with(|| PackedSet::<W>::with_capacity(1 << 11));
                        if ls.len > 0 {
                            if ls.keys.len() > (1 << 12) && ls.len * 8 < ls.keys.len() {
                                *ls = PackedSet::<W>::with_capacity(1 << 11);
                            } else {
                                ls.keys.fill(W::EMPTY);
                                ls.len = 0;
                            }
                        }
                        my_chunks.clear();
                        loop {
                            if sh.failed.load(Ordering::Relaxed) {
                                break;
                            }
                            let start = sh.next_chunk.fetch_add(1, Ordering::Relaxed).saturating_mul(csz);
                            if start >= flen {
                                break;
                            }
                            let end = (start + csz).min(flen);
                            let mut counts = Vec::with_capacity(end - start);
                            let mut cands = Vec::new();
                            let mut chunk_gen = 0u64;
                            let mut bad = false;

                            if let Some(rules) = m.flat_rules.as_deref() {
                                'states_br: for &cur in &frontier[start..end] {
                                    let mut emitted_any = false;
                                    let c0 = cands.len();
                                    for (ai, &(gm, gv, wk, ws, check_inv)) in rules.iter().enumerate() {
                                        if cur.bitand(gm) == gv {
                                            emitted_any = true;
                                            chunk_gen += 1;
                                            let nxt = cur.bitand(wk).bitor(ws);
                                            if has_cons {
                                                match m.check_constraints(nxt, &mut inv_locals) {
                                                    Ok(true) => {}
                                                    Ok(false) => {
                                                        if check_inv && !matches!(m.check_action_invs(ai, nxt, &mut inv_locals), Ok(true)) {
                                                            bad = true;
                                                            break 'states_br;
                                                        }
                                                        continue;
                                                    }
                                                    Err(Bail) => {
                                                        bad = true;
                                                        break 'states_br;
                                                    }
                                                }
                                            }
                                            if !seen.contains(nxt) && ls.insert(nxt) {
                                                if check_inv && !matches!(m.check_action_invs(ai, nxt, &mut inv_locals), Ok(true)) {
                                                    bad = true;
                                                    break 'states_br;
                                                }
                                                cands.push(nxt);
                                            }
                                        }
                                    }
                                    if check_deadlock && !emitted_any {
                                        bad = true;
                                        break 'states_br;
                                    }
                                    counts.push((cands.len() - c0) as u32);
                                }
                            } else {
                                let fg = &m.fast_guards;
                                'states: for &cur in &frontier[start..end] {
                                    let mut emitted_any = false;
                                    let c0 = cands.len();
                                    for ai in 0..n_acts {
                                        let (gm, gv) = unsafe { *fg.get_unchecked(ai) };
                                        if cur.bitand(gm) != gv {
                                            continue;
                                        }
                                        let res = m.actions[ai].exec_root(cur, m.all_vars_mask, &mut act_locals, &mut |nxt| {
                                            emitted_any = true;
                                            chunk_gen += 1;
                                            if has_cons {
                                                if !m.check_constraints(nxt, &mut inv_locals)? {
                                                    if has_invs && !m.check_action_invs(ai, nxt, &mut inv_locals)? {
                                                        return Err(Bail);
                                                    }
                                                    return Ok(());
                                                }
                                            }
                                            if !seen.contains(nxt) && ls.insert(nxt) {
                                                if has_invs && !m.check_action_invs(ai, nxt, &mut inv_locals)? {
                                                    return Err(Bail);
                                                }
                                                cands.push(nxt);
                                            }
                                            Ok(())
                                        });
                                        if res.is_err() {
                                            bad = true;
                                            break 'states;
                                        }
                                    }
                                    if check_deadlock && !emitted_any {
                                        bad = true;
                                        break 'states;
                                    }
                                    counts.push((cands.len() - c0) as u32);
                                }
                            }

                            if bad {
                                sh.failed.store(true, Ordering::Release);
                                break;
                            }
                            my_chunks.push(WorkerChunk { start, gen: chunk_gen, counts, cands });
                        }
                        if !sh.failed.load(Ordering::Relaxed) {
                            let mut slot = sh.slots[wid].lock().unwrap();
                            std::mem::swap(&mut slot.chunks, &mut my_chunks);
                        }
                        eb.wait();
                    }
                }
            }));
        }
        Self { workers, shared, start_bar, end_bar, handles }
    }

    fn expand_level_concurrent(
        &mut self,
        frontier: &[W],
        seen: &mut SeenSet<W>,
        next_frontier: &mut Vec<W>,
        outdeg: &mut Vec<u64>,
        generated: &mut u64,
    ) -> BR<()> {
        let n = frontier.len();
        seen.ensure_room_for_parallel(n);
        let chunk = (n / (self.workers * 8)).clamp(128, 512);
        self.shared.failed.store(false, Ordering::Relaxed);
        self.shared.concurrent_seen.store(true, Ordering::Relaxed);
        self.shared.next_chunk.store(0, Ordering::Relaxed);
        self.shared.chunk_size.store(chunk, Ordering::Relaxed);
        self.shared.frontier_ptr.store(frontier.as_ptr() as usize, Ordering::Relaxed);
        self.shared.frontier_len.store(n, Ordering::Relaxed);
        self.shared.seen_ptr.store(seen as *const SeenSet<W> as usize, Ordering::Relaxed);

        self.start_bar.wait();
        self.end_bar.wait();

        if self.shared.failed.load(Ordering::Acquire) {
            return Err(Bail);
        }
        let mut total_inserted = 0usize;
        let mut has_overflow = false;
        for sm in &self.shared.slots {
            let slot = sm.lock().unwrap();
            *generated += slot.gen;
            total_inserted += slot.inserted;
            next_frontier.extend_from_slice(&slot.next_frontier);
            if slot.outdeg.len() > outdeg.len() {
                outdeg.resize(slot.outdeg.len(), 0);
            }
            for (d, &c) in slot.outdeg.iter().enumerate() {
                outdeg[d] += c;
            }
            if !slot.overflow.is_empty() {
                has_overflow = true;
            }
        }
        seen.add_len(total_inserted);
        if has_overflow {
            for sm in &self.shared.slots {
                let mut slot = sm.lock().unwrap();
                if slot.overflow.is_empty() {
                    continue;
                }
                let mut ov_fresh = std::mem::take(&mut slot.overflow_fresh);
                for (nxt, idx) in slot.overflow.drain(..) {
                    if seen.insert(nxt) {
                        next_frontier.push(nxt);
                        ov_fresh[idx] += 1;
                    }
                }
                for f in ov_fresh {
                    bump_outdeg(outdeg, f);
                }
            }
        }
        Ok(())
    }

    fn expand_level_chunks(&mut self, frontier: &[W], seen: &SeenSet<W>) -> BR<Vec<WorkerChunk<W>>> {
        let n = frontier.len();
        let chunk = (n / (self.workers * 8)).clamp(64, 512);
        self.shared.failed.store(false, Ordering::Relaxed);
        self.shared.concurrent_seen.store(false, Ordering::Relaxed);
        self.shared.next_chunk.store(0, Ordering::Relaxed);
        self.shared.chunk_size.store(chunk, Ordering::Relaxed);
        self.shared.frontier_ptr.store(frontier.as_ptr() as usize, Ordering::Relaxed);
        self.shared.frontier_len.store(n, Ordering::Relaxed);
        self.shared.seen_ptr.store(seen as *const SeenSet<W> as usize, Ordering::Relaxed);

        self.start_bar.wait();
        self.end_bar.wait();

        if self.shared.failed.load(Ordering::Acquire) {
            return Err(Bail);
        }
        let mut chunks = Vec::new();
        for sm in &self.shared.slots {
            chunks.append(&mut sm.lock().unwrap().chunks);
        }
        chunks.sort_unstable_by_key(|c| c.start);
        Ok(chunks)
    }
}

#[cfg(not(target_arch = "wasm32"))]
impl<W: PackedWord> Drop for ParPool<W> {
    fn drop(&mut self) {
        self.shared.exit.store(true, Ordering::Release);
        self.start_bar.wait();
        for h in self.handles.drain(..) {
            let _ = h.join();
        }
    }
}

fn run_bfs_safety<W: PackedWord>(m: Arc<CompiledModel<W>>, workers: usize) -> BR<BfsOutcome<W>> {
    let mut act_locals = [0u64; 16];
    let mut inv_locals = [0u64; 16];
    let use_direct = m.total_bits <= 20;
    let mut seen: SeenSet<W> = if use_direct {
        SeenSet::Direct(DirectBitSet::new(m.total_bits))
    } else {
        #[cfg(not(target_arch = "wasm32"))]
        if W::IS_U64 {
            SeenSet::AtomicU64(AtomicU64Set::with_capacity(1 << 16))
        } else {
            SeenSet::Hash(PackedSet::with_capacity(1 << 16))
        }
        #[cfg(target_arch = "wasm32")]
        {
            SeenSet::Hash(PackedSet::with_capacity(1 << 16))
        }
    };

    let mut cur_frontier: Vec<W> = Vec::with_capacity(if use_direct { (1usize << m.total_bits).min(1 << 16) } else { 1024 });
    let mut next_frontier: Vec<W> = Vec::new();
    let mut generated = 0u64;
    let mut init_generated = 0u64;
    let mut init_distinct = 0u64;
    let mut depth = 0u32;

    // 1. Initial states
    let mut handle_init = |s: W, locals: &mut [u64; 16]| -> BR<()> {
        generated += 1;
        init_generated += 1;
        let in_model = if m.has_constraints { m.check_constraints(s, locals)? } else { true };
        let unseen = if in_model {
            if seen.insert(s) {
                cur_frontier.push(s);
                init_distinct += 1;
                if depth == 0 {
                    depth = 1;
                }
                true
            } else {
                false
            }
        } else {
            true
        };
        if unseen {
            if m.has_invariants && !m.check_all_invs(s, locals)? {
                return Err(Bail);
            }
            if !m.implied_inits.is_empty() && !m.check_implied_inits(s, locals)? {
                return Err(Bail);
            }
        }
        Ok(())
    };

    if let Some(plan) = &m.init_plan {
        let mut s = W::ZERO;
        let mut assigned = 0u128;
        let mut init_locals = [0u64; 16];
        plan.exec(&mut s, &mut assigned, &mut init_locals, &mut |st, asgn, _| {
            if asgn != m.all_vars_mask {
                return Err(Bail);
            }
            handle_init(st, &mut inv_locals)
        })?;
    } else if let Some(inits) = &m.init_states {
        for &st in inits {
            handle_init(st, &mut inv_locals)?;
        }
    } else {
        return Err(Bail);
    }

    // 2. Level-synchronous BFS
    let mut outdeg: Vec<u64> = Vec::with_capacity(64);
    let mut lvl = 1u32;
    let n_acts = m.actions.len();
    let check_deadlock = m.check_deadlock;
    let has_cons = m.has_constraints;
    let has_invs = m.has_invariants;
    #[cfg(not(target_arch = "wasm32"))]
    let par_workers = workers.min(8);
    #[cfg(not(target_arch = "wasm32"))]
    let mut pool: Option<ParPool<W>> = None;
    let mut batch: Vec<(W, u16, bool)> = Vec::with_capacity(256);
    let mut batch_ends: [usize; 16] = [0; 16];
    const PF: usize = 12;

    while !cur_frontier.is_empty() {
        next_frontier.clear();
        #[cfg(not(target_arch = "wasm32"))]
        let ran_par = {
            let fl = cur_frontier.len();
            let est_work = fl.saturating_mul(n_acts);
            let want_par = if pool.is_some() {
                fl >= 512 && est_work >= 15_000
            } else {
                fl >= 2_048 && (est_work >= 85_000 || (n_acts == 1 && fl >= 32_768))
            };
            if par_workers > 1 && want_par {
                let p = pool.get_or_insert_with(|| ParPool::new(par_workers, m.clone()));
                if seen.supports_concurrent() {
                    p.expand_level_concurrent(&cur_frontier, &mut seen, &mut next_frontier, &mut outdeg, &mut generated)?;
                } else {
                    let chunks = p.expand_level_chunks(&cur_frontier, &seen)?;
                    for ch in chunks {
                        generated += ch.gen;
                        let mut ci = 0usize;
                        for cnt in ch.counts {
                            let mut fresh = 0u32;
                            for _ in 0..cnt {
                                let nxt = ch.cands[ci];
                                ci += 1;
                                if seen.insert(nxt) {
                                    next_frontier.push(nxt);
                                    fresh += 1;
                                }
                            }
                            bump_outdeg(&mut outdeg, fresh);
                        }
                    }
                }
                true
            } else {
                false
            }
        };
        #[cfg(target_arch = "wasm32")]
        let ran_par = {
            let _ = workers;
            false
        };
        if !ran_par {
            if use_direct {
                if let Some(rules) = m.flat_rules.as_deref() {
                    for &cur in &cur_frontier {
                        let mut emitted_any = false;
                        let mut fresh = 0u32;
                        for (ai, &(gm, gv, wk, ws, check_inv)) in rules.iter().enumerate() {
                            if cur.bitand(gm) == gv {
                                emitted_any = true;
                                generated += 1;
                                let nxt = cur.bitand(wk).bitor(ws);
                                if has_cons {
                                    if !m.check_constraints(nxt, &mut inv_locals)? {
                                        if check_inv && !m.check_action_invs(ai, nxt, &mut inv_locals)? {
                                            return Err(Bail);
                                        }
                                        continue;
                                    }
                                }
                                if seen.insert(nxt) {
                                    if check_inv && !m.check_action_invs(ai, nxt, &mut inv_locals)? {
                                        return Err(Bail);
                                    }
                                    next_frontier.push(nxt);
                                    fresh += 1;
                                }
                            }
                        }
                        if check_deadlock && !emitted_any {
                            return Err(Bail);
                        }
                        bump_outdeg(&mut outdeg, fresh);
                    }
                } else {
                    let fg = &m.fast_guards;
                    for &cur in &cur_frontier {
                        let mut emitted_any = false;
                        let mut fresh = 0u32;
                        for ai in 0..n_acts {
                            let (gm, gv) = unsafe { *fg.get_unchecked(ai) };
                            if cur.bitand(gm) != gv {
                                continue;
                            }
                            m.actions[ai].exec_root(cur, m.all_vars_mask, &mut act_locals, &mut |nxt| {
                                emitted_any = true;
                                generated += 1;
                                if has_cons {
                                    if !m.check_constraints(nxt, &mut inv_locals)? {
                                        if has_invs && !m.check_action_invs(ai, nxt, &mut inv_locals)? {
                                            return Err(Bail);
                                        }
                                        return Ok(());
                                    }
                                }
                                if seen.insert(nxt) {
                                    if has_invs && !m.check_action_invs(ai, nxt, &mut inv_locals)? {
                                        return Err(Bail);
                                    }
                                    next_frontier.push(nxt);
                                    fresh += 1;
                                }
                                Ok(())
                            })?;
                        }
                        if check_deadlock && !emitted_any {
                            return Err(Bail);
                        }
                        bump_outdeg(&mut outdeg, fresh);
                    }
                }
            } else {
            let fl = cur_frontier.len();
            let mut pos = 0usize;
            while pos < fl {
                let bend = (pos + 16).min(fl);
                let bstates = bend - pos;
                batch.clear();
                if let Some(rules) = m.flat_rules.as_deref() {
                    for si in 0..bstates {
                        let cur = unsafe { *cur_frontier.get_unchecked(pos + si) };
                        let b0 = batch.len();
                        for (ai, &(gm, gv, wk, ws, check_inv)) in rules.iter().enumerate() {
                            if cur.bitand(gm) == gv {
                                batch.push((cur.bitand(wk).bitor(ws), ai as u16, check_inv));
                            }
                        }
                        if check_deadlock && batch.len() == b0 {
                            return Err(Bail);
                        }
                        batch_ends[si] = batch.len();
                    }
                } else {
                    let fg = &m.fast_guards;
                    for si in 0..bstates {
                        let cur = unsafe { *cur_frontier.get_unchecked(pos + si) };
                        let b0 = batch.len();
                        for ai in 0..n_acts {
                            let (gm, gv) = unsafe { *fg.get_unchecked(ai) };
                            if cur.bitand(gm) != gv {
                                continue;
                            }
                            m.actions[ai].exec_root(cur, m.all_vars_mask, &mut act_locals, &mut |nxt| {
                                batch.push((nxt, ai as u16, has_invs));
                                Ok(())
                            })?;
                        }
                        if check_deadlock && batch.len() == b0 {
                            return Err(Bail);
                        }
                        batch_ends[si] = batch.len();
                    }
                }

                let total_b = batch.len();
                generated += total_b as u64;
                let pf_init = PF.min(total_b);
                for k in 0..pf_init {
                    seen.prefetch(unsafe { batch.get_unchecked(k).0 });
                }
                let mut bi = 0usize;
                for si in 0..bstates {
                    let s_end = batch_ends[si];
                    let mut fresh = 0u32;
                    while bi < s_end {
                        if bi + PF < total_b {
                            seen.prefetch(unsafe { batch.get_unchecked(bi + PF).0 });
                        }
                        let (nxt, ai, check_inv) = unsafe { *batch.get_unchecked(bi) };
                        bi += 1;
                        if has_cons {
                            if !m.check_constraints(nxt, &mut inv_locals)? {
                                if check_inv && !m.check_action_invs(ai as usize, nxt, &mut inv_locals)? {
                                    return Err(Bail);
                                }
                                continue;
                            }
                        }
                        if seen.insert(nxt) {
                            if check_inv && !m.check_action_invs(ai as usize, nxt, &mut inv_locals)? {
                                return Err(Bail);
                            }
                            next_frontier.push(nxt);
                            fresh += 1;
                        }
                    }
                    bump_outdeg(&mut outdeg, fresh);
                }
                pos = bend;
            }
            }
        }

        if !next_frontier.is_empty() {
            lvl += 1;
            depth = depth.max(lvl);
        }
        std::mem::swap(&mut cur_frontier, &mut next_frontier);
    }

    Ok(BfsOutcome {
        generated,
        distinct: seen.len() as u64,
        depth,
        init_generated,
        init_distinct,
        outdeg,
        all_states: Vec::new(),
        inits: Vec::new(),
        parent: Vec::new(),
        level: Vec::new(),
        act: Vec::new(),
        succ: Vec::new(),
        succ_act: Vec::new(),
    })
}

fn run_bfs_graph<W: PackedWord>(m: &CompiledModel<W>, live_next: usize) -> BR<BfsOutcome<W>> {
    let mut act_locals = [0u64; 16];
    let mut inv_locals = [0u64; 16];
    let mut map = PackedMap::<W>::with_capacity(1 << 14);
    let mut all_states: Vec<W> = Vec::with_capacity(4096);
    let mut inits: Vec<u32> = Vec::new();
    let mut parent: Vec<u32> = Vec::with_capacity(4096);
    let mut level: Vec<u32> = Vec::with_capacity(4096);
    let mut act: Vec<i32> = Vec::with_capacity(4096);
    let mut succ: Vec<Vec<u32>> = Vec::with_capacity(4096);
    let mut succ_act: Vec<Vec<u32>> = Vec::with_capacity(4096);
    let mut outdeg: Vec<u64> = Vec::with_capacity(64);

    let mut generated = 0u64;
    let mut init_generated = 0u64;
    let mut init_distinct = 0u64;
    let mut depth = 0u32;

    let mut handle_init = |s: W, locals: &mut [u64; 16]| -> BR<()> {
        generated += 1;
        init_generated += 1;
        let in_model = if m.has_constraints { m.check_constraints(s, locals)? } else { true };
        let unseen = if in_model {
            let nid = all_states.len() as u32;
            let (_, fresh) = map.get_or_insert(s, nid);
            if fresh {
                all_states.push(s);
                parent.push(NO_PARENT);
                level.push(1);
                act.push(-1);
                inits.push(nid);
                succ.push(Vec::new());
                succ_act.push(Vec::new());
                init_distinct += 1;
                if depth == 0 {
                    depth = 1;
                }
            }
            fresh
        } else {
            true
        };
        if unseen {
            if m.has_invariants && !m.check_all_invs(s, locals)? {
                return Err(Bail);
            }
            if !m.implied_inits.is_empty() && !m.check_implied_inits(s, locals)? {
                return Err(Bail);
            }
        }
        Ok(())
    };

    if let Some(plan) = &m.init_plan {
        let mut s = W::ZERO;
        let mut assigned = 0u128;
        let mut init_locals = [0u64; 16];
        plan.exec(&mut s, &mut assigned, &mut init_locals, &mut |st, asgn, _| {
            if asgn != m.all_vars_mask {
                return Err(Bail);
            }
            handle_init(st, &mut inv_locals)
        })?;
    } else if let Some(init_list) = &m.init_states {
        for &st in init_list {
            handle_init(st, &mut inv_locals)?;
        }
    } else {
        return Err(Bail);
    }

    let n_acts = m.actions.len();
    let check_deadlock = m.check_deadlock;
    let has_cons = m.has_constraints;
    let has_invs = m.has_invariants;

    let mut head = 0usize;
    while head < all_states.len() {
        let sid = head;
        if sid == live_next {
            return Err(Bail);
        }
        head += 1;
        let cur = all_states[sid];
        let lvl = level[sid];
        let mut emitted_any = false;
        let mut fresh = 0u32;

        for ai in 0..n_acts {
            m.actions[ai].exec_root(cur, m.all_vars_mask, &mut act_locals, &mut |nxt| {
                emitted_any = true;
                generated += 1;
                if has_cons {
                    if !m.check_constraints(nxt, &mut inv_locals)? {
                        if has_invs && !m.check_action_invs(ai, nxt, &mut inv_locals)? {
                            return Err(Bail);
                        }
                        return Ok(());
                    }
                }
                let nid = all_states.len() as u32;
                let (tid, is_new) = map.get_or_insert(nxt, nid);
                if is_new {
                    if has_invs && !m.check_action_invs(ai, nxt, &mut inv_locals)? {
                        return Err(Bail);
                    }
                    all_states.push(nxt);
                    parent.push(sid as u32);
                    level.push(lvl + 1);
                    act.push(ai as i32);
                    succ.push(Vec::new());
                    succ_act.push(Vec::new());
                    if lvl + 1 > depth {
                        depth = lvl + 1;
                    }
                    fresh += 1;
                }
                succ[sid].push(tid);
                succ_act[sid].push(ai as u32);
                Ok(())
            })?;
        }
        if check_deadlock && !emitted_any {
            return Err(Bail);
        }
        let fi = fresh as usize;
        if outdeg.len() <= fi {
            outdeg.resize(fi + 1, 0);
        }
        outdeg[fi] += 1;
    }

    Ok(BfsOutcome {
        generated,
        distinct: all_states.len() as u64,
        depth,
        init_generated,
        init_distinct,
        outdeg,
        all_states,
        inits,
        parent,
        level,
        act,
        succ,
        succ_act,
    })
}

// ============================================================================
// 8. Top-Level Entry Point (`try_run`)
// ============================================================================

fn bp_debug() -> bool {
    std::env::var_os("EVERYSTATE_BITPACK_DEBUG").is_some()
}

fn compile_and_run<W: PackedWord>(checker: &mut Checker, mut layout: StateLayout, events: &mut dyn Events) -> Option<CheckResult> {
    let dbg = bp_debug();
    let model = checker.model;
    let nv = model.vars.len();
    let all_vars_mask = if nv == 128 { u128::MAX } else { (1u128 << nv) - 1 };

    let (init_plan, init_states, actions, action_writes, constraints, invariants, implied_inits) = {
        let mut comp = BpComp::<W>::new(model, &mut layout);

        // Compile constraints
        let mut constraints = Vec::with_capacity(model.constraints.len());
        for (ci, c) in model.constraints.iter().enumerate() {
            let sc = match comp.root_scope(&c.ctx) {
                Some(s) => s,
                None => {
                    if dbg { eprintln!("bitpack: decline constraint[{ci}] root_scope"); }
                    return None;
                }
            };
            let b = match comp.compile_bool(c.e, &sc) {
                Some(b) => b,
                None => {
                    if dbg { eprintln!("bitpack: decline constraint[{ci}] compile"); }
                    return None;
                }
            };
            constraints.push(b);
        }

        // Compile invariants (flattened into conjuncts for static per-action slicing)
        let mut invariants = Vec::new();
        for (ii, inv) in model.invariants.iter().enumerate() {
            let sc = match comp.root_scope(&inv.ctx) {
                Some(s) => s,
                None => {
                    if dbg { eprintln!("bitpack: decline invariant[{ii}] root_scope"); }
                    return None;
                }
            };
            let mut raw = Vec::new();
            flatten_conj(inv.e, &mut Vec::new(), &mut raw);
            for (ji, node) in raw.into_iter().enumerate() {
                comp.read_vars = 0;
                let b = match comp.compile_bool(node, &sc) {
                    Some(b) => b,
                    None => {
                        if dbg { eprintln!("bitpack: decline invariant[{ii}].conj[{ji}] compile"); }
                        return None;
                    }
                };
                if matches!(b, BoolExpr::Const(true)) {
                    continue; // verified tautology over packed domain
                }
                let reads = b.reads(comp.layout) | comp.read_vars;
                invariants.push(InvConj { expr: b, reads });
            }
        }

        // Compile implied_inits
        let mut implied_inits = Vec::with_capacity(model.implied_inits.len());
        for (pi, p) in model.implied_inits.iter().enumerate() {
            let sc = match comp.root_scope(&p.ctx) {
                Some(s) => s,
                None => {
                    if dbg { eprintln!("bitpack: decline implied_init[{pi}] root_scope"); }
                    return None;
                }
            };
            let b = match comp.compile_bool(p.e, &sc) {
                Some(b) => b,
                None => {
                    if dbg { eprintln!("bitpack: decline implied_init[{pi}] compile"); }
                    return None;
                }
            };
            if !matches!(b, BoolExpr::Const(true)) {
                implied_inits.push(b);
            }
        }

        // Compile actions
        let mut actions = Vec::with_capacity(model.actions.len());
        let mut action_writes = Vec::with_capacity(model.actions.len());
        for (ai, a) in model.actions.iter().enumerate() {
            let sc = match comp.root_scope(&a.ctx) {
                Some(s) => s,
                None => {
                    if dbg { eprintln!("bitpack: decline action[{ai}] ({}) root_scope", a.name); }
                    return None;
                }
            };
            let act = match comp.compile_action(a.e, &sc) {
                Some(act) => comp.finalize_action(act),
                None => {
                    if dbg { eprintln!("bitpack: decline action[{ai}] ({}) compile", a.name); }
                    return None;
                }
            };
            let wm = BpComp::<W>::action_write_mask(&act);
            actions.push(act);
            action_writes.push(wm);
        }

        // Try compiling Init directly (avoids allocating 65k Value states in GameOfLife!)
        let mut init_assigned = 0u128;
        let init_plan = if model.inits.len() == 1 {
            comp.root_scope(&model.inits[0].ctx)
                .and_then(|sc| comp.compile_init_pred(model.inits[0].e, &sc, &mut init_assigned))
        } else {
            let mut parts = Vec::with_capacity(model.inits.len());
            let mut ok = true;
            for p in &model.inits {
                match comp.root_scope(&p.ctx).and_then(|sc| comp.compile_init_pred(p.e, &sc, &mut init_assigned)) {
                    Some(bi) => parts.push(bi),
                    None => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok { Some(BInit::And(parts)) } else { None }
        };

        let init_states = if init_plan.is_none() {
            let found = match checker.enumerate_init() {
                Ok(f) => f,
                Err(_) => {
                    if dbg { eprintln!("bitpack: decline enumerate_init err"); }
                    return None;
                }
            };
            let mut encoded = Vec::with_capacity(found.len());
            for s in &found {
                match comp.layout.encode_state::<W>(s) {
                    Some(w) => encoded.push(w),
                    None => {
                        if dbg { eprintln!("bitpack: decline encode init state"); }
                        return None;
                    }
                }
            }
            Some(encoded)
        } else {
            None
        };

        if dbg {
            let br_cnt = actions.iter().filter(|a| matches!(a, BAction::BitRule { .. })).count();
            let det_cnt = actions.iter().filter(|a| matches!(a, BAction::Det { .. })).count();
            eprintln!(
                "bitpack: compiled bits={} vars={} acts={} (bitrule={}, det={}) invs={} cons={} init_plan={}",
                comp.layout.total_bits,
                nv,
                actions.len(),
                br_cnt,
                det_cnt,
                invariants.len(),
                constraints.len(),
                init_plan.is_some()
            );
        }

        (init_plan, init_states, actions, action_writes, constraints, invariants, implied_inits)
    };

    // Precompute per-action relevant invariant conjuncts
    let action_invs: Vec<Vec<usize>> = action_writes
        .iter()
        .map(|&wm| {
            invariants
                .iter()
                .enumerate()
                .filter(|(_, inv)| (inv.reads & wm) != 0)
                .map(|(idx, _)| idx)
                .collect()
        })
        .collect();

    let has_constraints = !constraints.is_empty();
    if actions.len() > u16::MAX as usize {
        return None;
    }

    let has_invariants = !invariants.is_empty();
    let record_graph = checker.opts.record_graph;
    let workers = checker.opts.par.as_ref().map_or(1, |p| p.workers);
    let live_next = checker.live_next;

    let flat_rules = if actions.iter().all(|a| matches!(a, BAction::BitRule { .. })) {
        Some(
            actions
                .iter()
                .enumerate()
                .map(|(ai, a)| match a {
                    BAction::BitRule { guard_mask, guard_val, write_keep, write_set, .. } => {
                        (*guard_mask, *guard_val, *write_keep, *write_set, !action_invs[ai].is_empty())
                    }
                    _ => unreachable!(),
                })
                .collect(),
        )
    } else {
        None
    };

    let fast_guards: Vec<(W, W)> = actions
        .iter()
        .map(|a| match a {
            BAction::BitRule { guard_mask, guard_val, .. } => (*guard_mask, *guard_val),
            BAction::Det { fast_mask, fast_val, .. } => (*fast_mask, *fast_val),
            _ => (W::ZERO, W::ZERO),
        })
        .collect();

    let compiled = Arc::new(CompiledModel::<W> {
        total_bits: layout.total_bits,
        all_vars_mask,
        check_deadlock: checker.opts.check_deadlock,
        init_states,
        init_plan,
        actions,
        fast_guards,
        flat_rules,
        constraints,
        invariants,
        implied_inits,
        action_invs,
        has_constraints,
        has_invariants,
    });

    let outcome = match if record_graph {
        run_bfs_graph(&compiled, live_next)
    } else {
        run_bfs_safety(compiled, workers)
    } {
        Ok(o) => o,
        Err(Bail) => {
            if dbg { eprintln!("bitpack: bailed during BFS"); }
            return None;
        }
    };
    if dbg {
        eprintln!("bitpack: SUCCESS gen={} dist={} depth={}", outcome.generated, outcome.distinct, outcome.depth);
    }

    // Success: commit verified statistics (and lazy packed graph if needed for liveness)
    events.init_done(outcome.init_generated, outcome.init_distinct);
    checker.generated = outcome.generated;
    checker.init_generated = outcome.init_generated;
    checker.init_distinct = outcome.init_distinct;
    checker.depth = outcome.depth;
    checker.outdeg = outcome.outdeg;
    checker.cur_level = outcome.depth;

    if record_graph {
        let n_states = outcome.all_states.len();
        checker.packed_graph = Some(PackedGraph {
            layout,
            words: W::pack_words(outcome.all_states),
            all_vars_mask,
        });
        checker.inits = outcome.inits;
        checker.parent = outcome.parent;
        let mut level_first = Vec::new();
        for (idx, &lv) in outcome.level.iter().enumerate() {
            if lv as usize > level_first.len() {
                level_first.push(idx as u32);
            }
        }
        checker.level_first = level_first;
        checker.act = outcome.act;
        checker.succ = outcome.succ;
        checker.succ_act = outcome.succ_act;
        checker.head = n_states;
    } else {
        checker.head = outcome.distinct as usize;
    }

    let outdegree = compute_outdegree(&checker.outdeg);
    let mut res = CheckResult {
        status: "ok",
        name: None,
        message: None,
        trace: None,
        loop_to: None,
        loop_action: None,
        live_branches: 0,
        finite: false,
        also: None,
        call_stack: None,
        code: None,
        generated: outcome.generated,
        distinct: outcome.distinct,
        queue: 0,
        depth: outcome.depth,
        init_generated: outcome.init_generated,
        init_distinct: outcome.init_distinct,
        print_summary: true,
        outdegree,
    };
    let _ = &mut res;
    Some(res)
}

fn compute_outdegree(outdeg: &[u64]) -> Option<Outdegree> {
    let n: u64 = outdeg.iter().sum();
    if n == 0 {
        return None;
    }
    let sum: u64 = outdeg.iter().enumerate().map(|(d, c)| d as u64 * c).sum();
    let avg = (sum as f64 / n as f64 + 0.5).floor() as u32;
    let p = ((n as f64 * 0.95).ceil() as u64).saturating_sub(1).min(n - 1);
    let (mut seen, mut p95) = (0u64, 0u32);
    for (d, c) in outdeg.iter().enumerate() {
        seen += c;
        if seen > p {
            p95 = d as u32;
            break;
        }
    }
    let min = outdeg.iter().position(|c| *c > 0).unwrap_or(0) as u32;
    Some(Outdegree { min, avg, p95, max: outdeg.len() as u32 - 1 })
}

fn pred_pure(p: &Pred) -> bool {
    !impure(p.e, &mut HashSet::new())
}

/// Attempts to check `checker.model` using the finite-domain bit-packed backend.
/// Returns `Some(CheckResult)` ONLY when the entire reachable state graph is verified `"ok"`.
/// Returns `None` without mutating `checker` or emitting events on any unsupported feature,
/// violation, deadlock, error, or out-of-domain bail so the generic `Checker` handles it.
pub fn try_run(checker: &mut Checker, events: &mut dyn Events) -> Option<CheckResult> {
    // Respect diagnostic / differential testing switches
    if !crate::compile::enabled()
        || matches!(std::env::var("EVERYSTATE_BITPACK").as_deref(), Ok("off" | "0"))
        || matches!(std::env::var("EVERYSTATE_STEP_CACHE").as_deref(), Ok("always"))
        || std::env::var_os("EVERYSTATE_EVAL_STATS").is_some()
        || std::env::var_os("EVERYSTATE_PAR_MIN").is_some()
        || std::env::var_os("EVERYSTATE_PAR_DEBUG").is_some()
        || checker.ext.is_some()
        || checker.onfly.is_some()
        || checker.live_next <= 64
    {
        return None;
    }

    let m = checker.model;
    // Skip `-dump` mode (record_graph without liveness) and unsupported features
    if (checker.opts.record_graph && m.live_props.is_empty())
        || any_typed()
        || m.vars.is_empty()
        || m.vars.len() > 128
        || m.inits.is_empty()
        || m.actions.is_empty()
        || m.symmetry.is_some()
        || m.view.is_some()
        || !m.action_constraints.is_empty()
        || !m.implied_actions.is_empty()
        || !m.postconditions.is_empty()
    {
        return None;
    }

    // Purity gate across every predicate and action
    if !m.inits.iter().all(pred_pure)
        || !m.invariants.iter().all(pred_pure)
        || !m.implied_inits.iter().all(pred_pure)
        || !m.constraints.iter().all(pred_pure)
        || !m.actions.iter().all(|a| !impure(a.e, &mut HashSet::new()))
    {
        return None;
    }

    let layout = match infer_layout(m) {
        Some(l) => l,
        None => {
            if bp_debug() {
                eprintln!("bitpack: decline infer_layout");
            }
            return None;
        }
    };
    if layout.total_bits <= 63 {
        compile_and_run::<u64>(checker, layout, events)
    } else if layout.total_bits <= 127 {
        compile_and_run::<u128>(checker, layout, events)
    } else {
        if bp_debug() {
            eprintln!("bitpack: decline too wide ({} bits)", layout.total_bits);
        }
        None
    }
}


// ============================================================================
// 9. Compiler Optimization Passes: BitRule, PopRule, Quant LICM & Unrolling
// ============================================================================

enum BitGuard<W: PackedWord> {
    AlwaysTrue,
    AlwaysFalse,
    Mask(W, W),
    Dynamic,
}

fn try_bit_guard<W: PackedWord>(g: &BoolExpr<W>) -> BitGuard<W> {
    match g {
        BoolExpr::Const(true) => BitGuard::AlwaysTrue,
        BoolExpr::Const(false) => BitGuard::AlwaysFalse,
        BoolExpr::Bit(pos) => {
            let b = W::ZERO.set_bit(*pos);
            BitGuard::Mask(b, b)
        }
        BoolExpr::Not(inner) => match inner.as_ref() {
            BoolExpr::Bit(pos) => BitGuard::Mask(W::ZERO.set_bit(*pos), W::ZERO),
            BoolExpr::SetBitTest(set, bit) => match set.as_ref() {
                SetExpr::Field { shift, mask } if *bit < 64 && ((*mask >> *bit) & 1) != 0 => {
                    BitGuard::Mask(W::ZERO.set_bit(*shift + *bit), W::ZERO)
                }
                _ => BitGuard::Dynamic,
            },
            _ => BitGuard::Dynamic,
        },
        BoolExpr::FieldEq { shift, mask, target } => {
            if (*target & !*mask) != 0 {
                BitGuard::AlwaysFalse
            } else {
                BitGuard::Mask(W::from_u64(*mask).shl(*shift), W::from_u64(*target).shl(*shift))
            }
        }
        BoolExpr::FieldZero { shift, mask } => BitGuard::Mask(W::from_u64(*mask).shl(*shift), W::ZERO),
        BoolExpr::SetBitTest(set, bit) => match set.as_ref() {
            SetExpr::Field { shift, mask } if *bit < 64 && ((*mask >> *bit) & 1) != 0 => {
                let b = W::ZERO.set_bit(*shift + *bit);
                BitGuard::Mask(b, b)
            }
            _ => BitGuard::Dynamic,
        },
        BoolExpr::SetEq(a, b) => match (a.as_ref(), b.as_ref()) {
            (SetExpr::Field { shift, mask }, SetExpr::Const(c))
            | (SetExpr::Const(c), SetExpr::Field { shift, mask }) => {
                if (*c & !*mask) != 0 {
                    BitGuard::AlwaysFalse
                } else {
                    BitGuard::Mask(W::from_u64(*mask).shl(*shift), W::from_u64(*c).shl(*shift))
                }
            }
            _ => BitGuard::Dynamic,
        },
        BoolExpr::SeqEq(a, b) => match (a.as_ref(), b.as_ref()) {
            (SeqExpr::Field { shift, mask }, SeqExpr::Const(c))
            | (SeqExpr::Const(c), SeqExpr::Field { shift, mask }) => {
                if (*c & !*mask) != 0 {
                    BitGuard::AlwaysFalse
                } else {
                    BitGuard::Mask(W::from_u64(*mask).shl(*shift), W::from_u64(*c).shl(*shift))
                }
            }
            _ => BitGuard::Dynamic,
        },
        BoolExpr::And(xs) => {
            let mut fm = W::ZERO;
            let mut fv = W::ZERO;
            for x in xs {
                match try_bit_guard(x) {
                    BitGuard::AlwaysTrue => {}
                    BitGuard::AlwaysFalse => return BitGuard::AlwaysFalse,
                    BitGuard::Mask(m, v) => {
                        if fm.bitand(m).bitand(fv.bitxor(v)) != W::ZERO {
                            return BitGuard::AlwaysFalse;
                        }
                        fm = fm.bitor(m);
                        fv = fv.bitor(v);
                    }
                    BitGuard::Dynamic => return BitGuard::Dynamic,
                }
            }
            if fm == W::ZERO {
                BitGuard::AlwaysTrue
            } else {
                BitGuard::Mask(fm, fv)
            }
        }
        _ => BitGuard::Dynamic,
    }
}

fn try_const_write<W: PackedWord>(step: &DetStep<W>) -> Option<(W, W)> {
    match step {
        DetStep::OrBit { bit_pos } => {
            let b = W::ZERO.set_bit(*bit_pos);
            Some((b, b))
        }
        DetStep::ClearBit { bit_pos } => Some((W::ZERO.set_bit(*bit_pos), W::ZERO)),
        DetStep::PatchEntry { shift, entry_bits, at_slot: None, val, .. } => {
            let em = mask64(*entry_bits);
            let code = match val {
                FcnEntryExpr::Bool(BoolExpr::Const(b)) => *b as u64,
                FcnEntryExpr::Enum(EnumExpr::Const(c)) => *c as u64,
                FcnEntryExpr::IntRange { expr: IntExpr::Const(x), lo, hi } if *x >= *lo && *x <= *hi => {
                    (*x - *lo) as u64
                }
                _ => return None,
            };
            Some((W::from_u64(em).shl(*shift), W::from_u64(code & em).shl(*shift)))
        }
        DetStep::Write { shift, mask, expr } => {
            let val = match expr {
                VarExpr::Bool(BoolExpr::Const(b)) => W::from_u64(*b as u64),
                VarExpr::Enum(EnumExpr::Const(c)) => W::from_u64(*c as u64),
                VarExpr::IntRange { expr: IntExpr::Const(x), lo, hi } if *x >= *lo && *x <= *hi => {
                    W::from_u64((*x - *lo) as u64)
                }
                VarExpr::Subset(SetExpr::Const(c)) => W::from_u64(*c),
                VarExpr::Seq(SeqExpr::Const(c)) => W::from_u64(*c),
                VarExpr::Fcn(FcnExpr::Const(w)) => *w,
                _ => return None,
            };
            Some((mask.shl(*shift), val.bitand(*mask).shl(*shift)))
        }
        _ => None,
    }
}

/// Folds any pure `BoolExpr` whose ONLY state dependencies are at most one `Bit(self_bit)` and
/// exactly one `PopCount(nbr_mask)` (`nbr_mask.count_ones() <= 63`) into a 2-word truth-table `PopRule`.
fn try_fold_pop_rule<W: PackedWord>(b: &BoolExpr<W>) -> Option<BoolExpr<W>> {
    fn collect_int<W: PackedWord>(e: &IntExpr<W>, self_bit: &mut Option<u32>, pop_mask: &mut Option<W>) -> bool {
        match e {
            IntExpr::Const(_) => true,
            IntExpr::PopCount(m) => {
                if m.count_ones() > 63 {
                    return false;
                }
                match *pop_mask {
                    None => {
                        *pop_mask = Some(*m);
                        true
                    }
                    Some(prev) => prev == *m,
                }
            }
            IntExpr::Bit(p) => match *self_bit {
                None => {
                    *self_bit = Some(*p);
                    true
                }
                Some(prev) => prev == *p,
            },
            IntExpr::Neg(x) => collect_int(x, self_bit, pop_mask),
            IntExpr::Add(a, b) | IntExpr::Sub(a, b) | IntExpr::Mul(a, b) => {
                collect_int(a, self_bit, pop_mask) && collect_int(b, self_bit, pop_mask)
            }
            IntExpr::If(c, t, e) => {
                collect_bool(c, self_bit, pop_mask)
                    && collect_int(t, self_bit, pop_mask)
                    && collect_int(e, self_bit, pop_mask)
            }
            _ => false,
        }
    }
    fn collect_bool<W: PackedWord>(b: &BoolExpr<W>, self_bit: &mut Option<u32>, pop_mask: &mut Option<W>) -> bool {
        match b {
            BoolExpr::Const(_) => true,
            BoolExpr::Bit(p) => match *self_bit {
                None => {
                    *self_bit = Some(*p);
                    true
                }
                Some(prev) => prev == *p,
            },
            BoolExpr::Not(x) => collect_bool(x, self_bit, pop_mask),
            BoolExpr::And(xs) | BoolExpr::Or(xs) => xs.iter().all(|x| collect_bool(x, self_bit, pop_mask)),
            BoolExpr::Imp(a, b) | BoolExpr::Eqv(a, b) | BoolExpr::BoolEq(a, b) => {
                collect_bool(a, self_bit, pop_mask) && collect_bool(b, self_bit, pop_mask)
            }
            BoolExpr::If(c, t, e) => {
                collect_bool(c, self_bit, pop_mask)
                    && collect_bool(t, self_bit, pop_mask)
                    && collect_bool(e, self_bit, pop_mask)
            }
            BoolExpr::IntCmp { a, b, .. } => collect_int(a, self_bit, pop_mask) && collect_int(b, self_bit, pop_mask),
            BoolExpr::IntInRange { e, .. } | BoolExpr::IntInBitMask { e, .. } | BoolExpr::IntInList { e, .. } => {
                collect_int(e, self_bit, pop_mask)
            }
            _ => false,
        }
    }
    fn eval_int<W: PackedWord>(e: &IntExpr<W>, self_val: bool, cnt: i64) -> BR<i64> {
        match e {
            IntExpr::Const(v) => Ok(*v),
            IntExpr::PopCount(_) => Ok(cnt),
            IntExpr::Bit(_) => Ok(self_val as i64),
            IntExpr::Neg(x) => check_i32(eval_int(x, self_val, cnt)?.checked_neg().ok_or(Bail)?),
            IntExpr::Add(a, b) => check_i32(eval_int(a, self_val, cnt)?.checked_add(eval_int(b, self_val, cnt)?).ok_or(Bail)?),
            IntExpr::Sub(a, b) => check_i32(eval_int(a, self_val, cnt)?.checked_sub(eval_int(b, self_val, cnt)?).ok_or(Bail)?),
            IntExpr::Mul(a, b) => check_i32(eval_int(a, self_val, cnt)?.checked_mul(eval_int(b, self_val, cnt)?).ok_or(Bail)?),
            IntExpr::If(c, t, e) => if eval_bool(c, self_val, cnt)? { eval_int(t, self_val, cnt) } else { eval_int(e, self_val, cnt) },
            _ => Err(Bail),
        }
    }
    fn eval_bool<W: PackedWord>(b: &BoolExpr<W>, self_val: bool, cnt: i64) -> BR<bool> {
        match b {
            BoolExpr::Const(v) => Ok(*v),
            BoolExpr::Bit(_) => Ok(self_val),
            BoolExpr::Not(x) => Ok(!eval_bool(x, self_val, cnt)?),
            BoolExpr::And(xs) => {
                for x in xs {
                    if !eval_bool(x, self_val, cnt)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            BoolExpr::Or(xs) => {
                for x in xs {
                    if eval_bool(x, self_val, cnt)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            BoolExpr::Imp(a, b) => Ok(!eval_bool(a, self_val, cnt)? || eval_bool(b, self_val, cnt)?),
            BoolExpr::Eqv(a, b) | BoolExpr::BoolEq(a, b) => Ok(eval_bool(a, self_val, cnt)? == eval_bool(b, self_val, cnt)?),
            BoolExpr::If(c, t, e) => if eval_bool(c, self_val, cnt)? { eval_bool(t, self_val, cnt) } else { eval_bool(e, self_val, cnt) },
            BoolExpr::IntCmp { op, a, b } => {
                let x = eval_int(a, self_val, cnt)?;
                let y = eval_int(b, self_val, cnt)?;
                Ok(match op {
                    IntCmpOp::Eq => x == y,
                    IntCmpOp::Ne => x != y,
                    IntCmpOp::Lt => x < y,
                    IntCmpOp::Le => x <= y,
                    IntCmpOp::Gt => x > y,
                    IntCmpOp::Ge => x >= y,
                })
            }
            BoolExpr::IntInRange { e, lo, hi } => {
                let x = eval_int(e, self_val, cnt)?;
                Ok(x >= *lo && x <= *hi)
            }
            BoolExpr::IntInBitMask { e, lo, mask } => {
                let x = eval_int(e, self_val, cnt)?;
                let d = x.wrapping_sub(*lo);
                Ok((0..64).contains(&d) && ((*mask >> (d as u32)) & 1) != 0)
            }
            BoolExpr::IntInList { e, vals } => {
                let x = eval_int(e, self_val, cnt)?;
                Ok(vals.binary_search(&x).is_ok())
            }
            _ => Err(Bail),
        }
    }

    let mut self_bit = None;
    let mut pop_mask = None;
    if !collect_bool(b, &mut self_bit, &mut pop_mask) {
        return None;
    }
    let nbr_mask = pop_mask?;
    let max_cnt = nbr_mask.count_ones();
    let mut dead_lut = 0u64;
    let mut alive_lut = 0u64;
    for c in 0..=max_cnt {
        if eval_bool(b, false, c as i64).ok()? {
            dead_lut |= 1u64 << c;
        }
        if eval_bool(b, true, c as i64).ok()? {
            alive_lut |= 1u64 << c;
        }
    }
    Some(BoolExpr::PopRule {
        self_bit: self_bit.unwrap_or(0),
        nbr_mask,
        alive_lut,
        dead_lut,
    })
}

fn simplify_not_bool<W: PackedWord>(b: BoolExpr<W>) -> BoolExpr<W> {
    match b {
        BoolExpr::Const(v) => BoolExpr::Const(!v),
        BoolExpr::Not(inner) => *inner,
        BoolExpr::FieldEq { shift, mask, target } => BoolExpr::FieldNe { shift, mask, target },
        BoolExpr::FieldNe { shift, mask, target } => BoolExpr::FieldEq { shift, mask, target },
        BoolExpr::IntCmp { op, a, b } => {
            let nop = match op {
                IntCmpOp::Eq => IntCmpOp::Ne,
                IntCmpOp::Ne => IntCmpOp::Eq,
                IntCmpOp::Lt => IntCmpOp::Ge,
                IntCmpOp::Le => IntCmpOp::Gt,
                IntCmpOp::Gt => IntCmpOp::Le,
                IntCmpOp::Ge => IntCmpOp::Lt,
            };
            BoolExpr::IntCmp { op: nop, a, b }
        }
        other => BoolExpr::Not(Box::new(other)),
    }
}

fn bool_slot_mask<W: PackedWord>(b: &BoolExpr<W>) -> u32 {
    match b {
        BoolExpr::Const(_) | BoolExpr::Bail | BoolExpr::Bit(_) | BoolExpr::FieldEq { .. } | BoolExpr::FieldNe { .. } | BoolExpr::FieldZero { .. } | BoolExpr::PopRule { .. } => 0,
        BoolExpr::Not(x) => bool_slot_mask(x),
        BoolExpr::And(xs) | BoolExpr::Or(xs) => xs.iter().fold(0, |a, x| a | bool_slot_mask(x)),
        BoolExpr::Imp(a, b) | BoolExpr::Eqv(a, b) | BoolExpr::BoolEq(a, b) => bool_slot_mask(a) | bool_slot_mask(b),
        BoolExpr::If(c, t, e) => bool_slot_mask(c) | bool_slot_mask(t) | bool_slot_mask(e),
        BoolExpr::IntCmp { a, b, .. } => int_slot_mask(a) | int_slot_mask(b),
        BoolExpr::IntInRange { e, .. } | BoolExpr::IntInBitMask { e, .. } | BoolExpr::IntInList { e, .. } => int_slot_mask(e),
        BoolExpr::EnumEq(a, b) => enum_slot_mask(a) | enum_slot_mask(b),
        BoolExpr::EnumInMask { e, .. } => enum_slot_mask(e),
        BoolExpr::SetEq(a, b) | BoolExpr::SetSubseteq(a, b) => set_slot_mask(a) | set_slot_mask(b),
        BoolExpr::SetBitTest(s, _) => set_slot_mask(s),
        BoolExpr::SetHasInt { elem, set, .. } => int_slot_mask(elem) | set_slot_mask(set),
        BoolExpr::SetHasEnum { elem, set, .. } => enum_slot_mask(elem) | set_slot_mask(set),
        BoolExpr::SeqEq(a, b) => seq_slot_mask(a) | seq_slot_mask(b),
        BoolExpr::SeqNonEmpty(s, _) => seq_slot_mask(s),
        BoolExpr::FcnEq(a, b) => fcn_slot_mask(a) | fcn_slot_mask(b),
        BoolExpr::QuantInt { slot, body, .. } | BoolExpr::QuantIdx { slot, body, .. } => bool_slot_mask(body) & !(1u32 << *slot),
        BoolExpr::QuantSet { set, slot, body, .. } => set_slot_mask(set) | (bool_slot_mask(body) & !(1u32 << *slot)),
    }
}

fn int_slot_mask<W: PackedWord>(e: &IntExpr<W>) -> u32 {
    match e {
        IntExpr::Const(_) | IntExpr::Bail | IntExpr::Bit(_) | IntExpr::PopCount(_) | IntExpr::Field { .. } => 0,
        IntExpr::Local(s) => 1u32 << *s,
        IntExpr::EnumTable { expr, .. } => enum_slot_mask(expr),
        IntExpr::FcnIndexInt { key, .. } => int_slot_mask(key),
        IntExpr::FcnIndexEnum { key, .. } => enum_slot_mask(key),
        IntExpr::Neg(x) => int_slot_mask(x),
        IntExpr::Add(a, b) | IntExpr::Sub(a, b) | IntExpr::Mul(a, b) | IntExpr::Div(a, b) | IntExpr::Mod(a, b) => int_slot_mask(a) | int_slot_mask(b),
        IntExpr::If(c, t, e) => bool_slot_mask(c) | int_slot_mask(t) | int_slot_mask(e),
        IntExpr::SeqLen { seq, .. } | IntExpr::SeqHeadInt { seq, .. } => seq_slot_mask(seq),
        IntExpr::SeqIndexInt { seq, idx, .. } => seq_slot_mask(seq) | int_slot_mask(idx),
        IntExpr::SetCard(s) => set_slot_mask(s),
    }
}

fn enum_slot_mask<W: PackedWord>(e: &EnumExpr<W>) -> u32 {
    match e {
        EnumExpr::Const(_) | EnumExpr::Bail | EnumExpr::Field { .. } => 0,
        EnumExpr::Local(s) => 1u32 << *s,
        EnumExpr::FcnIndexInt { key, .. } => int_slot_mask(key),
        EnumExpr::FcnIndexEnum { key, .. } => enum_slot_mask(key),
        EnumExpr::SeqHead { seq, .. } => seq_slot_mask(seq),
        EnumExpr::SeqIndex { seq, idx, .. } => seq_slot_mask(seq) | int_slot_mask(idx),
        EnumExpr::If(c, t, e) => bool_slot_mask(c) | enum_slot_mask(t) | enum_slot_mask(e),
    }
}

fn set_slot_mask<W: PackedWord>(e: &SetExpr<W>) -> u32 {
    match e {
        SetExpr::Const(_) | SetExpr::Bail | SetExpr::Field { .. } => 0,
        SetExpr::Union(a, b) | SetExpr::Inter(a, b) | SetExpr::Diff(a, b) => set_slot_mask(a) | set_slot_mask(b),
        SetExpr::OrBit(a, _) | SetExpr::ClearBit(a, _) => set_slot_mask(a),
        SetExpr::AddInt { base, elem, .. } | SetExpr::RemInt { base, elem, .. } => set_slot_mask(base) | int_slot_mask(elem),
        SetExpr::AddEnum { base, elem, .. } | SetExpr::RemEnum { base, elem, .. } => set_slot_mask(base) | enum_slot_mask(elem),
        SetExpr::If(c, t, e) => bool_slot_mask(c) | set_slot_mask(t) | set_slot_mask(e),
    }
}

fn seq_slot_mask<W: PackedWord>(e: &SeqExpr<W>) -> u32 {
    match e {
        SeqExpr::Const(_) | SeqExpr::Bail | SeqExpr::Field { .. } => 0,
        SeqExpr::AppendEnum { seq, elem, .. } => seq_slot_mask(seq) | enum_slot_mask(elem),
        SeqExpr::AppendInt { seq, elem, .. } => seq_slot_mask(seq) | int_slot_mask(elem),
        SeqExpr::AppendBool { seq, elem, .. } => seq_slot_mask(seq) | bool_slot_mask(elem),
        SeqExpr::Tail { seq, .. } => seq_slot_mask(seq),
        SeqExpr::If(c, t, e) => bool_slot_mask(c) | seq_slot_mask(t) | seq_slot_mask(e),
    }
}

fn fcn_slot_mask<W: PackedWord>(e: &FcnExpr<W>) -> u32 {
    match e {
        FcnExpr::Const(_) | FcnExpr::Bail | FcnExpr::Var { .. } | FcnExpr::BoolPopGrid { .. } => 0,
        FcnExpr::Construct { entries, .. } => entries.iter().fold(0, |a, x| a | match x {
            FcnEntryExpr::Bool(b) => bool_slot_mask(b),
            FcnEntryExpr::IntRange { expr, .. } => int_slot_mask(expr),
            FcnEntryExpr::Enum(e) => enum_slot_mask(e),
        }),
        FcnExpr::Except { base, updates, .. } => {
            let mut m = fcn_slot_mask(base);
            for (k, v) in updates {
                m |= match k {
                    FcnUpdateKey::ConstIdx(_) => 0,
                    FcnUpdateKey::IntKey { key, .. } => int_slot_mask(key),
                    FcnUpdateKey::EnumKey { key } => enum_slot_mask(key),
                };
                m |= match v {
                    FcnEntryExpr::Bool(b) => bool_slot_mask(b),
                    FcnEntryExpr::IntRange { expr, .. } => int_slot_mask(expr),
                    FcnEntryExpr::Enum(e) => enum_slot_mask(e),
                };
            }
            m
        }
        FcnExpr::If(c, t, e) => bool_slot_mask(c) | fcn_slot_mask(t) | fcn_slot_mask(e),
    }
}

fn enum_infallible<W: PackedWord>(e: &EnumExpr<W>, bounds: &[(usize, u32)]) -> bool {
    match e {
        EnumExpr::Const(_) | EnumExpr::Local(_) | EnumExpr::Field { .. } => true,
        EnumExpr::FcnIndexEnum { dom_len, key, .. } => match key.as_ref() {
            EnumExpr::Const(c) => (*c as usize) < *dom_len,
            EnumExpr::Local(s) => bounds.iter().any(|&(bs, cnt)| bs == *s && (cnt as usize) <= *dom_len),
            _ => false,
        },
        EnumExpr::If(c, t, e) => bool_infallible(c, bounds) && enum_infallible(t, bounds) && enum_infallible(e, bounds),
        _ => false,
    }
}

fn int_infallible<W: PackedWord>(e: &IntExpr<W>, bounds: &[(usize, u32)]) -> bool {
    match e {
        IntExpr::Const(_) | IntExpr::Local(_) | IntExpr::Bit(_) | IntExpr::PopCount(_) | IntExpr::Field { .. } => true,
        IntExpr::FcnIndexEnum { dom_len, key, .. } => match key.as_ref() {
            EnumExpr::Const(c) => (*c as usize) < *dom_len,
            EnumExpr::Local(s) => bounds.iter().any(|&(bs, cnt)| bs == *s && (cnt as usize) <= *dom_len),
            _ => false,
        },
        IntExpr::If(c, t, e) => bool_infallible(c, bounds) && int_infallible(t, bounds) && int_infallible(e, bounds),
        _ => false,
    }
}

fn bool_infallible<W: PackedWord>(b: &BoolExpr<W>, bounds: &[(usize, u32)]) -> bool {
    match b {
        BoolExpr::Const(_) | BoolExpr::Bit(_) | BoolExpr::FieldEq { .. } | BoolExpr::FieldNe { .. } | BoolExpr::FieldZero { .. } | BoolExpr::PopRule { .. } => true,
        BoolExpr::Not(x) => bool_infallible(x, bounds),
        BoolExpr::And(xs) | BoolExpr::Or(xs) => xs.iter().all(|x| bool_infallible(x, bounds)),
        BoolExpr::Imp(a, b) | BoolExpr::Eqv(a, b) | BoolExpr::BoolEq(a, b) => bool_infallible(a, bounds) && bool_infallible(b, bounds),
        BoolExpr::If(c, t, e) => bool_infallible(c, bounds) && bool_infallible(t, bounds) && bool_infallible(e, bounds),
        BoolExpr::IntCmp { a, b, .. } => int_infallible(a, bounds) && int_infallible(b, bounds),
        BoolExpr::IntInRange { e, .. } | BoolExpr::IntInBitMask { e, .. } | BoolExpr::IntInList { e, .. } => int_infallible(e, bounds),
        BoolExpr::EnumEq(a, b) => enum_infallible(a, bounds) && enum_infallible(b, bounds),
        BoolExpr::EnumInMask { e, .. } => enum_infallible(e, bounds),
        BoolExpr::QuantIdx { count, slot, body, .. } => {
            let mut nb = bounds.to_vec();
            nb.push((*slot, *count));
            bool_infallible(body, &nb)
        }
        _ => false,
    }
}

fn specialize_enum_slot<W: PackedWord>(e: &EnumExpr<W>, slot: usize, val: u32) -> Option<EnumExpr<W>> {
    Some(match e {
        EnumExpr::Const(c) => EnumExpr::Const(*c),
        EnumExpr::Bail => EnumExpr::Bail,
        EnumExpr::Local(s) if *s == slot => EnumExpr::Const(val),
        EnumExpr::Local(s) => EnumExpr::Local(*s),
        EnumExpr::Field { shift, mask } => EnumExpr::Field { shift: *shift, mask: *mask },
        EnumExpr::FcnIndexEnum { var_shift, dom_len, entry_bits, key } => {
            let k2 = specialize_enum_slot(key, slot, val)?;
            if let EnumExpr::Const(idx) = k2 {
                if (idx as usize) >= *dom_len {
                    return Some(EnumExpr::Bail);
                }
                let eshift = ((*dom_len - 1 - idx as usize) as u32) * *entry_bits;
                return Some(EnumExpr::Field { shift: *var_shift + eshift, mask: mask64(*entry_bits) });
            }
            EnumExpr::FcnIndexEnum { var_shift: *var_shift, dom_len: *dom_len, entry_bits: *entry_bits, key: Box::new(k2) }
        }
        EnumExpr::If(c, t, e) => EnumExpr::If(
            Box::new(specialize_bool_slot(c, slot, val)?),
            Box::new(specialize_enum_slot(t, slot, val)?),
            Box::new(specialize_enum_slot(e, slot, val)?),
        ),
        _ => return None,
    })
}

fn specialize_bool_slot<W: PackedWord>(b: &BoolExpr<W>, slot: usize, val: u32) -> Option<BoolExpr<W>> {
    Some(match b {
        BoolExpr::Const(v) => BoolExpr::Const(*v),
        BoolExpr::Bail => BoolExpr::Bail,
        BoolExpr::Bit(p) => BoolExpr::Bit(*p),
        BoolExpr::FieldEq { shift, mask, target } => BoolExpr::FieldEq { shift: *shift, mask: *mask, target: *target },
        BoolExpr::FieldNe { shift, mask, target } => BoolExpr::FieldNe { shift: *shift, mask: *mask, target: *target },
        BoolExpr::FieldZero { shift, mask } => BoolExpr::FieldZero { shift: *shift, mask: *mask },
        BoolExpr::PopRule { self_bit, nbr_mask, alive_lut, dead_lut } => BoolExpr::PopRule { self_bit: *self_bit, nbr_mask: *nbr_mask, alive_lut: *alive_lut, dead_lut: *dead_lut },
        BoolExpr::Not(x) => simplify_not_bool(specialize_bool_slot(x, slot, val)?),
        BoolExpr::And(xs) => BoolExpr::And(xs.iter().map(|x| specialize_bool_slot(x, slot, val)).collect::<Option<Vec<_>>>()?),
        BoolExpr::Or(xs) => BoolExpr::Or(xs.iter().map(|x| specialize_bool_slot(x, slot, val)).collect::<Option<Vec<_>>>()?),
        BoolExpr::Imp(a, b) => BoolExpr::Imp(Box::new(specialize_bool_slot(a, slot, val)?), Box::new(specialize_bool_slot(b, slot, val)?)),
        BoolExpr::Eqv(a, b) => BoolExpr::Eqv(Box::new(specialize_bool_slot(a, slot, val)?), Box::new(specialize_bool_slot(b, slot, val)?)),
        BoolExpr::BoolEq(a, b) => BoolExpr::BoolEq(Box::new(specialize_bool_slot(a, slot, val)?), Box::new(specialize_bool_slot(b, slot, val)?)),
        BoolExpr::If(c, t, e) => BoolExpr::If(
            Box::new(specialize_bool_slot(c, slot, val)?),
            Box::new(specialize_bool_slot(t, slot, val)?),
            Box::new(specialize_bool_slot(e, slot, val)?),
        ),
        BoolExpr::EnumEq(a, b) => {
            let a2 = specialize_enum_slot(a, slot, val)?;
            let b2 = specialize_enum_slot(b, slot, val)?;
            match (a2, b2) {
                (EnumExpr::Field { shift, mask }, EnumExpr::Const(c))
                | (EnumExpr::Const(c), EnumExpr::Field { shift, mask }) => {
                    BoolExpr::FieldEq { shift, mask, target: c as u64 }
                }
                (a2, b2) => BoolExpr::EnumEq(Box::new(a2), Box::new(b2)),
            }
        }
        BoolExpr::EnumInMask { e, mask } => BoolExpr::EnumInMask { e: Box::new(specialize_enum_slot(e, slot, val)?), mask: *mask },
        _ => return None,
    })
}

/// General, 100%-sound Quantifier LICM + small-domain specialization pass:
/// Hoists loop-invariant guards out of non-empty universal quantifiers and unrolls
/// small single-slot `QuantIdx` (`count <= 8`) into direct `FieldEq`/`FieldNe` bit tests.
fn optimize_quant<W: PackedWord>(expr: BoolExpr<W>, bounds: &[(usize, u32)]) -> BoolExpr<W> {
    match expr {
        BoolExpr::QuantIdx { forall, count, slot, body } => {
            if count == 0 {
                return BoolExpr::Const(forall);
            }
            let mut nb = bounds.to_vec();
            nb.push((slot, count));
            let body = optimize_quant(*body, &nb);
            let slot_bit = 1u32 << slot;

            // LICM on non-empty `\A`
            if forall {
                match body {
                    BoolExpr::Not(inner) if matches!(inner.as_ref(), BoolExpr::And(xs) if xs.len() == 2) => {
                        let BoolExpr::And(mut xs) = *inner else { unreachable!() };
                        let b = xs.pop().unwrap();
                        let a = xs.pop().unwrap();
                        let a_uses = (bool_slot_mask(&a) & slot_bit) != 0;
                        let b_uses = (bool_slot_mask(&b) & slot_bit) != 0;
                        if !a_uses {
                            let inner_q = optimize_quant(
                                BoolExpr::QuantIdx { forall: true, count, slot, body: Box::new(simplify_not_bool(b)) },
                                bounds,
                            );
                            return BoolExpr::Imp(Box::new(a), Box::new(inner_q));
                        } else if !b_uses && bool_infallible(&a, &nb) && bool_infallible(&b, &nb) {
                            let inner_q = optimize_quant(
                                BoolExpr::QuantIdx { forall: true, count, slot, body: Box::new(simplify_not_bool(a)) },
                                bounds,
                            );
                            return BoolExpr::Imp(Box::new(b), Box::new(inner_q));
                        }
                        let restored = BoolExpr::Not(Box::new(BoolExpr::And(vec![a, b])));
                        return BoolExpr::QuantIdx { forall: true, count, slot, body: Box::new(restored) };
                    }
                    BoolExpr::Imp(a, b) => {
                        let a_uses = (bool_slot_mask(&a) & slot_bit) != 0;
                        let b_uses = (bool_slot_mask(&b) & slot_bit) != 0;
                        if !a_uses {
                            let inner_q = optimize_quant(
                                BoolExpr::QuantIdx { forall: true, count, slot, body: b },
                                bounds,
                            );
                            return BoolExpr::Imp(a, Box::new(inner_q));
                        } else if !b_uses && bool_infallible(&a, &nb) && bool_infallible(&b, &nb) {
                            let left_q = optimize_quant(
                                BoolExpr::QuantIdx { forall: false, count, slot, body: a },
                                bounds,
                            );
                            return BoolExpr::Imp(Box::new(left_q), b);
                        }
                        return BoolExpr::QuantIdx { forall: true, count, slot, body: Box::new(BoolExpr::Imp(a, b)) };
                    }
                    other => {
                        // Fall through to single-slot unrolling
                        if count <= 8 && (bool_slot_mask(&other) & !slot_bit) == 0 {
                            if let Some(parts) = (0..count).map(|i| specialize_bool_slot(&other, slot, i)).collect::<Option<Vec<_>>>() {
                                return if forall { BoolExpr::And(parts) } else { BoolExpr::Or(parts) };
                            }
                        }
                        return BoolExpr::QuantIdx { forall: true, count, slot, body: Box::new(other) };
                    }
                }
            }

            // Small single-slot existential unrolling
            if count <= 8 && (bool_slot_mask(&body) & !slot_bit) == 0 {
                if let Some(parts) = (0..count).map(|i| specialize_bool_slot(&body, slot, i)).collect::<Option<Vec<_>>>() {
                    return BoolExpr::Or(parts);
                }
            }
            BoolExpr::QuantIdx { forall, count, slot, body: Box::new(body) }
        }
        other => other,
    }
}

// ============================================================================
// 10. Packed State Graph & Bit-Packed Liveness Evaluation (`PackedGraph`)
// ============================================================================

enum PackedWords {
    U64(Vec<u64>),
    U128(Vec<u128>),
}

pub struct PackedGraph {
    layout: StateLayout,
    words: PackedWords,
    all_vars_mask: u128,
}

impl PackedGraph {
    #[inline]
    pub fn len(&self) -> usize {
        match &self.words {
            PackedWords::U64(v) => v.len(),
            PackedWords::U128(v) => v.len(),
        }
    }

    pub fn decode(&self, idx: usize) -> StateRef {
        match &self.words {
            PackedWords::U64(v) => self.layout.decode_state(v[idx]),
            PackedWords::U128(v) => self.layout.decode_state(v[idx]),
        }
    }

    pub fn compile_live_pred(&self, model: &Model, e: N, ctx: &C) -> Option<BpLivePred> {
        if impure(e, &mut HashSet::new()) {
            return None;
        }
        let mut layout = self.layout.clone();
        match &self.words {
            PackedWords::U64(_) => {
                let mut comp = BpComp::<u64>::new(model, &mut layout);
                let sc = comp.root_scope(ctx)?;
                Some(BpLivePred(BpLivePredK::U64(comp.compile_bool(e, &sc)?)))
            }
            PackedWords::U128(_) => {
                let mut comp = BpComp::<u128>::new(model, &mut layout);
                let sc = comp.root_scope(ctx)?;
                Some(BpLivePred(BpLivePredK::U128(comp.compile_bool(e, &sc)?)))
            }
        }
    }

    fn compile_v_mask<W: PackedWord>(comp: &BpComp<W>, v: N) -> Option<W> {
        let mut idxs = Vec::new();
        if !comp.unchanged_vars(v, &mut idxs, 0) {
            return None;
        }
        let mut mask = W::ZERO;
        for vi in idxs {
            let info = &comp.layout.vars[vi];
            mask = mask.bitor(word_mask::<W>(info.bits).shl(info.shift));
        }
        Some(mask)
    }

    pub fn compile_live_enabled(&self, model: &Model, act: N, v: N, ctx: &C) -> Option<BpLiveEnabled> {
        if impure(act, &mut HashSet::new()) || impure(v, &mut HashSet::new()) {
            return None;
        }
        let mut layout = self.layout.clone();
        match &self.words {
            PackedWords::U64(_) => {
                let mut comp = BpComp::<u64>::new(model, &mut layout);
                let sc = comp.root_scope(ctx)?;
                let v_mask = Self::compile_v_mask(&comp, v)?;
                let compiled = comp.compile_action(act, &sc)?;
                let compiled = comp.finalize_action(compiled);
                Some(BpLiveEnabled(BpLiveEnabledK::U64 { act: compiled, v_mask, all_vars_mask: self.all_vars_mask }))
            }
            PackedWords::U128(_) => {
                let mut comp = BpComp::<u128>::new(model, &mut layout);
                let sc = comp.root_scope(ctx)?;
                let v_mask = Self::compile_v_mask(&comp, v)?;
                let compiled = comp.compile_action(act, &sc)?;
                let compiled = comp.finalize_action(compiled);
                Some(BpLiveEnabled(BpLiveEnabledK::U128 { act: compiled, v_mask, all_vars_mask: self.all_vars_mask }))
            }
        }
    }

    pub fn compile_live_angle(&self, model: &Model, act: N, v: N, ctx: &C) -> Option<BpLiveAngle> {
        if impure(act, &mut HashSet::new()) || impure(v, &mut HashSet::new()) {
            return None;
        }
        let mut layout = self.layout.clone();
        match &self.words {
            PackedWords::U64(_) => {
                let mut comp = BpComp::<u64>::new(model, &mut layout);
                let sc = comp.root_scope(ctx)?;
                let v_mask = Self::compile_v_mask(&comp, v)?;
                let compiled = comp.compile_action(act, &sc)?;
                let compiled = comp.finalize_action(compiled);
                Some(BpLiveAngle(BpLiveAngleK::U64 { act: compiled, v_mask, all_vars_mask: self.all_vars_mask }))
            }
            PackedWords::U128(_) => {
                let mut comp = BpComp::<u128>::new(model, &mut layout);
                let sc = comp.root_scope(ctx)?;
                let v_mask = Self::compile_v_mask(&comp, v)?;
                let compiled = comp.compile_action(act, &sc)?;
                let compiled = comp.finalize_action(compiled);
                Some(BpLiveAngle(BpLiveAngleK::U128 { act: compiled, v_mask, all_vars_mask: self.all_vars_mask }))
            }
        }
    }
}

pub struct BpLivePred(BpLivePredK);
enum BpLivePredK {
    U64(BoolExpr<u64>),
    U128(BoolExpr<u128>),
}

impl BpLivePred {
    #[inline]
    pub fn eval(&self, pg: &PackedGraph, sid: usize) -> Option<bool> {
        let mut locals = [0u64; 16];
        match (&self.0, &pg.words) {
            (BpLivePredK::U64(e), PackedWords::U64(ws)) => e.eval(ws[sid], &mut locals).ok(),
            (BpLivePredK::U128(e), PackedWords::U128(ws)) => e.eval(ws[sid], &mut locals).ok(),
            _ => None,
        }
    }
}

pub struct BpLiveEnabled(BpLiveEnabledK);
enum BpLiveEnabledK {
    U64 { act: BAction<u64>, v_mask: u64, all_vars_mask: u128 },
    U128 { act: BAction<u128>, v_mask: u128, all_vars_mask: u128 },
}

fn eval_enabled_word<W: PackedWord>(act: &BAction<W>, cur: W, v_mask: W, all_vars_mask: u128) -> Option<bool> {
    if let BAction::BitRule { guard_mask, guard_val, write_keep, write_set, .. } = act {
        if cur.bitand(*guard_mask) != *guard_val {
            return Some(false);
        }
        let nxt = cur.bitand(*write_keep).bitor(*write_set);
        return Some(nxt.bitxor(cur).bitand(v_mask) != W::ZERO);
    }
    let mut locals = [0u64; 16];
    let mut found = false;
    let res = act.exec_root(cur, all_vars_mask, &mut locals, &mut |nxt| {
        if nxt.bitxor(cur).bitand(v_mask) != W::ZERO {
            found = true;
            return Err(Bail);
        }
        Ok(())
    });
    if found {
        Some(true)
    } else if res.is_ok() {
        Some(false)
    } else {
        None
    }
}

impl BpLiveEnabled {
    #[inline]
    pub fn eval(&self, pg: &PackedGraph, sid: usize) -> Option<bool> {
        match (&self.0, &pg.words) {
            (BpLiveEnabledK::U64 { act, v_mask, all_vars_mask }, PackedWords::U64(ws)) => {
                eval_enabled_word(act, ws[sid], *v_mask, *all_vars_mask)
            }
            (BpLiveEnabledK::U128 { act, v_mask, all_vars_mask }, PackedWords::U128(ws)) => {
                eval_enabled_word(act, ws[sid], *v_mask, *all_vars_mask)
            }
            _ => None,
        }
    }
}

pub struct BpLiveAngle(BpLiveAngleK);
enum BpLiveAngleK {
    U64 { act: BAction<u64>, v_mask: u64, all_vars_mask: u128 },
    U128 { act: BAction<u128>, v_mask: u128, all_vars_mask: u128 },
}

fn eval_angle_word<W: PackedWord>(act: &BAction<W>, cur: W, target: W, v_mask: W, all_vars_mask: u128) -> Option<bool> {
    if let BAction::BitRule { guard_mask, guard_val, write_keep, write_set, .. } = act {
        if cur.bitand(*guard_mask) != *guard_val {
            return Some(false);
        }
        let nxt = cur.bitand(*write_keep).bitor(*write_set);
        return Some(nxt == target && target.bitxor(cur).bitand(v_mask) != W::ZERO);
    }
    let mut locals = [0u64; 16];
    let mut matched = false;
    let res = act.exec_root(cur, all_vars_mask, &mut locals, &mut |cand| {
        if cand == target {
            matched = true;
            return Err(Bail);
        }
        Ok(())
    });
    if matched {
        Some(target.bitxor(cur).bitand(v_mask) != W::ZERO)
    } else if res.is_ok() {
        Some(false)
    } else {
        None
    }
}

impl BpLiveAngle {
    #[inline]
    pub fn eval(&self, pg: &PackedGraph, sid: usize, tid: usize) -> Option<bool> {
        match (&self.0, &pg.words) {
            (BpLiveAngleK::U64 { act, v_mask, all_vars_mask }, PackedWords::U64(ws)) => {
                eval_angle_word(act, ws[sid], ws[tid], *v_mask, *all_vars_mask)
            }
            (BpLiveAngleK::U128 { act, v_mask, all_vars_mask }, PackedWords::U128(ws)) => {
                eval_angle_word(act, ws[sid], ws[tid], *v_mask, *all_vars_mask)
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::cli::run_cli;
    use crate::host::{Host, HostRef};
    use std::cell::RefCell;
    use std::collections::HashMap;
    use std::rc::Rc;

    struct MemHost {
        files: HashMap<String, Vec<u8>>,
        out: RefCell<String>,
    }

    impl MemHost {
        fn new(name: &str, tla: &str, cfg: &str) -> Rc<Self> {
            let mut files = HashMap::new();
            files.insert(format!("/{name}.tla"), tla.as_bytes().to_vec());
            files.insert(format!("/{name}.cfg"), cfg.as_bytes().to_vec());
            Rc::new(Self { files, out: RefCell::new(String::new()) })
        }
    }

    impl Host for MemHost {
        fn read_file(&self, path: &str) -> Result<Vec<u8>, String> {
            self.files.get(path).cloned().ok_or_else(|| format!("missing {path}"))
        }
        fn write_file(&self, _: &str, _: &[u8]) -> Result<(), String> {
            Err("ro".into())
        }
        fn append_file(&self, _: &str, _: &[u8]) -> Result<(), String> {
            Err("ro".into())
        }
        fn exists(&self, path: &str) -> bool {
            self.files.contains_key(path)
        }
        fn env(&self) -> Vec<(String, String)> {
            vec![]
        }
        fn exec(&self, _: &[String], _: Option<&[(String, String)]>) -> Result<(i32, String, String), String> {
            Err("no exec".into())
        }
        fn print(&self, s: &str) {
            self.out.borrow_mut().push_str(s);
        }
        fn now_ms(&self) -> f64 {
            0.0
        }
    }

    fn run_spec(name: &str, tla: &str, cfg: &str) -> (i32, String) {
        let host = MemHost::new(name, tla, cfg);
        let href: HostRef = host.clone();
        let argv = vec![
            "-workers".to_string(),
            "1".to_string(),
            "-config".to_string(),
            format!("/{name}.cfg"),
            format!("/{name}.tla"),
        ];
        let rc = run_cli(&argv, href, &[]);
        let txt = host.out.borrow().clone();
        (rc, txt)
    }

    fn summary_line(out: &str) -> Option<String> {
        out.lines()
            .find(|l| l.contains("states generated") && l.contains("distinct states found"))
            .map(|s| s.to_string())
    }

    fn assert_parity(name: &str, tla: &str, cfg: &str, expected_rc: i32) {
        std::env::remove_var("EVERYSTATE_BITPACK");
        let (rc_bp, out_bp) = run_spec(name, tla, cfg);
        std::env::set_var("EVERYSTATE_BITPACK", "off");
        let (rc_off, out_off) = run_spec(name, tla, cfg);
        std::env::remove_var("EVERYSTATE_BITPACK");
        assert_eq!(rc_bp, expected_rc, "{name}: unexpected rc_bp={rc_bp}\n{out_bp}");
        assert_eq!(rc_bp, rc_off, "{name}: rc mismatch bp={rc_bp} off={rc_off}\nbp:\n{out_bp}\noff:\n{out_off}");
        assert_eq!(
            summary_line(&out_bp),
            summary_line(&out_off),
            "{name}: stats mismatch\nbp:\n{out_bp}\noff:\n{out_off}"
        );
    }

    #[test]
    fn bitpack_init_guard_and_edge_case_soundness() {
        let _guard = crate::ENV_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let _env = crate::EnvRestore::capture(&["EVERYSTATE_EVAL", "EVERYSTATE_BITPACK", "FASTTLC_STRICT_SANY"]);
        std::env::remove_var("EVERYSTATE_EVAL");
        std::env::remove_var("FASTTLC_STRICT_SANY");
        // 1. Unassigned Fcn read before Init assignment
        assert_parity(
            "ProbeInitGuardFcn",
            "---- MODULE ProbeInitGuardFcn ----\nEXTENDS Integers\nVARIABLE f\nTypeOK == f \\in [1..2 -> 0..1]\nInit == (f[1] = 0) /\\ (f \\in [1..2 -> 0..1])\nNext == UNCHANGED f\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
            75,
        );
        // 2. Unassigned scalar read via reversed equality `0 = x`
        assert_parity(
            "ProbeInitGuardZero",
            "---- MODULE ProbeInitGuardZero ----\nEXTENDS Integers\nVARIABLE x\nTypeOK == x \\in 0..1\nInit == (0 = x) /\\ (x = 1)\nNext == UNCHANGED x\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
            75,
        );
        // 3. Unassigned scalar read inside membership LHS `(x + 0) \in {0}`
        assert_parity(
            "ProbeInitInGuard",
            "---- MODULE ProbeInitInGuard ----\nEXTENDS Integers\nVARIABLE x\nTypeOK == x \\in 0..1\nInit == ((x + 0) \\in {0}) /\\ (x = 1)\nNext == UNCHANGED x\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
            75,
        );
        // 4. Unassigned 0-bit singleton variable read after another variable is assigned
        assert_parity(
            "ProbeZeroBitVar",
            "---- MODULE ProbeZeroBitVar ----\nEXTENDS Integers\nVARIABLES a, b\nTypeOK == a \\in {5} /\\ b \\in 0..1\nInit == (b = 1) /\\ (5 = a) /\\ (a \\in {5})\nNext == UNCHANGED <<a, b>>\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
            75,
        );
        // 5. Variable assigned on only one branch of Or before guard
        assert_parity(
            "ProbeInitOrPartial",
            "---- MODULE ProbeInitOrPartial ----\nEXTENDS Integers\nVARIABLES x, y\nTypeOK == x \\in 0..1 /\\ y \\in 0..1\nInit == ((x = 1 /\\ y = 1) \\/ (x = 0)) /\\ (0 = y) /\\ (y \\in 0..1)\nNext == UNCHANGED <<x, y>>\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
            75,
        );
        // 6. Valid guard AFTER variable is assigned
        assert_parity(
            "ProbeInitPostAssignGuard",
            "---- MODULE ProbeInitPostAssignGuard ----\nEXTENDS Integers\nVARIABLE f\nTypeOK == f \\in [1..2 -> 0..1]\nInit == (f \\in [1..2 -> 0..1]) /\\ (f[1] = 0)\nNext == UNCHANGED f\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
            0,
        );
        // 7. Reversed empty integer interval `10..(-5)` must not wrap u64
        assert_parity(
            "ProbeEmptyInterval",
            "---- MODULE ProbeEmptyInterval ----\nEXTENDS Integers\nVARIABLE x\nTypeOK == x \\in 0..10\nInit == x \\in 10..(-5)\nNext == x' \\in 10..(-5)\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
            0,
        );
        // 8. Valid 0-bit singleton variable + invariant
        assert_parity(
            "ProbeZeroBitValid",
            "---- MODULE ProbeZeroBitValid ----\nEXTENDS Integers\nVARIABLES a, b\nTypeOK == a \\in {5} /\\ b \\in 0..1\nInit == a = 5 /\\ b = 0\nNext == a' = 5 /\\ b' = 1 - b\nInv == a = 5\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n",
            0,
        );
        // 9. Error inside `\in BOOLEAN` must not be dropped by domain-tautology folding
        assert_parity(
            "ProbeErrInDomain",
            "---- MODULE ProbeErrInDomain ----\nEXTENDS Integers\nVARIABLE x\nTypeOK == x \\in 0..2\nInit == x = 0\nNext == IF x < 2 THEN x' = x + 1 ELSE UNCHANGED x\nInv == (x < 2) \\/ ((1 \\div 0 = 1) \\in BOOLEAN)\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n",
            76,
        );
        // 10. Speculative TypeOK hint when `.cfg` omits `TypeOK` (reachability check)
        assert_parity(
            "ProbeSpeculativeTypeOkValid",
            "---- MODULE ProbeSpeculativeTypeOkValid ----\nEXTENDS Integers\nVARIABLES x, f\nTypeOK == x \\in 0..3 /\\ f \\in [1..2 -> {\"a\", \"b\"}]\nInit == x = 0 /\\ f = [i \\in 1..2 |-> \"a\"]\nNext == IF x < 3 THEN x' = x + 1 /\\ f' = [f EXCEPT ![1] = \"b\"] ELSE UNCHANGED <<x, f>>\n====\n",
            "INIT Init\nNEXT Next\n",
            0,
        );
        // 11. Speculative TypeOK overflow: `.cfg` omits `TypeOK` and `Next` exceeds TypeOK -> MUST bail cleanly and match TLC!
        assert_parity(
            "ProbeSpeculativeTypeOkOverflow",
            "---- MODULE ProbeSpeculativeTypeOkOverflow ----\nEXTENDS Integers\nVARIABLE x\nTypeOK == x \\in 0..3\nInit == x = 0\nNext == IF x < 5 THEN x' = x + 1 ELSE UNCHANGED x\n====\n",
            "INIT Init\nNEXT Next\n",
            0,
        );
        // 12. Sequence element domain via `\A i \in 1..Len(q) : q[i] \in S`
        assert_parity(
            "ProbeForallSeqDom",
            "---- MODULE ProbeForallSeqDom ----\nEXTENDS Integers, Sequences\nVARIABLE q\nTypeOK == Len(q) <= 3 /\\ \\A i \\in 1..Len(q) : q[i] \\in {\"a\", \"b\"}\nInit == q = <<>>\nNext == (Len(q) < 3 /\\ \\E x \\in {\"a\", \"b\"} : q' = Append(q, x)) \\/ (q # <<>> /\\ q' = Tail(q))\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
            0,
        );
        // 13. Sequence element overflow with unchecked TypeOK -> MUST bail cleanly and match TLC!
        assert_parity(
            "ProbeForallSeqOverflow",
            "---- MODULE ProbeForallSeqOverflow ----\nEXTENDS Integers, Sequences\nVARIABLE q\nTypeOK == Len(q) <= 2 /\\ \\A i \\in 1..Len(q) : q[i] \\in 0..1\nInit == q = <<>>\nNext == IF Len(q) < 3 THEN q' = Append(q, Len(q)) ELSE UNCHANGED q\n====\n",
            "INIT Init\nNEXT Next\n",
            0,
        );
    }
}
