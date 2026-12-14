//! Trace conformance: is a recorded run of the real system a behaviour of the specification?
//!
//! `everystate conform -trace run.jsonl Spec.tla` reads observations (one JSON object per line, or one
//! JSON array of them) and tracks the set of all spec states that are consistent with the observations
//! so far: the initial states matching the first observation, then, for every further observation, the
//! `Next`-successors of the current set that match it. The trace conforms when the set is not empty at
//! the end. Observations may leave variables out (they are then unconstrained), and may name the action
//! that happened.
//!
//! An observation is `{"action": "Handle", "params": [..], "state": {"var": value, ..}}`; every key is
//! optional and other keys (timestamps, messages) are ignored. JSON values are matched against the
//! candidate state's actual TLA+ value (see `matches`), never converted on a guess.
use crate::checker::{CheckOptions, Checker};
use crate::cli::{action_label, basename, dirname, file_resolver, path_join, path_resolve, setup_error_json, state_text};
use crate::eval::StateRef;
use crate::host::HostRef;
use crate::intern::*;
use crate::model::*;
use crate::value::*;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// Exit status when the trace is not a behaviour of the spec.
pub const EXIT_MISMATCH: i32 = 20;
/// Exit status when the trace file cannot be read or is malformed.
pub const EXIT_TRACE_ERROR: i32 = 21;
/// Exit status when too many spec states are consistent with the trace to continue (see `-limit`).
pub const EXIT_LIMIT: i32 = 22;

// ---------------------------------------------------------------------------------------------
// JSON
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    /// A number with an integral value that fits in 64 bits.
    Int(i64),
    /// Any other RFC-8259 number, retaining the exact validated JSON lexeme (matches no TLA+ value).
    Num(String),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

impl Json {
    pub fn write(&self, o: &mut String) {
        match self {
            Json::Null => o.push_str("null"),
            Json::Bool(b) => o.push_str(if *b { "true" } else { "false" }),
            Json::Int(i) => o.push_str(&i.to_string()),
            Json::Num(raw) => o.push_str(raw),
            Json::Str(s) => json_str(s, o),
            Json::Arr(a) => {
                o.push('[');
                for (i, x) in a.iter().enumerate() {
                    if i > 0 {
                        o.push(',');
                    }
                    x.write(o);
                }
                o.push(']');
            }
            Json::Obj(a) => {
                o.push('{');
                for (i, (k, x)) in a.iter().enumerate() {
                    if i > 0 {
                        o.push(',');
                    }
                    json_str(k, o);
                    o.push(':');
                    x.write(o);
                }
                o.push('}');
            }
        }
    }
    pub fn text(&self) -> String {
        let mut o = String::new();
        self.write(&mut o);
        o
    }
    fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Obj(a) => a.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
}

fn json_str(s: &str, o: &mut String) {
    o.push('"');
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o.push('"');
}

/// Parses 4 ASCII hex digits starting at `*pos` and advances `*pos` by 4.
fn parse_hex4(b: &[u8], pos: &mut usize) -> Result<u32, &'static str> {
    if *pos + 4 > b.len() {
        return Err("invalid \\u escape in a JSON string");
    }
    let slice = &b[*pos..*pos + 4];
    let mut val: u32 = 0;
    for &byte in slice {
        let d = match byte {
            b'0'..=b'9' => (byte - b'0') as u32,
            b'a'..=b'f' => (byte - b'a' + 10) as u32,
            b'A'..=b'F' => (byte - b'A' + 10) as u32,
            _ => return Err("invalid \\u escape in a JSON string"),
        };
        val = (val << 4) | d;
    }
    *pos += 4;
    Ok(val)
}

/// Strict RFC-8259 JSON string decoder shared by `conform` and `stdlib::Json`.
///
/// Expects `*pos` to point at the opening `"` byte and advances `*pos` past the closing `"`.
/// Properly combines UTF-16 high+low surrogate pairs, rejects lone high or low surrogates
/// (never swallowing characters after an unpaired high surrogate), and rejects all unescaped
/// control characters `0x00..=0x1F`.
pub(crate) fn decode_json_string(b: &[u8], pos: &mut usize) -> Result<String, &'static str> {
    if b.get(*pos) != Some(&b'"') {
        return Err("expected opening '\"' for JSON string");
    }
    *pos += 1;
    let mut out: Vec<u8> = Vec::new();
    loop {
        let c = match b.get(*pos).copied() {
            Some(c) => c,
            None => return Err("unterminated JSON string"),
        };
        *pos += 1;
        match c {
            b'"' => break,
            0x00..=0x1F => {
                if c == b'\n' {
                    return Err("unterminated JSON string");
                }
                return Err("unescaped control character in a JSON string");
            }
            b'\\' => {
                let e = match b.get(*pos).copied() {
                    Some(e) => e,
                    None => return Err("unterminated JSON string"),
                };
                *pos += 1;
                let ch = match e {
                    b'"' => '"',
                    b'\\' => '\\',
                    b'/' => '/',
                    b'b' => '\x08',
                    b'f' => '\x0c',
                    b'n' => '\n',
                    b'r' => '\r',
                    b't' => '\t',
                    b'u' => {
                        let hi = parse_hex4(b, pos)?;
                        if (0xD800..=0xDBFF).contains(&hi) {
                            if !b[*pos..].starts_with(b"\\u") {
                                return Err("unpaired high surrogate in a JSON string");
                            }
                            *pos += 2;
                            let lo = parse_hex4(b, pos)?;
                            if !(0xDC00..=0xDFFF).contains(&lo) {
                                return Err("unpaired high surrogate in a JSON string");
                            }
                            let cp = 0x10000 + ((hi - 0xD800) << 10) + (lo - 0xDC00);
                            char::from_u32(cp).ok_or("invalid Unicode scalar in a JSON string")?
                        } else if (0xDC00..=0xDFFF).contains(&hi) {
                            return Err("unpaired low surrogate in a JSON string");
                        } else {
                            char::from_u32(hi).ok_or("invalid Unicode scalar in a JSON string")?
                        }
                    }
                    _ => return Err("invalid escape in a JSON string"),
                };
                let mut buf = [0u8; 4];
                out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
            }
            c => out.push(c),
        }
    }
    String::from_utf8(out).map_err(|_| "invalid UTF-8 in a JSON string")
}

/// A syntactically validated RFC-8259 JSON number decomposed into exact decimal components.
pub(crate) struct ScannedJsonNumber<'a> {
    pub raw: &'a str,
    pub neg: bool,
    pub int_digits: &'a [u8],
    pub frac_digits: &'a [u8],
    pub exp_neg: bool,
    pub exp_digits: &'a [u8],
}

impl<'a> ScannedJsonNumber<'a> {
    #[inline]
    fn digit_at(&self, idx: usize) -> u8 {
        if idx < self.int_digits.len() {
            self.int_digits[idx] - b'0'
        } else {
            self.frac_digits[idx - self.int_digits.len()] - b'0'
        }
    }

    fn nonzero_bounds(&self) -> Option<(usize, usize)> {
        let total = self.int_digits.len() + self.frac_digits.len();
        let mut first = None;
        let mut last = 0usize;
        for idx in 0..total {
            if self.digit_at(idx) != 0 {
                if first.is_none() {
                    first = Some(idx);
                }
                last = idx;
            }
        }
        first.map(|f| (f, last))
    }

    /// Exact signed exponent if it fits in `i128`; `None` if it overflows `i128`.
    fn exp_i128(&self) -> Option<i128> {
        if self.exp_digits.is_empty() {
            return Some(0);
        }
        let mut acc: i128 = 0;
        for &c in self.exp_digits {
            let d = (c - b'0') as i128;
            if self.exp_neg {
                acc = acc.checked_mul(10)?.checked_sub(d)?;
            } else {
                acc = acc.checked_mul(10)?.checked_add(d)?;
            }
        }
        Some(acc)
    }

    /// Returns `Some(i)` iff the exact decimal value is an integer within `i64::MIN..=i64::MAX`.
    /// Never rounds through `f64`, so `1.00000000000000001` and `1e-400` return `None`.
    pub(crate) fn to_exact_i64(&self) -> Option<i64> {
        let Some((first_nz, last_nz)) = self.nonzero_bounds() else {
            return Some(0);
        };
        let exp = self.exp_i128()?;
        let p_last = (self.int_digits.len() as i128).checked_sub(1)?.checked_sub(last_nz as i128)?.checked_add(exp)?;
        if p_last < 0 {
            return None;
        }
        let sig_len = (last_nz - first_nz + 1) as i128;
        if sig_len.saturating_add(p_last) > 19 {
            return None;
        }
        let mut mag: u64 = 0;
        for idx in first_nz..=last_nz {
            mag = mag.checked_mul(10)?.checked_add(self.digit_at(idx) as u64)?;
        }
        for _ in 0..p_last {
            mag = mag.checked_mul(10)?;
        }
        if self.neg {
            let max_neg = (i64::MAX as u64) + 1;
            if mag <= max_neg {
                Some(0u64.wrapping_sub(mag) as i64)
            } else {
                None
            }
        } else if mag <= i64::MAX as u64 {
            Some(mag as i64)
        } else {
            None
        }
    }

    /// Exact Gson `LazilyParsedNumber.intValue()` (`BigDecimal.intValue()`):
    /// truncates any fractional digits toward zero without floating-point rounding,
    /// then takes the exact low 32 bits as a signed two's-complement `i32`.
    pub(crate) fn to_gson_i32(&self) -> i32 {
        let Some((first_nz, last_nz)) = self.nonzero_bounds() else {
            return 0;
        };
        let Some(exp) = self.exp_i128() else {
            // Huge negative exponent -> |x| < 1 -> truncates to 0.
            // Huge positive exponent (>= 32) -> multiple of 10^32 -> 0 mod 2^32.
            return 0;
        };
        let int_len = self.int_digits.len() as i128;
        let p_first = (int_len - 1 - (first_nz as i128)).saturating_add(exp);
        if p_first < 0 {
            return 0;
        }
        let cut = (int_len - 1).saturating_add(exp);
        let end_idx = cut.min(last_nz as i128) as usize;
        let zeros = cut.saturating_sub(end_idx as i128).max(0);
        if zeros >= 32 {
            return 0;
        }
        let mut rem: u32 = 0;
        for idx in first_nz..=end_idx {
            rem = rem.wrapping_mul(10).wrapping_add(self.digit_at(idx) as u32);
        }
        for _ in 0..zeros {
            rem = rem.wrapping_mul(10);
        }
        if self.neg {
            rem = rem.wrapping_neg();
        }
        rem as i32
    }
}

/// Strict RFC-8259 JSON number scanner shared by `conform` and `stdlib::Json`.
///
/// Grammar: `[ '-' ] ( '0' | [1-9][0-9]* ) [ '.' [0-9]+ ] [ [eE] [ '+' | '-' ] [0-9]+ ]`.
pub(crate) fn scan_json_number<'a>(b: &'a [u8], pos: &mut usize) -> Result<ScannedJsonNumber<'a>, &'static str> {
    let start = *pos;
    let neg = if b.get(*pos) == Some(&b'-') {
        *pos += 1;
        true
    } else {
        false
    };
    let int_start = *pos;
    match b.get(*pos).copied() {
        Some(b'0') => {
            *pos += 1;
            if matches!(b.get(*pos), Some(b'0'..=b'9')) {
                return Err("leading zero in a JSON number");
            }
        }
        Some(b'1'..=b'9') => {
            *pos += 1;
            while matches!(b.get(*pos), Some(b'0'..=b'9')) {
                *pos += 1;
            }
        }
        _ => return Err("invalid JSON number"),
    }
    let int_digits = &b[int_start..*pos];
    let frac_digits = if b.get(*pos) == Some(&b'.') {
        *pos += 1;
        let frac_start = *pos;
        if !matches!(b.get(*pos), Some(b'0'..=b'9')) {
            return Err("invalid JSON number");
        }
        while matches!(b.get(*pos), Some(b'0'..=b'9')) {
            *pos += 1;
        }
        &b[frac_start..*pos]
    } else {
        &b[*pos..*pos]
    };
    let (exp_neg, exp_digits) = if matches!(b.get(*pos), Some(b'e' | b'E')) {
        *pos += 1;
        let eneg = match b.get(*pos) {
            Some(b'-') => {
                *pos += 1;
                true
            }
            Some(b'+') => {
                *pos += 1;
                false
            }
            _ => false,
        };
        let exp_start = *pos;
        if !matches!(b.get(*pos), Some(b'0'..=b'9')) {
            return Err("invalid JSON number");
        }
        while matches!(b.get(*pos), Some(b'0'..=b'9')) {
            *pos += 1;
        }
        (eneg, &b[exp_start..*pos])
    } else {
        (false, &b[*pos..*pos])
    };
    let raw = std::str::from_utf8(&b[start..*pos]).map_err(|_| "invalid JSON number")?;
    Ok(ScannedJsonNumber { raw, neg, int_digits, frac_digits, exp_neg, exp_digits })
}

/// A JSON syntax error: message and 1-based line.
#[derive(Debug, Clone)]
pub struct JsonError {
    pub message: String,
    pub line: usize,
}

struct JsonParser<'a> {
    b: &'a [u8],
    pos: usize,
    line: usize,
}

impl<'a> JsonParser<'a> {
    fn new(text: &'a str, line: usize) -> Self {
        JsonParser { b: text.as_bytes(), pos: 0, line }
    }
    fn fail<T>(&self, message: &str) -> Result<T, JsonError> {
        Err(JsonError { message: message.to_string(), line: self.line })
    }
    fn ws(&mut self) {
        while self.pos < self.b.len() {
            match self.b[self.pos] {
                b'\n' => self.line += 1,
                b' ' | b'\t' | b'\r' => {}
                _ => break,
            }
            self.pos += 1;
        }
    }
    fn peek(&self) -> Option<u8> {
        self.b.get(self.pos).copied()
    }
    fn lit(&mut self, word: &str, v: Json) -> Result<Json, JsonError> {
        if self.b[self.pos..].starts_with(word.as_bytes()) {
            self.pos += word.len();
            Ok(v)
        } else {
            self.fail("invalid JSON value")
        }
    }
    fn value(&mut self, depth: u32) -> Result<Json, JsonError> {
        if depth > 256 {
            return self.fail("JSON is nested too deeply");
        }
        self.ws();
        match self.peek() {
            None => self.fail("unexpected end of JSON"),
            Some(b'n') => self.lit("null", Json::Null),
            Some(b't') => self.lit("true", Json::Bool(true)),
            Some(b'f') => self.lit("false", Json::Bool(false)),
            Some(b'"') => Ok(Json::Str(self.string()?)),
            Some(b'[') => {
                self.pos += 1;
                let mut items = vec![];
                self.ws();
                if self.peek() == Some(b']') {
                    self.pos += 1;
                    return Ok(Json::Arr(items));
                }
                loop {
                    items.push(self.value(depth + 1)?);
                    self.ws();
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b']') => {
                            self.pos += 1;
                            return Ok(Json::Arr(items));
                        }
                        _ => return self.fail("expected ',' or ']' in a JSON array"),
                    }
                }
            }
            Some(b'{') => {
                self.pos += 1;
                let mut items = vec![];
                let mut seen_keys: HashSet<String> = HashSet::new();
                self.ws();
                if self.peek() == Some(b'}') {
                    self.pos += 1;
                    return Ok(Json::Obj(items));
                }
                loop {
                    self.ws();
                    if self.peek() != Some(b'"') {
                        return self.fail("expected a string key in a JSON object");
                    }
                    let k = self.string()?;
                    if !seen_keys.insert(k.clone()) {
                        return self.fail(&format!("duplicate key {:?} in a JSON object", k));
                    }
                    self.ws();
                    if self.peek() != Some(b':') {
                        return self.fail("expected ':' after a JSON object key");
                    }
                    self.pos += 1;
                    let v = self.value(depth + 1)?;
                    items.push((k, v));
                    self.ws();
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b'}') => {
                            self.pos += 1;
                            return Ok(Json::Obj(items));
                        }
                        _ => return self.fail("expected ',' or '}' in a JSON object"),
                    }
                }
            }
            Some(c) if c == b'-' || c.is_ascii_digit() => self.number(),
            Some(_) => self.fail("invalid JSON value"),
        }
    }
    fn number(&mut self) -> Result<Json, JsonError> {
        let num = scan_json_number(self.b, &mut self.pos).map_err(|m| JsonError { message: m.to_string(), line: self.line })?;
        if let Some(i) = num.to_exact_i64() {
            return Ok(Json::Int(i));
        }
        Ok(Json::Num(num.raw.to_string()))
    }
    fn string(&mut self) -> Result<String, JsonError> {
        decode_json_string(self.b, &mut self.pos).map_err(|m| JsonError { message: m.to_string(), line: self.line })
    }
}

/// Parses one complete JSON document.
pub fn parse_json(text: &str) -> Result<Json, JsonError> {
    let mut p = JsonParser::new(text, 1);
    let v = p.value(0)?;
    p.ws();
    if p.pos < p.b.len() {
        return p.fail("unexpected text after the JSON value");
    }
    Ok(v)
}

/// Splits a trace into its entries with the line each starts on. A document whose first character is
/// `[` is one JSON array; anything else is JSON Lines (blank lines are skipped).
pub fn parse_trace_entries(text: &str) -> Result<Vec<(usize, Json)>, JsonError> {
    let text = text.strip_prefix('\u{feff}').unwrap_or(text);
    let mut out = vec![];
    if text.trim_start().starts_with('[') {
        let mut p = JsonParser::new(text, 1);
        p.ws();
        p.pos += 1;
        p.ws();
        if p.peek() == Some(b']') {
            p.pos += 1;
        } else {
            loop {
                p.ws();
                let line = p.line;
                out.push((line, p.value(1)?));
                p.ws();
                match p.peek() {
                    Some(b',') => p.pos += 1,
                    Some(b']') => {
                        p.pos += 1;
                        break;
                    }
                    _ => return p.fail("expected ',' or ']' in the trace array"),
                }
            }
        }
        p.ws();
        if p.pos < p.b.len() {
            return p.fail("unexpected text after the trace array");
        }
        return Ok(out);
    }
    for (i, l) in text.split('\n').enumerate() {
        if l.trim().is_empty() {
            continue;
        }
        let mut p = JsonParser::new(l, i + 1);
        let v = p.value(0)?;
        p.ws();
        if p.pos < p.b.len() {
            return p.fail("unexpected text after the JSON value (JSON Lines: one object per line)");
        }
        out.push((i + 1, v));
    }
    Ok(out)
}

// ---------------------------------------------------------------------------------------------
// Matching JSON against TLA+ values
// ---------------------------------------------------------------------------------------------

/// The JSON object key that stands for a function-domain element: a string, the name of a model value,
/// or the decimal form of an integer.
fn key_of(v: &Value) -> Option<String> {
    match v {
        Value::Str(s) | Value::Model(s) => Some(str_of(*s).to_string()),
        Value::Int(i) => Some(i.to_string()),
        _ => None,
    }
}

/// Key in a JSON object meaning "the record or function may have further keys".
pub const REST_KEY: &str = "...";

fn obj_match(o: &[(String, Json)], n: usize, key: &dyn Fn(usize) -> Option<String>, val: &dyn Fn(usize) -> Value) -> bool {
    let partial = o.iter().any(|(k, _)| k == REST_KEY);
    let entries = o.len() - o.iter().filter(|(k, _)| k == REST_KEY).count();
    if entries > n || (!partial && entries != n) {
        return false;
    }
    let mut used = vec![false; n];
    'entry: for (k, jv) in o {
        if k == REST_KEY {
            continue;
        }
        for i in 0..n {
            if !used[i] && key(i).as_deref() == Some(k.as_str()) && matches(jv, &val(i)) {
                used[i] = true;
                continue 'entry;
            }
        }
        return false;
    }
    true
}

/// Is there a one-to-one pairing of the JSON elements with the set's elements?
fn set_match(a: &[Json], elems: &[Value]) -> bool {
    let n = a.len();
    if n != elems.len() {
        return false;
    }
    // Greedy first: when every JSON element matches exactly one set element (the usual case) this is
    // already the answer.
    let mut owner: Vec<Option<usize>> = vec![None; n]; // set element -> JSON element
    let mut greedy = true;
    for (i, j) in a.iter().enumerate() {
        match (0..n).find(|&e| owner[e].is_none() && matches(j, &elems[e])) {
            Some(e) => owner[e] = Some(i),
            None => {
                greedy = false;
                break;
            }
        }
    }
    if greedy {
        return true;
    }
    // Ambiguous matches (a string that is both a string and a model value in the set, nested
    // collections): augmenting paths.
    let adj: Vec<Vec<usize>> = a.iter().map(|j| (0..n).filter(|&e| matches(j, &elems[e])).collect()).collect();
    let mut owner: Vec<Option<usize>> = vec![None; n];
    fn augment(i: usize, adj: &[Vec<usize>], owner: &mut [Option<usize>], seen: &mut [bool]) -> bool {
        for &e in &adj[i] {
            if seen[e] {
                continue;
            }
            seen[e] = true;
            if owner[e].is_none() || augment(owner[e].unwrap(), adj, owner, seen) {
                owner[e] = Some(i);
                return true;
            }
        }
        false
    }
    for i in 0..n {
        let mut seen = vec![false; n];
        if !augment(i, &adj, &mut owner, &mut seen) {
            return false;
        }
    }
    true
}

/// Does the JSON value denote the TLA+ value? The TLA+ value decides how the JSON is read:
///
/// | JSON | matches |
/// |---|---|
/// | `true` / `false` | the boolean |
/// | number | the integer of that value (`1.0` is 1; `1.5` matches nothing) |
/// | string | the string, or the model value of that name |
/// | array | a sequence / tuple (same length, element by element), or a set (same size, elements paired one to one in any order) |
/// | object | a record (same fields), or a function whose domain elements are strings, model values or integers written as keys; a sequence is a function with keys `"1"`, `"2"`, .. |
/// | `null` | nothing |
///
/// An object with the key `"..."` matches when the keys it does give match; other keys of the record or
/// function are unconstrained.
pub fn matches(j: &Json, v: &Value) -> bool {
    match (j, v) {
        (Json::Bool(a), Value::Bool(b)) => a == b,
        (Json::Int(a), Value::Int(b)) => a == b,
        (Json::Str(s), Value::Str(id)) | (Json::Str(s), Value::Model(id)) => &*str_of(*id) == s.as_str(),
        (Json::Arr(a), Value::Tuple(t)) => a.len() == t.len() && a.iter().zip(t.iter()).all(|(x, y)| matches(x, y)),
        (Json::Arr(a), Value::Set(s)) => {
            if !s.enumerable() || !matches!(s.size(), Ok(n) if n == a.len() as i64) {
                return false;
            }
            match s.elems() {
                Ok(e) => set_match(a, e),
                Err(_) => false,
            }
        }
        (Json::Obj(o), Value::Record(r)) => obj_match(o, r.names.len(), &|i| Some(str_of(r.names[i]).to_string()), &|i| r.vals[i].clone()),
        (Json::Obj(o), Value::Fcn(f)) => obj_match(o, f.dom.len(), &|i| key_of(&f.dom[i]), &|i| f.vals[i].clone()),
        (Json::Obj(o), Value::Tuple(t)) => obj_match(o, t.len(), &|i| Some((i + 1).to_string()), &|i| t[i].clone()),
        _ => false,
    }
}

/// The JSON a logger would write for a TLA+ value (sets as arrays, records and functions as objects,
/// model values as strings). `matches(&to_json(v), v)` holds for every value made of booleans, integers,
/// strings, model values, sequences, finite sets, records and functions keyed by scalars.
pub fn to_json(v: &Value) -> Json {
    match v {
        Value::Bool(b) => Json::Bool(*b),
        Value::Int(i) => Json::Int(*i),
        Value::Str(s) | Value::Model(s) => Json::Str(str_of(*s).to_string()),
        Value::Tuple(t) => Json::Arr(t.iter().map(to_json).collect()),
        Value::Record(r) => Json::Obj(r.names.iter().zip(r.vals.iter()).map(|(n, x)| (str_of(*n).to_string(), to_json(x))).collect()),
        Value::Fcn(f) => Json::Obj(f.dom.iter().zip(f.vals.iter()).map(|(d, x)| (key_of(d).unwrap_or_else(|| fmt(d)), to_json(x))).collect()),
        Value::Set(s) if s.enumerable() => match s.elems() {
            Ok(e) => Json::Arr(e.iter().map(to_json).collect()),
            Err(_) => Json::Str(fmt(v)),
        },
        _ => Json::Str(fmt(v)),
    }
}

// ---------------------------------------------------------------------------------------------
// Observations
// ---------------------------------------------------------------------------------------------

pub struct Observation {
    /// 1-based position among the observations.
    pub index: usize,
    /// 1-based line of the trace file it starts on.
    pub line: usize,
    pub action: Option<String>,
    pub params: Option<Json>,
    /// (variable index, observed value)
    pub state: Vec<(usize, Json)>,
}

impl Observation {
    fn json(&self, model: &Model) -> Json {
        let mut o = vec![];
        if let Some(a) = &self.action {
            o.push(("action".to_string(), Json::Str(a.clone())));
        }
        if let Some(p) = &self.params {
            o.push(("params".to_string(), p.clone()));
        }
        if !self.state.is_empty() || self.action.is_none() {
            o.push(("state".to_string(), Json::Obj(self.state.iter().map(|(i, j)| (model.vars[*i].name.to_string(), j.clone())).collect())));
        }
        Json::Obj(o)
    }
}

/// A problem with the trace itself (not with the system it records).
pub struct TraceError {
    pub message: String,
    pub line: Option<usize>,
}

fn names_list(mut names: Vec<String>) -> String {
    names.sort();
    names.dedup();
    names.join(", ")
}

/// Reads the observations of a trace. Entries without `action` and `state` are counted as ignored.
pub fn read_observations(model: &Model, text: &str) -> Result<(Vec<Observation>, usize), TraceError> {
    let entries = parse_trace_entries(text).map_err(|e| TraceError { message: format!("not valid JSON: {}", e.message), line: Some(e.line) })?;
    let mut out: Vec<Observation> = vec![];
    let mut ignored = 0;
    for (line, j) in entries {
        let bad = |message: String| TraceError { message, line: Some(line) };
        if !matches!(j, Json::Obj(_)) {
            return Err(bad("an observation must be a JSON object such as {\"action\": \"Send\", \"state\": {\"sent\": 1}}".into()));
        }
        let action = match j.get("action") {
            None | Some(Json::Null) => None,
            Some(Json::Str(s)) => Some(s.clone()),
            Some(_) => return Err(bad("\"action\" must be a string (the name of an action of the spec)".into())),
        };
        let st = match j.get("state") {
            None | Some(Json::Null) => None,
            Some(Json::Obj(o)) => Some(o),
            Some(_) => return Err(bad("\"state\" must be a JSON object mapping variable names to values".into())),
        };
        if action.is_none() && st.is_none() {
            ignored += 1;
            continue;
        }
        let mut state: Vec<(usize, Json)> = vec![];
        for (k, v) in st.map(|o| &o[..]).unwrap_or(&[]) {
            let idx = match model.vars.iter().position(|d| &*name_str(d.name) == k.as_str()) {
                Some(i) => i,
                None => {
                    return Err(bad(format!(
                        "\"{}\" is not a variable of {}. Its variables are: {}.",
                        k,
                        model.root_name,
                        names_list(model.vars.iter().map(|d| d.name.to_string()).collect())
                    )))
                }
            };
            if state.iter().any(|(i, _)| *i == idx) {
                return Err(bad(format!("variable \"{}\" is given twice in one observation", k)));
            }
            state.push((idx, v.clone()));
        }
        let params = match j.get("params") {
            None | Some(Json::Null) => None,
            Some(p @ (Json::Arr(_) | Json::Obj(_))) => Some(p.clone()),
            Some(_) => return Err(bad("\"params\" must be an array (in the order of the action's parameters) or an object (by parameter name)".into())),
        };
        if let Some(a) = &action {
            let named: Vec<&Action> = model.actions.iter().filter(|x| &x.name == a).collect();
            if named.is_empty() {
                return Err(bad(format!(
                    "\"{}\" is not an action of {}. Its actions are: {}.",
                    a,
                    model.root_name,
                    names_list(model.actions.iter().map(|x| x.name.clone()).collect())
                )));
            }
            if let Some(p) = &params {
                if named.iter().all(|x| x.param_vals.is_empty()) {
                    return Err(bad(format!(
                        "\"params\" cannot be checked for action {}: in the model it has no parameters with fixed values (it is not an operator with parameters, or its arguments depend on the state). Remove \"params\" and observe the affected variables instead.",
                        a
                    )));
                }
                if let Json::Obj(o) = p {
                    for (k, _) in o {
                        if !named.iter().any(|x| x.param_vals.iter().any(|(n, _)| n == k)) {
                            return Err(bad(format!(
                                "\"{}\" is not a parameter of action {}. Its parameters are: {}.",
                                k,
                                a,
                                named.iter().flat_map(|x| x.param_vals.iter().map(|(n, _)| n.clone())).collect::<Vec<_>>().join(", ")
                            )));
                        }
                    }
                }
            }
        } else if params.is_some() {
            return Err(bad("\"params\" needs an \"action\"".into()));
        }
        out.push(Observation { index: out.len() + 1, line, action, params, state });
    }
    Ok((out, ignored))
}

fn params_match(p: &Json, a: &Action) -> bool {
    match p {
        Json::Arr(items) => items.len() == a.param_vals.len() && items.iter().zip(a.param_vals.iter()).all(|(j, (_, v))| matches(j, v)),
        Json::Obj(o) => o.iter().all(|(k, j)| a.param_vals.iter().any(|(n, v)| n == k && matches(j, v))),
        _ => false,
    }
}

// ---------------------------------------------------------------------------------------------
// The check
// ---------------------------------------------------------------------------------------------

#[derive(Clone)]
pub struct ConformOptions {
    /// Up to this many unobserved steps may happen before each observation.
    pub hidden: u32,
    /// An observation without an action may also be matched by no step at all.
    pub stutter: bool,
    /// Maximum number of spec states tracked for one observation.
    pub limit: usize,
    /// Report one full-state behaviour that matches the trace.
    pub behavior: bool,
    /// Apply the CONSTRAINT / ACTION_CONSTRAINT bounds of the configuration.
    pub constraints: bool,
}
impl Default for ConformOptions {
    fn default() -> Self {
        ConformOptions { hidden: 0, stutter: false, limit: 100_000, behavior: false, constraints: true }
    }
}

const NONE: u32 = u32::MAX;
const ACT_INIT: i32 = -1;
const ACT_STUTTER: i32 = -2;

struct Node {
    state: StateRef,
    parent: u32,
    /// index into `model.actions`, or ACT_INIT / ACT_STUTTER
    action: i32,
    /// index of the observation this state was matched to (NONE: an unobserved state)
    obs: u32,
    /// First invariant violation along this node's history: `(invariant_name, line)`.
    violated: Option<(String, usize)>,
    /// Whether configuration invariants have been evaluated directly on this node's state.
    inv_checked: bool,
}

/// One state of a behaviour that matches the trace.
pub struct BehaviorStep {
    pub state: StateRef,
    /// index into `model.actions`, None for the initial state
    pub action: Option<usize>,
    pub stutter: bool,
    /// line of the observation matched by this state (None: an unobserved state)
    pub line: Option<usize>,
}

pub struct Differs {
    pub var: String,
    pub observed: Json,
    pub expected: Json,
}
/// A step the spec allows that is close to the observation.
pub struct Nearest {
    /// None: an initial state
    pub action: Option<String>,
    pub differs: Vec<Differs>,
}
/// A step the spec allows at the point of failure, with the observed variables after it.
pub struct Enabled {
    pub action: String,
    pub produces: Vec<(String, Json)>,
    /// The observed variables all match after this step (so only the action is different).
    pub matches_state: bool,
}

pub struct Report {
    /// "conforms" | "mismatch" | "invariant" | "limit" | "trace-error" | "assumption" | "error"
    pub status: &'static str,
    pub message: String,
    pub observations: usize,
    pub ignored: usize,
    /// Number of observations matched before the check stopped.
    pub matched: usize,
    /// Number of spec states consistent with the matched observations.
    pub candidates: usize,
    /// (index, line, the observation) of the observation that could not be matched or hit the limit
    pub failed: Option<(usize, usize, Json)>,
    /// (index, line, candidates) of the last matched observation
    pub last_matched: Option<(usize, usize, usize)>,
    /// The observed variables in the states before the failing step (at most 3)
    pub before: Vec<Vec<(String, Json)>>,
    pub nearest: Vec<Nearest>,
    pub enabled: Vec<Enabled>,
    pub enabled_more: usize,
    pub hints: Vec<String>,
    pub notes: Vec<String>,
    /// status "invariant": its name
    pub name: Option<String>,
    pub line: Option<usize>,
    pub behavior: Option<Vec<BehaviorStep>>,
}

impl Report {
    fn new(status: &'static str, message: String) -> Report {
        Report {
            status,
            message,
            observations: 0,
            ignored: 0,
            matched: 0,
            candidates: 0,
            failed: None,
            last_matched: None,
            before: vec![],
            nearest: vec![],
            enabled: vec![],
            enabled_more: 0,
            hints: vec![],
            notes: vec![],
            name: None,
            line: None,
            behavior: None,
        }
    }
    pub fn exit_code(&self) -> i32 {
        match self.status {
            "conforms" => 0,
            "mismatch" => EXIT_MISMATCH,
            "trace-error" => EXIT_TRACE_ERROR,
            "limit" => EXIT_LIMIT,
            "invariant" => 12,
            "assumption" => 10,
            "error" => 75,
            _ => 255,
        }
    }
}

struct Engine<'a> {
    model: &'a Model,
    ck: Checker<'a>,
    opts: ConformOptions,
    obs: Vec<Observation>,
    nodes: Vec<Node>,
    /// states that matched an observation but were excluded by a CONSTRAINT, and the constraint
    cut: usize,
    cut_name: Option<String>,
}

enum Zero {
    /// the observation must be matched by a step
    No,
    /// the first observation: the start states themselves may match
    Tag,
    /// the current states may match without a step (a new stuttering state is recorded)
    Stutter,
}

struct Advance {
    next: Vec<u32>,
    over_limit: bool,
    /// First violating node matching `oi` found directly during safe-only exploration (diagnostic only).
    first_violated: Option<u32>,
    /// Distinct violating states matching `oi`, grouped by invariant name (for partial-violation notes).
    violated_counts: Vec<(String, usize)>,
    /// Total distinct violating states matching `oi`.
    violated_total: usize,
    /// True if any violating state (matching or hidden intermediate) was pruned during this advance.
    pruned_violation: bool,
}

fn bump_violated(counts: &mut Vec<(String, usize)>, name: &str) {
    if let Some((_, c)) = counts.iter_mut().find(|(n, _)| n == name) {
        *c += 1;
    } else {
        counts.push((name.to_string(), 1));
    }
}

fn same_state(a: &StateRef, b: &StateRef, n: usize) -> bool {
    (0..n).all(|i| !a.is_undef(i) && !b.is_undef(i) && matches!(val_eq(&a.get(i), &b.get(i)), Ok(true)))
}

/// Hash-bucketed exact state set: compares states with `same_state` on hash collision so distinct
/// states with equal hashes are never collapsed.
#[derive(Default)]
struct StateSet {
    buckets: HashMap<u64, Vec<StateRef>>,
}
impl StateSet {
    fn contains(&self, h: u64, s: &StateRef, n: usize) -> bool {
        self.buckets.get(&h).is_some_and(|b| b.iter().any(|existing| same_state(existing, s, n)))
    }
    fn insert(&mut self, h: u64, s: StateRef, n: usize) -> bool {
        let bucket = self.buckets.entry(h).or_default();
        if bucket.iter().any(|existing| same_state(existing, &s, n)) {
            return false;
        }
        bucket.push(s);
        true
    }
}

/// Hash-bucketed exact `(action, state)` set for diagnostics.
#[derive(Default)]
struct ActionStateSet {
    buckets: HashMap<(i64, u64), Vec<StateRef>>,
}
impl ActionStateSet {
    fn insert(&mut self, act: i64, h: u64, s: StateRef, n: usize) -> bool {
        let bucket = self.buckets.entry((act, h)).or_default();
        if bucket.iter().any(|existing| same_state(existing, &s, n)) {
            return false;
        }
        bucket.push(s);
        true
    }
}

fn state_hash(s: &StateRef, n: usize) -> R<u64> {
    let mut h = Hasher::new();
    s.with(|vals| -> R<()> {
        for v in &vals[..n] {
            h.value(v)?;
        }
        Ok(())
    })?;
    Ok(h.finish())
}

fn short(s: &str, max: usize) -> String {
    if s.chars().count() <= max {
        return s.to_string();
    }
    let cut: String = s.chars().take(max.saturating_sub(4)).collect();
    format!("{} ...", cut)
}

impl<'a> Engine<'a> {
    fn nvars(&self) -> usize {
        self.model.vars.len()
    }
    fn obs_match(&self, oi: usize, s: &StateRef) -> bool {
        self.obs[oi].state.iter().all(|(i, j)| matches(j, &s.get(*i)))
    }
    /// The actions an observation allows (None: any).
    fn action_mask(&self, oi: usize) -> Option<Vec<bool>> {
        let o = &self.obs[oi];
        let name = o.action.as_ref()?;
        Some(self.model.actions.iter().map(|a| &a.name == name && o.params.as_ref().map_or(true, |p| params_match(p, a))).collect())
    }
    /// The name of a CONSTRAINT / ACTION_CONSTRAINT that excludes the state (or the step into it).
    fn constraint_violated(&self, s: Option<&StateRef>, t: &StateRef) -> R<Option<String>> {
        if !self.opts.constraints {
            return Ok(None);
        }
        for c in &self.model.constraints {
            if !self.ck.eval_pred(c, t, None)? {
                return Ok(Some(c.name.clone()));
            }
        }
        if let Some(s) = s {
            for c in &self.model.action_constraints {
                if !self.ck.eval_pred(c, s, Some(t))? {
                    return Ok(Some(c.name.clone()));
                }
            }
        }
        Ok(None)
    }

    /// Evaluates configuration invariants on `s`. Returns `Ok(Some(name))` on the first violation,
    /// `Ok(None)` when all invariants hold, or `Err` on an evaluation failure.
    fn first_invariant_violation(&self, s: &StateRef) -> R<Option<String>> {
        for inv in &self.model.invariants {
            match self.ck.eval_pred(inv, s, None) {
                Ok(true) => {}
                Ok(false) => return Ok(Some(inv.name.clone())),
                Err(e) => {
                    return Err(Box::new(Fail::Check {
                        status: "error",
                        message: format!("Evaluating invariant {} failed.\n{}", inv.name, self.describe(&e)),
                    }));
                }
            }
        }
        Ok(None)
    }

    /// Evaluates invariants on node `id` once if not yet checked, storing any violation on the node.
    fn ensure_node_invariants(&mut self, id: u32, line: usize) -> R<()> {
        if self.model.invariants.is_empty() || self.nodes[id as usize].inv_checked {
            return Ok(());
        }
        self.nodes[id as usize].inv_checked = true;
        if self.nodes[id as usize].violated.is_some() {
            return Ok(());
        }
        let s = self.nodes[id as usize].state.clone();
        if let Some(name) = self.first_invariant_violation(&s)? {
            self.nodes[id as usize].violated = Some((name, line));
        }
        Ok(())
    }

    /// The states matching observation `oi` that are reachable from `frontier`: by no step (`zero`), or by
    /// up to `steps` unobserved steps followed by one step of the observed action.
    ///
    /// When `safe_only` is true, invariant-violating histories are pruned immediately: they are never
    /// inserted into `next`, never expanded in hidden BFS, and never charged against `-limit`. Only the
    /// first direct violation (for diagnostic reporting) and deduplicated counts (for notes) are kept.
    fn advance(&mut self, frontier: &[u32], oi: usize, zero: Zero, steps: Option<u32>, check_invs: bool, safe_only: bool) -> R<Advance> {
        let n = self.nvars();
        let obs_line = self.obs[oi].line;
        let mask = self.action_mask(oi);
        let mut next: Vec<u32> = vec![];
        // Separate exact-state dedup sets for invariant-safe vs invariant-violated histories so a
        // violated history reaching a state can never block a safe history reaching the same state.
        let mut matched_safe = StateSet::default();
        let mut matched_viol = StateSet::default();
        let mut visited_safe = StateSet::default();
        let mut visited_viol = StateSet::default();
        // Distinct states created during this advance step (each state counted at most once, including stutter).
        let mut counted = StateSet::default();
        let mut created = 0usize;
        let mut first_violated: Option<u32> = None;
        let mut violated_counts: Vec<(String, usize)> = vec![];
        let mut violated_total = 0usize;
        let mut pruned_violation = false;

        // Expand safe frontier nodes before violated ones (and exclude violated nodes entirely in safe_only mode).
        let mut ordered_frontier: Vec<u32> = Vec::with_capacity(frontier.len());
        for &f in frontier {
            if self.nodes[f as usize].violated.is_none() {
                ordered_frontier.push(f);
            }
        }
        if !safe_only {
            for &f in frontier {
                if self.nodes[f as usize].violated.is_some() {
                    ordered_frontier.push(f);
                }
            }
        }

        for &f in &ordered_frontier {
            let s = self.nodes[f as usize].state.clone();
            let h = state_hash(&s, n)?;
            match zero {
                Zero::No => {}
                Zero::Tag => {
                    if self.obs_match(oi, &s) {
                        if check_invs {
                            self.ensure_node_invariants(f, obs_line)?;
                        }
                        let viol = self.nodes[f as usize].violated.clone();
                        if viol.is_none() {
                            if matched_safe.insert(h, s.clone(), n) {
                                if counted.insert(h, s.clone(), n) {
                                    created += 1;
                                }
                                self.nodes[f as usize].obs = oi as u32;
                                next.push(f);
                                if created > self.opts.limit {
                                    return Ok(Advance { next, over_limit: true, first_violated, violated_counts, violated_total, pruned_violation });
                                }
                            }
                        } else if safe_only {
                            pruned_violation = true;
                            if !matched_safe.contains(h, &s, n) && matched_viol.insert(h, s.clone(), n) {
                                let (vname, _) = viol.as_ref().unwrap();
                                bump_violated(&mut violated_counts, vname);
                                violated_total += 1;
                                if first_violated.is_none() {
                                    self.nodes[f as usize].obs = oi as u32;
                                    first_violated = Some(f);
                                }
                            }
                        } else if !matched_safe.contains(h, &s, n) && matched_viol.insert(h, s.clone(), n) {
                            if counted.insert(h, s.clone(), n) {
                                created += 1;
                            }
                            self.nodes[f as usize].obs = oi as u32;
                            next.push(f);
                            if created > self.opts.limit {
                                return Ok(Advance { next, over_limit: true, first_violated, violated_counts, violated_total, pruned_violation });
                            }
                        }
                    }
                }
                Zero::Stutter => {
                    if self.obs_match(oi, &s) {
                        if check_invs {
                            self.ensure_node_invariants(f, obs_line)?;
                        }
                        let viol = self.nodes[f as usize].violated.clone();
                        let inv_checked = self.nodes[f as usize].inv_checked;
                        if viol.is_none() {
                            if matched_safe.insert(h, s.clone(), n) {
                                if counted.insert(h, s.clone(), n) {
                                    created += 1;
                                }
                                next.push(self.nodes.len() as u32);
                                self.nodes.push(Node { state: s.clone(), parent: f, action: ACT_STUTTER, obs: oi as u32, violated: None, inv_checked });
                                if created > self.opts.limit {
                                    return Ok(Advance { next, over_limit: true, first_violated, violated_counts, violated_total, pruned_violation });
                                }
                            }
                        } else if safe_only {
                            pruned_violation = true;
                            if !matched_safe.contains(h, &s, n) && matched_viol.insert(h, s.clone(), n) {
                                let (vname, _) = viol.as_ref().unwrap();
                                bump_violated(&mut violated_counts, vname);
                                violated_total += 1;
                                if first_violated.is_none() {
                                    let id = self.nodes.len() as u32;
                                    self.nodes.push(Node { state: s.clone(), parent: f, action: ACT_STUTTER, obs: oi as u32, violated: viol, inv_checked });
                                    first_violated = Some(id);
                                }
                            }
                        } else if !matched_safe.contains(h, &s, n) && matched_viol.insert(h, s.clone(), n) {
                            if counted.insert(h, s.clone(), n) {
                                created += 1;
                            }
                            next.push(self.nodes.len() as u32);
                            self.nodes.push(Node { state: s.clone(), parent: f, action: ACT_STUTTER, obs: oi as u32, violated: viol, inv_checked });
                            if created > self.opts.limit {
                                return Ok(Advance { next, over_limit: true, first_violated, violated_counts, violated_total, pruned_violation });
                            }
                        }
                    }
                }
            }
            if self.nodes[f as usize].violated.is_none() {
                visited_safe.insert(h, s, n);
            } else if !safe_only && !visited_safe.contains(h, &s, n) {
                visited_viol.insert(h, s, n);
            }
        }
        let hidden = match steps {
            Some(h) => h,
            None => return Ok(Advance { next, over_limit: false, first_violated, violated_counts, violated_total, pruned_violation }),
        };
        let mut level: Vec<u32> = if safe_only {
            ordered_frontier.into_iter().filter(|&f| self.nodes[f as usize].violated.is_none()).collect()
        } else {
            ordered_frontier
        };
        let mut succs: Vec<StateRef> = vec![];
        let mut acts: Vec<u32> = vec![];
        for depth in 0..=hidden {
            if !safe_only {
                // Keep safe nodes ahead of violated nodes at every BFS depth.
                level.sort_by_key(|&id| self.nodes[id as usize].violated.is_some());
            }
            let mut new_level: Vec<u32> = vec![];
            for &f in &level {
                let s = self.nodes[f as usize].state.clone();
                succs.clear();
                acts.clear();
                self.ck.successors(&s, &mut succs, &mut acts)?;
                for (t, &ai) in succs.iter().zip(acts.iter()) {
                    let h = state_hash(t, n)?;
                    let can_match = mask.as_ref().is_none_or(|m| m[ai as usize]) && self.obs_match(oi, t);
                    let can_hidden = depth < hidden;
                    if !can_match && !can_hidden {
                        continue;
                    }
                    // Check parent invariants lazily only when stepping from an unlogged initial state.
                    if check_invs && !self.nodes[f as usize].inv_checked {
                        self.ensure_node_invariants(f, obs_line)?;
                    }
                    let parent_viol = self.nodes[f as usize].violated.clone();
                    let parent_safe = parent_viol.is_none();
                    if safe_only && !parent_safe {
                        pruned_violation = true;
                        break;
                    }
                    let want_match = can_match && !matched_safe.contains(h, t, n) && ((parent_safe && !safe_only) || !matched_viol.contains(h, t, n));
                    let want_hidden = can_hidden && !visited_safe.contains(h, t, n) && ((parent_safe && !safe_only) || !visited_viol.contains(h, t, n));
                    if !want_match && !want_hidden {
                        continue;
                    }
                    if let Some(c) = self.constraint_violated(Some(&s), t)? {
                        if want_match {
                            self.cut += 1;
                            self.cut_name = Some(c);
                        }
                        continue;
                    }
                    // Propagate parent violation or check invariants on this successor (including hidden intermediates).
                    let (child_viol, inv_checked) = if parent_viol.is_some() {
                        (parent_viol, true)
                    } else if check_invs && !self.model.invariants.is_empty() {
                        let v = self.first_invariant_violation(t)?.map(|name| (name, obs_line));
                        (v, true)
                    } else {
                        (None, false)
                    };
                    let child_safe = child_viol.is_none();
                    if safe_only && !child_safe {
                        pruned_violation = true;
                        if can_hidden {
                            visited_viol.insert(h, t.clone(), n);
                        }
                        if want_match && !matched_safe.contains(h, t, n) && matched_viol.insert(h, t.clone(), n) {
                            let (vname, _) = child_viol.as_ref().unwrap();
                            bump_violated(&mut violated_counts, vname);
                            violated_total += 1;
                            if first_violated.is_none() {
                                let id = self.nodes.len() as u32;
                                self.nodes.push(Node { state: t.clone(), parent: f, action: ai as i32, obs: oi as u32, violated: child_viol, inv_checked });
                                first_violated = Some(id);
                            }
                        }
                        continue;
                    }
                    let do_match = want_match
                        && if child_safe {
                            matched_safe.insert(h, t.clone(), n)
                        } else {
                            !matched_safe.contains(h, t, n) && matched_viol.insert(h, t.clone(), n)
                        };
                    let do_hidden = want_hidden
                        && if child_safe {
                            visited_safe.insert(h, t.clone(), n)
                        } else {
                            !visited_safe.contains(h, t, n) && visited_viol.insert(h, t.clone(), n)
                        };
                    if !do_match && !do_hidden {
                        continue;
                    }
                    if counted.insert(h, t.clone(), n) {
                        created += 1;
                    }
                    if do_match {
                        next.push(self.nodes.len() as u32);
                        self.nodes.push(Node { state: t.clone(), parent: f, action: ai as i32, obs: oi as u32, violated: child_viol.clone(), inv_checked });
                    }
                    if do_hidden {
                        new_level.push(self.nodes.len() as u32);
                        self.nodes.push(Node { state: t.clone(), parent: f, action: ai as i32, obs: NONE, violated: child_viol, inv_checked });
                    }
                    if created > self.opts.limit {
                        return Ok(Advance { next, over_limit: true, first_violated, violated_counts, violated_total, pruned_violation });
                    }
                }
            }
            if new_level.is_empty() {
                break;
            }
            level = new_level;
        }
        Ok(Advance { next, over_limit: false, first_violated, violated_counts, violated_total, pruned_violation })
    }

    fn behavior_to(&self, node: u32) -> Vec<BehaviorStep> {
        let mut out = vec![];
        let mut i = node;
        while i != NONE {
            let nd = &self.nodes[i as usize];
            out.push(BehaviorStep {
                state: nd.state.clone(),
                action: if nd.action >= 0 { Some(nd.action as usize) } else { None },
                stutter: nd.action == ACT_STUTTER,
                line: if nd.obs == NONE { None } else { Some(self.obs[nd.obs as usize].line) },
            });
            i = nd.parent;
        }
        out.reverse();
        out
    }

    fn label(&self, ai: usize) -> String {
        let a = &self.model.actions[ai];
        format!("{}{}", a.name, a.params)
    }

    fn project(&self, oi: usize, s: &StateRef) -> Vec<(String, Json)> {
        self.obs[oi].state.iter().map(|(i, _)| (self.model.vars[*i].name.to_string(), to_json(&s.get(*i)))).collect()
    }

    /// Explains why observation `oi` matches no step from `frontier`.
    fn diagnose(&mut self, frontier: &[u32], oi: usize, rep: &mut Report) -> R<()> {
        let o = &self.obs[oi];
        let first_state = oi == 0 && o.action.is_none();
        let mask = self.action_mask(oi);
        // every step the spec allows here: (action, state after it)
        let mut cands: Vec<(Option<usize>, StateRef)> = vec![];
        let mut seen = ActionStateSet::default();
        let n = self.nvars();
        if first_state {
            for &f in frontier {
                cands.push((None, self.nodes[f as usize].state.clone()));
            }
        } else {
            let (mut succs, mut acts) = (vec![], vec![]);
            for &f in frontier {
                let s = self.nodes[f as usize].state.clone();
                succs.clear();
                acts.clear();
                self.ck.successors(&s, &mut succs, &mut acts)?;
                for (t, &ai) in succs.iter().zip(acts.iter()) {
                    if seen.insert(ai as i64, state_hash(t, n)?, t.clone(), n) && self.constraint_violated(Some(&s), t)?.is_none() {
                        cands.push((Some(ai as usize), t.clone()));
                    }
                }
            }
            let mut shown: Vec<String> = vec![];
            for &f in frontier {
                let p = self.project(oi, &self.nodes[f as usize].state);
                let key = Json::Obj(p.clone()).text();
                if !p.is_empty() && !shown.contains(&key) {
                    shown.push(key);
                    if rep.before.len() < 3 {
                        rep.before.push(p);
                    }
                }
            }
        }
        let diffs = |t: &StateRef| -> Vec<Differs> {
            o.state
                .iter()
                .filter(|(i, j)| !matches(j, &t.get(*i)))
                .map(|(i, j)| Differs { var: self.model.vars[*i].name.to_string(), observed: j.clone(), expected: to_json(&t.get(*i)) })
                .collect()
        };
        let act_ok = |a: Option<usize>| -> bool {
            match (&mask, a) {
                (Some(m), Some(ai)) => m[ai],
                _ => true,
            }
        };
        let named = |a: Option<usize>| -> bool {
            match (&o.action, a) {
                (Some(nm), Some(ai)) => &self.model.actions[ai].name == nm,
                _ => true,
            }
        };
        let act = o.action.clone().unwrap_or_default();
        let any_ok = cands.iter().any(|(a, _)| act_ok(*a));
        let where_ = if frontier.len() == 1 { "the state the trace has reached" } else { "any state the trace may have reached" };
        rep.message = if first_state {
            if cands.is_empty() {
                "The spec has no initial state.".to_string()
            } else {
                "No initial state of the spec has the observed values.".to_string()
            }
        } else if cands.is_empty() {
            format!("The spec allows no further step from {}.", where_)
        } else if o.action.is_some() && !any_ok {
            if cands.iter().any(|(a, _)| named(*a)) {
                let mut with: Vec<String> = cands.iter().filter(|(a, _)| named(*a)).map(|(a, _)| self.model.actions[a.unwrap()].params.clone()).collect();
                with.sort();
                with.dedup();
                format!("{} cannot happen here with these parameters; the spec allows it with {}.", act, short(&with.join(", "), 120))
            } else {
                format!("{} cannot happen here: the spec does not allow it in {}.", act, where_)
            }
        } else if o.action.is_some() {
            format!("{} can happen here, but it does not produce the observed values.", act)
        } else {
            "No step the spec allows here produces the observed values.".to_string()
        };
        // the closest steps: of the observed action if it is possible at all, else of any action
        let pool: Vec<&(Option<usize>, StateRef)> = cands.iter().filter(|(a, _)| !any_ok || act_ok(*a)).collect();
        let mut scored: Vec<(usize, &(Option<usize>, StateRef), Vec<Differs>)> = pool
            .into_iter()
            .map(|c| {
                let d = diffs(&c.1);
                (d.len(), c, d)
            })
            .collect();
        scored.sort_by_key(|x| x.0);
        let best = scored.first().map(|x| x.0);
        let mut near_keys: Vec<String> = vec![];
        for (k, c, d) in scored {
            if Some(k) != best || rep.nearest.len() >= 3 {
                break;
            }
            let label = c.0.map(|ai| self.label(ai));
            let key = format!("{:?}{}", label, d.iter().map(|x| format!("{}={}", x.var, x.expected.text())).collect::<String>());
            if near_keys.contains(&key) {
                continue;
            }
            near_keys.push(key);
            rep.nearest.push(Nearest { action: label, differs: d });
        }
        if !first_state {
            let mut keys: Vec<String> = vec![];
            for (a, t) in &cands {
                let label = self.label(a.unwrap());
                let produces = self.project(oi, t);
                let key = format!("{}{}", label, Json::Obj(produces.clone()).text());
                if keys.contains(&key) {
                    continue;
                }
                keys.push(key);
                if rep.enabled.len() >= 8 {
                    rep.enabled_more += 1;
                } else {
                    rep.enabled.push(Enabled { action: label, produces, matches_state: self.obs_match(oi, t) });
                }
            }
        }
        // hints: would another option have matched?
        let plain = o.action.is_none();
        if !first_state && plain && !self.opts.stutter && frontier.iter().any(|&f| self.obs_match(oi, &self.nodes[f as usize].state)) {
            rep.hints.push("The observation matches the state before it, unchanged. If this line records a snapshot rather than a step, rerun with -stutter.".into());
        }
        if self.cut > 0 {
            rep.hints.push(format!(
                "{} matching state{} outside the model's bound {} (a CONSTRAINT in the configuration). Rerun with -noconstraints to follow the trace beyond it.",
                self.cut,
                if self.cut == 1 { " is" } else { "s are" },
                self.cut_name.clone().unwrap_or_default()
            ));
        }
        let keep = self.nodes.len();
        let (cut, cut_name) = (self.cut, self.cut_name.clone());
        let saved_limit = self.opts.limit;
        self.opts.limit = saved_limit.min(20_000);
        for extra in 1..=3u32 {
            let h = self.opts.hidden + extra;
            let steps = if first_state { Some(h - 1) } else { Some(h) };
            let found = matches!(self.advance(frontier, oi, Zero::No, steps, false, false), Ok(a) if !a.next.is_empty());
            self.nodes.truncate(keep);
            if found {
                rep.hints.push(format!(
                    "The observation can be matched if {} step{} went unlogged before it. If the log does not record every step, rerun with -hidden {}.",
                    h,
                    if h == 1 { "" } else { "s" },
                    h
                ));
                break;
            }
        }
        self.opts.limit = saved_limit;
        self.cut = cut;
        self.cut_name = cut_name;
        Ok(())
    }

    fn describe(&self, e: &Fail) -> String {
        self.ck.describe_err(e, true)
    }
}

/// Checks a trace against a model.
pub fn check_trace(model: &Model, trace: &str, opts: &ConformOptions) -> Report {
    let (obs, ignored) = match read_observations(model, trace) {
        Ok(x) => x,
        Err(e) => {
            let mut r = Report::new("trace-error", e.message);
            r.line = e.line;
            return r;
        }
    };
    if obs.is_empty() {
        let mut r = Report::new(
            "trace-error",
            if ignored > 0 {
                format!("the trace has no observations: none of its {} entries has an \"action\" or a \"state\" key", ignored)
            } else {
                "the trace is empty".to_string()
            },
        );
        r.ignored = ignored;
        return r;
    }
    let ck = Checker::new(model, CheckOptions { check_deadlock: false, record_graph: false, lncheck: crate::checker::LnCheck::Final, par: None, store: None });
    let mut eng = Engine { model, ck, opts: opts.clone(), obs, nodes: vec![], cut: 0, cut_name: None };
    let total = eng.obs.len();
    let mut rep = match run(&mut eng) {
        Ok(r) => r,
        Err(e) => Report::new("error", eng.describe(&e)),
    };
    rep.observations = total;
    rep.ignored = ignored;
    rep
}

enum ViolatedProbe {
    Found(Report),
    Limit(Report),
    None,
}

/// Diagnostic-only fallback invoked strictly when the safe-only frontier becomes empty AND at least
/// one violating state had been pruned earlier (or along a hidden step). Replays `obs[0..=upto_oi]`
/// without invariant pruning to distinguish a behaviour that violates an invariant (exit 12) from a
/// genuine trace mismatch (exit 20).
fn probe_violated_history(eng: &mut Engine, init_states: &[StateRef], upto_oi: usize, notes: &[String]) -> R<ViolatedProbe> {
    let saved_nodes = eng.nodes.len();
    let saved_cut = eng.cut;
    let saved_cut_name = eng.cut_name.clone();
    let mut vfrontier: Vec<u32> = Vec::with_capacity(init_states.len());
    for s in init_states {
        vfrontier.push(eng.nodes.len() as u32);
        eng.nodes.push(Node { state: s.clone(), parent: NONE, action: ACT_INIT, obs: NONE, violated: None, inv_checked: false });
    }
    let mut vlast: Option<(usize, usize, usize)> = None;
    for vj in 0..=upto_oi {
        let (vindex, vline) = (eng.obs[vj].index, eng.obs[vj].line);
        let plain = eng.obs[vj].action.is_none();
        let (zero, steps) = if vj == 0 && plain {
            (Zero::Tag, eng.opts.hidden.checked_sub(1))
        } else {
            (if eng.opts.stutter && plain { Zero::Stutter } else { Zero::No }, Some(eng.opts.hidden))
        };
        eng.cut = 0;
        let vadv = eng.advance(&vfrontier, vj, zero, steps, true, false)?;
        if vadv.over_limit {
            let mut r = Report::new(
                "limit",
                format!("More than {} spec states are consistent with the trace at line {}; the check was stopped without a verdict.", eng.opts.limit, vline),
            );
            r.failed = Some((vindex, vline, eng.obs[vj].json(eng.model)));
            r.last_matched = vlast;
            r.matched = vj;
            r.hints.push(
                "Narrow the candidates: log more variables, name the action in each observation, or use a smaller -hidden. Or raise the limit with -limit N.".into(),
            );
            eng.nodes.truncate(saved_nodes);
            eng.cut = saved_cut;
            eng.cut_name = saved_cut_name;
            return Ok(ViolatedProbe::Limit(r));
        }
        if vadv.next.is_empty() {
            eng.nodes.truncate(saved_nodes);
            eng.cut = saved_cut;
            eng.cut_name = saved_cut_name;
            return Ok(ViolatedProbe::None);
        }
        for &id in &vadv.next {
            eng.ensure_node_invariants(id, vline)?;
        }
        vlast = Some((vindex, vline, vadv.next.len()));
        vfrontier = vadv.next;
    }
    if let Some(&id) = vfrontier.iter().find(|&&id| eng.nodes[id as usize].violated.is_some()) {
        let (name, viol_line) = eng.nodes[id as usize].violated.clone().unwrap();
        let mut r = Report::new("invariant", format!("Invariant {} is violated by the recorded behaviour at line {}.", name, viol_line));
        r.name = Some(name);
        r.line = Some(viol_line);
        r.matched = upto_oi + 1;
        r.candidates = vfrontier.len();
        r.last_matched = vlast;
        r.behavior = Some(eng.behavior_to(id));
        r.notes = notes.to_vec();
        eng.nodes.truncate(saved_nodes);
        eng.cut = saved_cut;
        eng.cut_name = saved_cut_name;
        return Ok(ViolatedProbe::Found(r));
    }
    eng.nodes.truncate(saved_nodes);
    eng.cut = saved_cut;
    eng.cut_name = saved_cut_name;
    Ok(ViolatedProbe::None)
}

fn run(eng: &mut Engine) -> R<Report> {
    let model = eng.model;
    if let Some(r) = eng.ck.check_assumptions() {
        return Ok(Report::new(if r.status == "assumption" { "assumption" } else { "error" }, r.message.unwrap_or_default()));
    }
    let n = eng.nvars();
    // the initial states
    let mut frontier: Vec<u32> = vec![];
    let mut init_states: Vec<StateRef> = vec![];
    let mut seen = StateSet::default();
    for s in eng.ck.enumerate_init()? {
        let h = state_hash(&s, n)?;
        if seen.insert(h, s.clone(), n) && eng.constraint_violated(None, &s)?.is_none() {
            frontier.push(eng.nodes.len() as u32);
            init_states.push(s.clone());
            eng.nodes.push(Node { state: s, parent: NONE, action: ACT_INIT, obs: NONE, violated: None, inv_checked: false });
            if frontier.len() > eng.opts.limit {
                let mut r = Report::new("limit", format!("The spec has more than {} initial states.", eng.opts.limit));
                r.hints.push("Raise the limit with -limit N.".into());
                return Ok(r);
            }
        }
    }
    let mut last: Option<(usize, usize, usize)> = None;
    let mut inv_noted: HashMap<String, ()> = HashMap::new();
    let mut notes: Vec<String> = vec![];
    let mut had_pruned_violation = false;
    for oi in 0..eng.obs.len() {
        let (index, line) = (eng.obs[oi].index, eng.obs[oi].line);
        let plain = eng.obs[oi].action.is_none();
        let (zero, steps) = if oi == 0 && plain {
            (Zero::Tag, eng.opts.hidden.checked_sub(1))
        } else {
            (if eng.opts.stutter && plain { Zero::Stutter } else { Zero::No }, Some(eng.opts.hidden))
        };
        eng.cut = 0;
        let adv = eng.advance(&frontier, oi, zero, steps, true, true)?;
        had_pruned_violation |= adv.pruned_violation;
        if adv.over_limit {
            let mut r = Report::new(
                "limit",
                format!("More than {} spec states are consistent with the trace at line {}; the check was stopped without a verdict.", eng.opts.limit, line),
            );
            r.failed = Some((index, line, eng.obs[oi].json(model)));
            r.last_matched = last;
            r.matched = oi;
            r.hints.push(
                "Narrow the candidates: log more variables, name the action in each observation, or use a smaller -hidden. Or raise the limit with -limit N.".into(),
            );
            return Ok(r);
        }
        if adv.next.is_empty() {
            if let Some(id) = adv.first_violated {
                let (name, viol_line) = eng.nodes[id as usize].violated.clone().unwrap();
                let mut r = Report::new("invariant", format!("Invariant {} is violated by the recorded behaviour at line {}.", name, viol_line));
                r.name = Some(name);
                r.line = Some(viol_line);
                r.matched = oi + 1;
                r.candidates = adv.violated_total.max(1);
                r.last_matched = Some((index, line, r.candidates));
                r.behavior = Some(eng.behavior_to(id));
                r.notes = notes;
                return Ok(r);
            }
            if had_pruned_violation && !model.invariants.is_empty() {
                match probe_violated_history(eng, &init_states, oi, &notes)? {
                    ViolatedProbe::Found(r) | ViolatedProbe::Limit(r) => return Ok(r),
                    ViolatedProbe::None => {}
                }
            }
            let mut r = Report::new("mismatch", String::new());
            r.failed = Some((index, line, eng.obs[oi].json(model)));
            r.last_matched = last;
            r.matched = oi;
            r.candidates = frontier.len();
            r.line = Some(line);
            eng.diagnose(&frontier, oi, &mut r)?;
            r.notes = notes;
            if eng.opts.behavior && last.is_some() {
                r.behavior = Some(eng.behavior_to(frontier[0]));
            }
            return Ok(r);
        }
        if !model.invariants.is_empty() && !adv.violated_counts.is_empty() {
            let total_consistent = adv.next.len() + adv.violated_total;
            for (name, k) in &adv.violated_counts {
                if inv_noted.insert(name.clone(), ()).is_none() {
                    notes.push(format!(
                        "Invariant {} is violated in {} of the {} spec states consistent with the trace at line {}. The trace does not say which state the system was in; model-check the spec.",
                        name, k, total_consistent, line
                    ));
                }
            }
        }
        last = Some((index, line, adv.next.len()));
        frontier = adv.next;
    }
    let mut r = Report::new("conforms", String::new());
    r.matched = eng.obs.len();
    r.candidates = frontier.len();
    r.last_matched = last;
    r.notes = notes;
    if eng.opts.behavior {
        r.behavior = Some(eng.behavior_to(frontier[0]));
    }
    Ok(r)
}

// ---------------------------------------------------------------------------------------------
// Output
// ---------------------------------------------------------------------------------------------

fn js(s: &str) -> Json {
    Json::Str(s.to_string())
}
fn ju(n: usize) -> Json {
    Json::Int(n as i64)
}

/// The `-json` result (also what the WebAssembly API returns).
pub fn report_json(model: &Model, rep: &Report) -> String {
    let mut o: Vec<(String, Json)> = vec![("status".into(), js(rep.status))];
    let mut put = |k: &str, v: Json| o.push((k.to_string(), v));
    if let Some(n) = &rep.name {
        put("name", js(n));
    }
    if !rep.message.is_empty() {
        put("message", js(&rep.message));
    }
    if let Some(l) = rep.line {
        put("line", ju(l));
    }
    put("observations", ju(rep.observations));
    put("ignored", ju(rep.ignored));
    put("matched", ju(rep.matched));
    put("candidates", ju(rep.candidates));
    if let Some((index, line, obs)) = &rep.failed {
        put("failed", Json::Obj(vec![("index".into(), ju(*index)), ("line".into(), ju(*line)), ("observation".into(), obs.clone())]));
    }
    if rep.status != "conforms" {
        put(
            "lastMatched",
            match rep.last_matched {
                Some((index, line, c)) => Json::Obj(vec![("index".into(), ju(index)), ("line".into(), ju(line)), ("candidates".into(), ju(c))]),
                None => Json::Null,
            },
        );
    }
    if rep.status == "mismatch" {
        put("before", Json::Arr(rep.before.iter().map(|b| Json::Obj(b.clone())).collect()));
        put(
            "nearest",
            Json::Arr(
                rep.nearest
                    .iter()
                    .map(|n| {
                        Json::Obj(vec![
                            ("action".into(), n.action.as_deref().map(js).unwrap_or(Json::Null)),
                            (
                                "differs".into(),
                                Json::Arr(
                                    n.differs
                                        .iter()
                                        .map(|d| Json::Obj(vec![("var".into(), js(&d.var)), ("observed".into(), d.observed.clone()), ("expected".into(), d.expected.clone())]))
                                        .collect(),
                                ),
                            ),
                        ])
                    })
                    .collect(),
            ),
        );
        put(
            "enabled",
            Json::Arr(
                rep.enabled
                    .iter()
                    .map(|e| Json::Obj(vec![("action".into(), js(&e.action)), ("produces".into(), Json::Obj(e.produces.clone())), ("matchesState".into(), Json::Bool(e.matches_state))]))
                    .collect(),
            ),
        );
        if rep.enabled_more > 0 {
            put("enabledMore", ju(rep.enabled_more));
        }
    }
    if !rep.hints.is_empty() {
        put("hints", Json::Arr(rep.hints.iter().map(|h| js(h)).collect()));
    }
    if !rep.notes.is_empty() {
        put("notes", Json::Arr(rep.notes.iter().map(|h| js(h)).collect()));
    }
    if let Some(b) = &rep.behavior {
        put("vars", Json::Arr(model.vars.iter().map(|v| js(&v.name.to_string())).collect()));
        put(
            "behavior",
            Json::Arr(
                b.iter()
                    .map(|s| {
                        Json::Obj(vec![
                            ("line".into(), s.line.map(ju).unwrap_or(Json::Null)),
                            (
                                "action".into(),
                                match s.action {
                                    Some(a) => js(&model.actions[a].name),
                                    None if s.stutter => js("(stuttering)"),
                                    None => Json::Null,
                                },
                            ),
                            ("state".into(), Json::Obj(model.vars.iter().enumerate().map(|(i, v)| (v.name.to_string(), js(&fmt(&s.state.get(i))))).collect())),
                        ])
                    })
                    .collect(),
            ),
        );
    }
    Json::Obj(o).text()
}

fn behavior_text(model: &Model, b: &[BehaviorStep]) -> String {
    let mut out = String::new();
    for (i, s) in b.iter().enumerate() {
        let label = if s.stutter { "Stuttering".to_string() } else { action_label(s.action.map(|a| &model.actions[a])) };
        out += &format!("State {}: {}\n{}\n", i + 1, label, state_text(model, &s.state));
    }
    // which trace line each state stands for, when that is not simply "state N is line N"
    let lines: Vec<String> = b.iter().enumerate().map(|(i, s)| format!("{}: {}", i + 1, s.line.map(|l| format!("line {}", l)).unwrap_or_else(|| "not in the trace".into()))).collect();
    if b.iter().enumerate().any(|(i, s)| s.line != Some(i + 1)) {
        out += &format!("(State: trace line)  {}\n", lines.join(", "));
    }
    out
}

fn pairs_text(p: &[(String, Json)]) -> String {
    if p.is_empty() {
        return String::new();
    }
    p.iter().map(|(k, v)| format!("{} = {}", k, short(&v.text(), 100))).collect::<Vec<_>>().join(", ")
}

fn plural(n: usize, what: &str) -> String {
    format!("{} {}{}", n, what, if n == 1 { "" } else { "s" })
}

/// The report for people.
pub fn report_text(model: &Model, rep: &Report) -> String {
    let mut o = String::new();
    let spec = &model.root_name;
    match rep.status {
        "conforms" => {
            o += &format!("Trace conforms: {} matched; the recorded run is a behaviour of {}.\n", plural(rep.observations, "observation"), spec);
            if rep.candidates > 1 {
                o += &format!("{} spec states are consistent with the whole trace.\n", rep.candidates);
            }
        }
        "mismatch" => {
            let (index, line, obs) = rep.failed.as_ref().unwrap();
            o += &format!("Error: Trace does not conform to {}: line {} (observation {} of {}) cannot be matched.\n\n", spec, line, index, rep.observations);
            o += &format!("  line {}: {}\n", line, short(&obs.text(), 300));
            match rep.last_matched {
                Some((_, l, c)) => o += &format!("  last matched: line {} ({} consistent with the trace up to there)\n", l, plural(c, "spec state")),
                None => o += "  last matched: none\n",
            }
            for b in &rep.before {
                o += &format!("  before this step: {}\n", pairs_text(b));
            }
            if rep.before.len() == 3 && rep.candidates > 3 {
                o += "  (and other possibilities)\n";
            }
            o += &format!("\n{}\n", rep.message);
            if !rep.nearest.is_empty() {
                o += if rep.last_matched.is_none() && rep.nearest.iter().all(|n| n.action.is_none()) { "Closest initial state:\n" } else { "Closest step the spec allows:\n" };
                for n in &rep.nearest {
                    let what = n.action.clone().unwrap_or_else(|| "initial state".into());
                    if n.differs.is_empty() {
                        o += &format!("  {}: gives the observed values, but it is a different action\n", what);
                    }
                    for (i, d) in n.differs.iter().enumerate() {
                        o += &format!(
                            "  {}{} is {} in the spec, {} in the trace\n",
                            if i == 0 { format!("{}: ", what) } else { " ".repeat(what.len() + 2) },
                            d.var,
                            short(&d.expected.text(), 120),
                            short(&d.observed.text(), 120)
                        );
                    }
                }
            }
            if !rep.enabled.is_empty() {
                let any_vars = rep.enabled.iter().any(|e| !e.produces.is_empty());
                o += if any_vars { "Steps the spec allows here, and the observed variables after each:\n" } else { "Steps the spec allows here:\n" };
                let w = rep.enabled.iter().map(|e| e.action.chars().count()).max().unwrap_or(0).min(40);
                for e in &rep.enabled {
                    o += format!("  {:w$}  {}", e.action, pairs_text(&e.produces), w = w).trim_end();
                    o.push('\n');
                }
                if rep.enabled_more > 0 {
                    o += &format!("  ... and {} more\n", rep.enabled_more);
                }
            }
        }
        "invariant" => {
            o += &format!("Error: {}\n", rep.message);
            o += "The trace is a behaviour of the spec, so the spec itself allows this state and model checking finds it too: fix the model (or the invariant) first.\n";
        }
        "limit" => {
            o += &format!("Error: {}\n", rep.message);
            if let Some((_, l, c)) = rep.last_matched {
                o += &format!("  last matched: line {} ({} consistent with the trace up to there)\n", l, plural(c, "spec state"));
            }
        }
        "trace-error" => match rep.line {
            Some(l) => o += &format!("Error: trace line {}: {}\n", l, rep.message),
            None => o += &format!("Error: {}\n", rep.message),
        },
        _ => o += &format!("Error: {}\n", rep.message),
    }
    if rep.ignored > 0 && rep.status != "trace-error" {
        o += &format!("({} without an \"action\" or \"state\" key ignored.)\n", plural(rep.ignored, "trace entry").replace("entrys", "entries"));
    }
    for n in &rep.notes {
        o += &format!("Note: {}\n", n);
    }
    for h in &rep.hints {
        o += &format!("Hint: {}\n", h);
    }
    if let Some(b) = &rep.behavior {
        o += match rep.status {
            "conforms" => "\nOne behaviour of the spec that matches the trace:\n",
            "invariant" => "\nThe behaviour up to this point is:\n",
            _ => "\nOne behaviour of the spec that matches the trace up to the last matched line:\n",
        };
        o += &behavior_text(model, b);
    }
    o
}

// ---------------------------------------------------------------------------------------------
// Command line
// ---------------------------------------------------------------------------------------------

pub const USAGE: &str = concat!(
    "fasttlc conform - check that a recorded run of the real system is a behaviour of the spec\n\n",
    "Usage: fasttlc conform [options] -trace TRACE SPEC[.tla]\n\n",
    "  -trace FILE      the recorded run: JSON Lines (one observation per line) or one JSON array\n",
    "  -config FILE     configuration file (default: SPEC.cfg), read as for model checking\n",
    "  -hidden N        up to N unlogged steps may happen before each observation (default 0)\n",
    "  -stutter         an observation without an \"action\" may also be a snapshot of an unchanged state\n",
    "  -behavior        print one full-state behaviour of the spec that matches the trace\n",
    "  -limit N         stop when more than N spec states are consistent with the trace (default 100000)\n",
    "  -noconstraints   ignore CONSTRAINT and ACTION_CONSTRAINT bounds of the configuration\n",
    "  -strict-sany     enforce Java SANY syntax, scoping, shadowing, and ordering checks (exit 150)\n",
    "  -json            print a single JSON result object\n\n",
    "An observation is a JSON object; every key is optional and other keys are ignored:\n",
    "  {\"action\": \"Handle\", \"params\": [1], \"state\": {\"charges\": 1, \"queue\": [\"a\", \"b\"]}}\n",
    "  action   name of the spec action that happened (omit it: any action)\n",
    "  params   the action's arguments, as an array or as an object by parameter name\n",
    "  state    values of some or all spec variables after the step; variables left out are unconstrained\n",
    "The first observation describes the initial state; if it names an action, the initial state is\n",
    "taken as unlogged. JSON is matched against the spec's value: an array is a sequence or a set, an\n",
    "object a record or a function, a string a string or a model value. {\"k\": 1, \"...\": 0} matches a\n",
    "record or function with at least the key k.\n\n",
    "Exit status: 0 the trace conforms, 20 it does not, 21 the trace is unreadable or malformed,\n",
    "22 too many candidate states (no verdict), 12 the recorded behaviour violates an invariant of the\n",
    "configuration, 10 assumption, 150 parse error, 151 config error, 75 evaluation error.\n"
);

/// Pre-scans `conform` CLI arguments for `-json`, skipping operands of options that take one.
fn conform_json_requested(argv: &[String]) -> bool {
    let mut i = 0;
    while i < argv.len() {
        match argv[i].as_str() {
            "-json" => return true,
            "-config" | "-trace" | "-hidden" | "-limit" | "-workers" => {
                i += 2;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    false
}

/// `everystate conform ...` (the arguments after `conform`).
pub fn run_cli(argv: &[String], host: HostRef, library_paths: &[String]) -> i32 {
    let json_requested = conform_json_requested(argv);
    let mut opts = ConformOptions::default();
    let (mut spec, mut config, mut trace): (Option<String>, Option<String>, Option<String>) = (None, None, None);
    let mut json = false;
    let mut strict_sany = false;
    let mut i = 0;
    let usage_error = |m: &str| -> i32 {
        let full = format!("Error: {}", m);
        if json_requested {
            let o = Json::Obj(vec![("status".into(), js("cli-error")), ("message".into(), js(&full))]).text();
            host.print(&format!("{}\n", o));
            host.eprint(&format!("{}\n", full));
        } else {
            host.print(&format!("{}\n\n{}", full, USAGE));
        }
        1
    };
    while i < argv.len() {
        let a = argv[i].as_str();
        let mut number = |what: &str| -> Result<u64, String> {
            i += 1;
            argv.get(i).and_then(|v| v.parse::<u64>().ok()).ok_or_else(|| format!("{} needs a number", what))
        };
        match a {
            "-config" => {
                i += 1;
                config = match argv.get(i) {
                    Some(v) => Some(v.clone()),
                    None => return usage_error("-config needs a file path"),
                };
            }
            "-trace" => {
                i += 1;
                trace = match argv.get(i) {
                    Some(v) => Some(v.clone()),
                    None => return usage_error("-trace needs a file path"),
                };
            }
            "-hidden" => match number("-hidden") {
                Ok(n) => opts.hidden = n.min(1_000_000) as u32,
                Err(m) => return usage_error(&m),
            },
            "-limit" => match number("-limit") {
                Ok(n) => opts.limit = n as usize,
                Err(m) => return usage_error(&m),
            },
            "-stutter" => opts.stutter = true,
            "-behavior" | "-behaviour" => opts.behavior = true,
            "-noconstraints" => opts.constraints = false,
            "-strict-sany" | "--strict-sany" => strict_sany = true,
            "-json" => json = true,
            // a trace is checked by one thread, whatever the number of workers asked for,
            // but the operand is still strictly validated against TLC's worker contract
            "-workers" => {
                i += 1;
                match argv.get(i).map(|s| s.trim()) {
                    Some(s) if s.eq_ignore_ascii_case("auto") => {}
                    Some(n) => match n.parse::<i32>() {
                        Ok(k) if k >= 1 => {}
                        Ok(_) => return usage_error("at least one worker required."),
                        Err(_) => return usage_error(&format!("worker number or 'auto' required. But encountered {}", n)),
                    },
                    None => return usage_error("expect an integer or 'auto' for -workers option."),
                }
            }
            "-h" | "-help" | "--help" => {
                host.print(USAGE);
                return 0;
            }
            _ if a.starts_with('-') => return usage_error(&format!("unknown option {}", a)),
            _ => {
                if spec.is_none() {
                    spec = Some(a.to_string());
                } else if trace.is_none() {
                    trace = Some(a.to_string());
                } else {
                    return usage_error(&format!("unexpected argument {}", a));
                }
            }
        }
        i += 1;
    }
    let spec = match spec {
        Some(s) => s,
        None => return usage_error("Missing input TLA+ module."),
    };
    let trace = match trace {
        Some(t) => t,
        None => return usage_error("Missing trace file (-trace FILE)."),
    };
    let _strict_guard = crate::modules::StrictSanyGuard::enter(strict_sany);
    let _json_guard = crate::host::JsonModeGuard::enter(json);
    let spec_path = if spec.ends_with(".tla") { spec.clone() } else { format!("{}.tla", spec) };
    let dir = dirname(&path_resolve(&host.cwd(), &spec_path));
    let root_name = basename(&spec_path, ".tla").to_string();
    let mut cfg_path = config.clone().unwrap_or_else(|| format!("{}.cfg", root_name));
    if !cfg_path.ends_with(".cfg") && !host.exists(&cfg_path) && !host.exists(&path_join(&dir, &cfg_path)) {
        cfg_path.push_str(".cfg");
    }
    if !host.exists(&cfg_path) || config.is_none() {
        let in_dir = path_join(&dir, &cfg_path);
        if host.exists(&in_dir) {
            cfg_path = in_dir;
        }
    }
    let mut libs = vec![dir];
    libs.extend(library_paths.iter().cloned());
    let resolve = file_resolver(host.clone(), libs, Rc::new(RefCell::new(vec![])));
    let setup: R<Model> = (|| {
        if !host.exists(&cfg_path) {
            return err("config", format!("TLC encountered the following error reading the configuration file {}:\nFile not found.", cfg_path));
        }
        let bytes = host.read_file(&cfg_path).map_err(|e| {
            Box::new(Fail::Tla(TlaError {
                msg: format!("TLC encountered the following error reading the configuration file {}:\n{}", cfg_path, e),
                loc: None,
                module: None,
                kind: "config",
            }))
        })?;
        let text = String::from_utf8(bytes).map_err(|e| {
            Box::new(Fail::Tla(TlaError {
                msg: format!("TLC encountered the following error reading the configuration file {}:\ninvalid UTF-8 ({})", cfg_path, e),
                loc: None,
                module: None,
                kind: "config",
            }))
        })?;
        let cfg = crate::cfg::parse_config(&text)?;
        build_model(&root_name, resolve, &cfg, host.clone())
    })();
    let model = match setup {
        Ok(m) => m,
        Err(e) => {
            let (o, code) = setup_error_json(&e);
            if json {
                host.print(&format!("{}\n", o));
            } else {
                let msg = match &*e {
                    Fail::Tla(t) => t.msg.clone(),
                    Fail::Check { message, .. } => message.clone(),
                    Fail::Found => "internal error during setup".into(),
                };
                host.print(&format!("{}\nError: {}\n", msg, if code == 151 { "The configuration could not be read." } else { "Parsing or semantic analysis failed." }));
            }
            return code;
        }
    };
    let rep = match host.read_file(&trace) {
        Ok(bytes) => match String::from_utf8(bytes) {
            Ok(text) => check_trace(&model, &text, &opts),
            Err(e) => Report::new("trace-error", format!("trace file is not valid UTF-8: {}", e)),
        },
        Err(e) => Report::new("trace-error", format!("cannot read the trace file {}", e)),
    };
    if json {
        host.print(&format!("{}\n", report_json(&model, &rep)));
    } else {
        host.print(&report_text(&model, &rep));
    }
    rep.exit_code()
}
