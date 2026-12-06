//! fasttlc: a TLA+ model checker (TLC-compatible). The core is free of direct file-system, clock
//! and process access (see `host`), so it also builds for WebAssembly.
pub mod ast;
pub mod bitpack;
pub mod bundled;
pub mod cfg;
pub mod checker;
pub mod codec;
pub mod cli;
pub mod community;
pub mod compile;
pub mod conform;
pub mod eval;
pub mod hashcons;
pub mod host;
pub mod intern;
pub mod lexer;
pub mod liveness;
pub mod model;
pub mod modules;
#[cfg(not(target_arch = "wasm32"))]
pub mod par;
pub mod parser;
pub mod pcal;
pub mod pprint;
pub mod simulate;
pub mod stdlib;
pub mod stepcache;
pub mod store;
pub mod tshash;
pub mod value;
#[cfg(target_arch = "wasm32")]
pub mod wasm;

#[cfg(test)]
pub(crate) static ENV_TEST_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

#[cfg(test)]
pub(crate) struct EnvRestore {
    saved: Vec<(&'static str, Option<String>)>,
}

#[cfg(test)]
impl EnvRestore {
    pub(crate) fn capture(keys: &[&'static str]) -> Self {
        let saved = keys.iter().map(|&k| (k, std::env::var(k).ok())).collect();
        EnvRestore { saved }
    }
}

#[cfg(test)]
impl Drop for EnvRestore {
    fn drop(&mut self) {
        for (k, v) in &self.saved {
            match v {
                Some(val) => std::env::set_var(k, val),
                None => std::env::remove_var(k),
            }
        }
    }
}
