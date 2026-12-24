//! Compares a history of WebAssembly relinks, some of which re-place objects,
//! with fresh links.

use bald_test_support_wasm_objects::execute;
use std::path::Path;

/// Holds a history of relinks against fresh links: byte for byte, but from a
/// re-placing patch to the next full link by what the modules do.
#[derive(Default)]
pub struct Relinked {
    /// Whether a re-placing patch wrote the image since its full link.
    moved: bool,
    /// How many relinks re-placed objects.
    pub replaced: usize,
}

impl Relinked {
    /// `expression` is evaluated as [`execute`] does, in both modules, which
    /// must also have the same imports and exports.
    #[track_caller]
    pub fn check(&mut self, live: &Path, fresh: &Path, log: &str, expression: &str) {
        let replaced = log.contains("replace-link");
        self.replaced += usize::from(replaced);
        self.moved = replaced || self.moved && (log.contains("null-link") || log.contains("patch-link"));
        if self.moved {
            let all = format!("[{expression},WebAssembly.Module.imports(m),WebAssembly.Module.exports(m)]");
            assert_eq!(execute(live, &all, "{}"), execute(fresh, &all, "{}"), "{log}");
        } else {
            assert!(std::fs::read(live).unwrap() == std::fs::read(fresh).unwrap(), "{log}");
        }
    }
}
