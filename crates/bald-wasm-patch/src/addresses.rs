//! What the module's own globals for the addresses of symbols get when it starts. Position-independent code reads them.

use super::{Patcher, Ref, stores::Bases};
use anyhow::Result;
use bald_wasm_shared::shared::Address;

impl Patcher<'_, '_> {
    /// The addresses that a movable module puts into the globals of these symbols when it starts.
    pub fn global_addresses(&self, bases: &Bases, symbols: &[Ref]) -> Result<Vec<(u32, Address)>> {
        let mut out = Vec::new();
        for &r in symbols {
            if self.late(r) {
                out.push((self.got[&r], self.target_address(bases, r, 0)?));
            }
        }
        Ok(out)
    }

    /// Whether only the start function can give a symbol's global its value.
    fn late(&self, r: Ref) -> bool {
        let symbol = &self.inputs.objects()[r.0].symbols[r.1];
        if self.opts.multithreaded() && symbol.flags & 0x100 != 0 {
            // Each thread has its own, from `thread_addresses`.
            return false;
        }
        // As in wasm-ld, a stub function's entry is a constant null.
        symbol.kind != 0 || !self.values.get(&r).is_some_and(|&value| self.is_stub(value))
    }

    /// The globals of these symbols that each thread sets, and where the address is in the thread's block.
    pub fn thread_addresses(&self, symbols: &[Ref]) -> Vec<(u32, u64)> {
        let mut out = Vec::new();
        if self.opts.multithreaded() {
            for &r in symbols {
                let symbol = &self.inputs.objects()[r.0].symbols[r.1];
                if symbol.flags & 0x100 != 0 && !symbol.undefined() {
                    out.push((self.got[&r], self.values[&r] - self.tls_base));
                }
            }
        }
        out
    }
}
