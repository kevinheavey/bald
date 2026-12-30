//! What the module's own globals for the addresses of symbols get when it starts. Position-independent code reads them.

use super::{Patcher, stores::Bases};
use anyhow::Result;
use bald_wasm_shared::shared::Address;

impl Patcher<'_, '_> {
    /// Add the addresses that a movable module puts into the globals of symbols when it starts. Symbols can share one.
    pub fn global_addresses(&self, bases: &Bases, initializers: &mut Vec<(u32, Address)>) -> Result<()> {
        // As in wasm-ld, a stub function's entry is a constant null.
        for (&r, &index) in self.got {
            if !self.dynamic_got.contains_key(&r)
                && !(self.inputs.objects()[r.0].symbols[r.1].kind == 0
                    && self.values.get(&r).is_some_and(|&v| self.is_stub(v)))
                && (!self.opts.multithreaded() || self.inputs.objects()[r.0].symbols[r.1].flags & 0x100 == 0)
            {
                initializers.push((index, self.target_address(bases, r, 0)?));
            }
        }
        Ok(())
    }

    /// The globals of symbols that each thread sets, and where the address is in the thread's block.
    pub fn thread_addresses(&self) -> Vec<(u32, u64)> {
        self.got
            .iter()
            .filter(|(r, _)| {
                self.opts.multithreaded()
                    && !self.dynamic_got.contains_key(r)
                    && !self.inputs.objects()[r.0].symbols[r.1].undefined()
                    && self.inputs.objects()[r.0].symbols[r.1].flags & 0x100 != 0
            })
            .map(|(&r, &index)| (index, self.values[&r] - self.tls_base))
            .collect()
    }
}
