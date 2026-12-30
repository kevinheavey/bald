//! Addresses that code of the linker's own stores into data before the program runs, as no segment can hold them.

use super::{Patcher, Ref};
use anyhow::{Context, Result, ensure};
use bald_wasm_object::object::Reloc;
use bald_wasm_shared::shared::Address;

/// What such an address counts from.
pub struct Bases {
    /// The globals that say where a loader has put the module's data and its table entries. Only PIC output uses them.
    pub memory: u32,
    pub table: u32,
    /// The object with the linker's own definitions.
    pub own: usize,
    pub memory64: bool,
}

impl Patcher<'_, '_> {
    /// The address of a symbol while the program runs, plus an addend.
    pub fn target_address(&self, bases: &Bases, target: Ref, addend: i64) -> Result<Address> {
        // A GOT entry already holds the symbol's address.
        if let Some(&global) = self.dynamic_got.get(&target) {
            return Ok(Address::GotPlus { global, offset: (addend as u64) & self.address_limit });
        }
        let value = self.values.get(&target).copied();
        let symbol = &self.inputs.objects()[target.0].symbols[target.1];
        let (global, value) = if symbol.kind == 0 {
            // A missing weak function's null address is absolute, even with
            // a nonzero loader table base. An address-only weak reference
            // has no stub at all.
            match value {
                Some(value) => self.direct_function(value)?.relative(bases.table),
                None => (None, 0),
            }
        } else {
            // Undefined data not imported (hidden weak) is at address zero,
            // not relative to __memory_base.
            let moves = target.0 == bases.own || (!symbol.absolute() && !symbol.undefined());
            (moves.then_some(bases.memory), value.context("missing data symbol value")?)
        };
        let offset = value.wrapping_add(addend as u64) & self.address_limit;
        Ok(match global {
            None => Address::Absolute(offset),
            Some(global) => Address::BasePlus { global, offset },
        })
    }

    /// The addresses to store into `data`, by the place of each. With `local`, these are the thread-locals of
    /// multithreaded output, and the places count from the start of their block. Otherwise it is all other data.
    pub fn stores(&self, bases: &Bases, data: &[Ref], local: bool) -> Result<Vec<(u64, Address)>> {
        let mut out = Vec::new();
        for &(oi, di) in data {
            if (self.inputs.objects()[oi].data[di].tls && self.opts.multithreaded()) == local {
                self.stores_of(bases, oi, di, &mut out)?;
            }
        }
        if local {
            for (place, _) in &mut out {
                *place -= self.tls_base;
            }
        }
        Ok(out)
    }

    fn stores_of(&self, bases: &Bases, oi: usize, di: usize, out: &mut Vec<(u64, Address)>) -> Result<()> {
        let object = &self.inputs.objects()[oi];
        for r in object.relocs(&object.data[di]) {
            if let Some(address) = self.stored(bases, oi, &r)? {
                out.push((self.place(oi, Some(di), r.offset)?, address));
            }
        }
        Ok(())
    }

    /// The address to store in the place of one field. Only fixed-width fields for a whole address need that. In
    /// output that isn't PIC, the patcher fills in all that no loader supplies.
    fn stored(&self, bases: &Bases, oi: usize, r: &Reloc) -> Result<Option<Address>> {
        if !matches!(r.kind, 2 | 5 | 16 | 19) {
            return Ok(None);
        }
        let target = self.resolve((oi, r.index()));
        if !self.opts.pic() && !self.dynamic_got.contains_key(&target) {
            return Ok(None);
        }
        ensure!(
            matches!(r.kind, 16 | 19) == bases.memory64,
            "dynamic data relocation width does not match memory width"
        );
        self.target_address(bases, target, r.addend).map(Some)
    }
}
