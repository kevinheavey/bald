//! A proposed GOT entry must point to a selected definition, and the
//! page and offset instructions must actually address that slot. LLD can
//! keep one entry per symbol even after a direct relaxation.
use crate::{Contradiction, Error, Unsupported};
use bald_validate_elf::Elf;
use object::elf;
use std::collections::BTreeMap;

pub(super) struct Table {
    slots: BTreeMap<u64, (u64, bool)>,
    keep_relaxed: bool,
}

impl Table {
    pub fn read(image: &Elf<'_>, output: &[u8]) -> Result<Self, Error> {
        let mut table =
            Self { slots: BTreeMap::new(), keep_relaxed: image.sections.iter().any(|s| s.name == b".relro_padding") };
        let mut sections = image.sections.iter().filter(|s| s.name == b".got");
        let Some(got) = sections.next() else { return Ok(table) };
        if sections.next().is_some()
            || got.size == 0
            || !got.size.is_multiple_of(8)
            || (got.kind, got.flags, got.align, got.entsize, got.info, got.link) != (1, 3, 8, 0, 0, 0)
        {
            return Err("invalid static AArch64 GOT".into());
        }
        let relro = image.segments.iter().find(|p| p.kind == elf::PT_GNU_RELRO).ok_or("missing GOT protection")?;
        let start = (got.offset + got.size) as usize;
        let end = (relro.offset + relro.filesz) as usize;
        if output.get(start..end).is_none_or(|b| b.iter().any(|&v| v != 0)) {
            return Err("invalid static GOT padding".into());
        }
        for (i, &bytes) in got.data.as_chunks::<8>().0.iter().enumerate() {
            let target = u64::from_le_bytes(bytes);
            if table.slots.insert(target, (got.addr + i as u64 * 8, false)).is_some() {
                return Err(Contradiction(format!("duplicate GOT value {target:#x}")));
            }
        }
        Ok(table)
    }

    pub fn slot(&mut self, target: u64) -> Result<u64, Error> {
        let (addr, used) =
            self.slots.get_mut(&target).ok_or_else(|| Contradiction(format!("missing GOT pointer to {target:#x}")))?;
        *used = true;
        Ok(*addr)
    }

    pub fn relaxed(&mut self, target: u64) -> Result<(), Error> {
        if self.keep_relaxed {
            self.slot(target)?;
        }
        Ok(())
    }

    pub fn finish(self) -> Result<usize, Error> {
        if self.slots.values().any(|&(_, used)| !used) {
            return Err("unclaimed GOT slot".into());
        }
        Ok(self.slots.len())
    }
}

/// GOT address instructions may be interleaved. Check both fields against
/// the same slot, and pair by original symbol and register, not row ordinal.
#[derive(Default)]
pub(super) struct Pending(BTreeMap<(usize, u32), u64>);

impl Pending {
    pub fn check(
        &mut self,
        page: bool,
        symbol: usize,
        old: &[u8],
        new: &[u8],
        place: u64,
        slot: u64,
    ) -> Result<(), Error> {
        let before = u32::from_le_bytes(old.try_into().unwrap());
        let after = u32::from_le_bytes(new.try_into().unwrap());
        let correct = if page {
            let base = before & 31;
            if before & !31 != 0x9000_0000 || base == 31 || self.0.insert((symbol, base), slot).is_some() {
                return Err(Unsupported("expected GOT page".into()));
            }
            after & !0x60ff_ffe0 == before
                && (place & !0xfff).checked_add_signed(super::fields::page_delta(after)) == Some(slot & !0xfff)
        } else {
            if before & !0x3ff != 0xf940_0000 || self.0.remove(&(symbol, before >> 5 & 31)) != Some(slot) {
                return Err(Unsupported("expected matching GOT load".into()));
            }
            after & !0x003f_fc00 == before && u64::from((after >> 10) & 0xfff) * 8 == slot & 0xfff
        };
        if !correct {
            return Err(Contradiction(format!("GOT instruction at {place:#x}, expected slot {slot:#x}")));
        }
        Ok(())
    }

    pub fn finish(self) -> Result<(), Error> {
        if !self.0.is_empty() {
            return Err(Unsupported("GOT page without matching load".into()));
        }
        Ok(())
    }
}
