use anyhow::{Context, Result};
use bald_error::implementation::integer_context as int_context;
use bald_macho_atom_lookup::AtomLookup;
use bald_macho_commands::out_sec_number;
use bald_macho_core::{MachoPlacements, OutSec};
use bald_macho_ids::{AtomId, InputSectionId, ObjectId, OutputSectionId};
use bald_macho_input::MachoObject;
use std::cell::OnceCell;

/// An object's input addresses, for the several stabs that name each of its
/// atoms: nothing is indexed before the first.
pub struct InputAddresses<'a> {
    atoms: AtomLookup<'a>,
    overflow: OnceCell<Option<usize>>,
    /// Where the empty sections are, in address order.
    empty: OnceCell<Vec<(u64, usize)>>,
}

impl<'a> InputAddresses<'a> {
    pub fn new(object: &'a MachoObject<'a>) -> Self {
        Self { atoms: AtomLookup::new(object), overflow: OnceCell::new(), empty: OnceCell::new() }
    }

    /// The first non-empty section holding `value`.
    pub fn atom(&self, value: u64) -> Option<InputSectionId> {
        self.atoms.section_containing(value)
    }

    /// A section holding the address wins over an empty one starting there;
    /// an empty section holds only its own start.
    fn holder(&self, value: u64) -> Result<Option<usize>> {
        let holder = self.atom(value).map(|section| section.index());
        let overflow = self.overflow.get_or_init(|| {
            self.atoms.sections.iter().position(|section| section.addr.checked_add(section.size).is_none())
        });
        if overflow.is_some_and(|overflow| holder.is_none_or(|holder| overflow <= holder)) {
            return Err(anyhow::anyhow!("Mach-O input section address range overflows u64"));
        }
        if holder.is_some() {
            return Ok(holder);
        }
        let empty = self.empty.get_or_init(|| {
            let mut empty: Vec<_> = (self.atoms.sections.iter().enumerate())
                .filter(|(_, section)| section.size == 0)
                .map(|(index, section)| (section.addr, index))
                .collect();
            empty.sort_unstable();
            empty
        });
        let first = empty.partition_point(|&(address, _)| address < value);
        Ok(empty.get(first).filter(|&&(address, _)| address == value).map(|&(_, index)| index))
    }

    pub fn translate(
        &self,
        placements: &MachoPlacements,
        out_secs: &[OutSec],
        sec_order: &[OutputSectionId],
        object_id: ObjectId,
        value: u64,
    ) -> Result<Option<(u8, u64)>> {
        let Some(section_index) = self.holder(value)? else {
            return Ok(None);
        };
        let section = &self.atoms.sections[section_index];
        let Some(placement) =
            placements.get(AtomId::new(object_id, InputSectionId::from_usize_unchecked(section_index)))
        else {
            return Ok(None);
        };
        let output =
            out_secs.get(placement.out_sec.index()).context("Mach-O placement references a missing output section")?;
        let address = output
            .addr
            .checked_add(placement.offset)
            .and_then(|address| address.checked_add(value - section.addr))
            .context("Mach-O translated symbol address overflows u64")?;
        Ok(Some((
            u8::try_from(out_sec_number(sec_order, placement.out_sec))
                .map_err(|e| int_context(e, "Mach-O section number exceeds u8"))?,
            address,
        )))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_macho_input::MachoSection;

    /// The scan this index replaces.
    fn scan(sections: &[MachoSection], value: u64) -> Result<Option<usize>, ()> {
        let mut holder = None;
        for (index, section) in sections.iter().enumerate() {
            let end = section.addr.checked_add(section.size).ok_or(())?;
            if (section.addr..end).contains(&value) {
                return Ok(Some(index));
            }
            if section.size == 0 && value == section.addr && holder.is_none() {
                holder = Some(index);
            }
        }
        Ok(holder)
    }

    #[test]
    fn an_address_has_the_holder_a_scan_finds() {
        let mut state = 7u64;
        let mut random = move |below: u64| {
            state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (state >> 33) % below
        };
        for round in 0..3000 {
            let base = if round % 3 == 0 { u64::MAX - 24 } else { 0 };
            let mut object = MachoObject::empty(bald_macho_types::CPU_TYPE_ARM64);
            for _ in 0..random(10) {
                let mut section = MachoObject::empty(bald_macho_types::CPU_TYPE_ARM64).sections.remove(0);
                (section.addr, section.size) = (base + random(20), random(4) * random(3));
                object.sections.push(section);
            }
            let addresses = InputAddresses::new(&object);
            for value in (0..=24).map(|at| base + at) {
                assert_eq!(addresses.holder(value).map_err(drop), scan(&object.sections, value), "{value:#x}");
            }
        }
    }
}
