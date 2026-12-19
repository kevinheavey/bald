//! How many entries `__unwind_info` can hold, known once atoms are placed
//! in their output sections and before any address is. Discovery reserves
//! two entries for every live compact-unwind record and two more for every
//! FDE, so a link whose functions have both (every Rust function does)
//! reserves four entries for what is one, or two at a gap. Here the same
//! entries are found by place: a function's start, and its end where
//! nothing starts there. What cannot be read counts as discovery counted
//! it, so the result never falls below what [`crate::write_unwind_info`]
//! encodes.

use bald_binary_read::{read_u32_le, read_u64_le};
use bald_macho_core::{Arch64, MachoPlacements};
use bald_macho_ids::{AtomId, InputSectionId, ObjectId, SymbolId};
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_types::{
    ARM64_RELOC_SUBTRACTOR, RelocationInfo, SectionKind, UNWIND_HAS_LSDA, UNWIND_IS_NOT_FUNCTION_START,
    UNWIND_PERSONALITY_MASK, X86_64_RELOC_SUBTRACTOR,
};
use rayon::prelude::*;
use rustc_hash::FxHashMap;

/// `*_RELOC_UNSIGNED`, 0 on both arm64 and x86-64.
const UNSIGNED: u8 = 0;

/// A place in the image: an output section's index above an offset in it.
type Place = u64;

fn place(out_sec: usize, offset: u64) -> Option<Place> {
    (offset < 1 << 40 && out_sec < 1 << 23).then_some(((out_sec as u64) << 40) | offset)
}

/// Upper bounds on the entries and LSDAs [`crate::write_unwind_info`] writes
/// for `objects` as `placements` lay them out, folded atoms taking their
/// representative's record.
pub fn entry_bound(
    par: &bald_par::Par,
    arch: Arch64,
    objects: &[MachoObject<'_>],
    placements: &MachoPlacements,
    folds: &FxHashMap<AtomId, AtomId>,
) -> (usize, usize) {
    let subtractor = match arch {
        Arch64::Arm64 => ARM64_RELOC_SUBTRACTOR,
        Arch64::X86_64 => X86_64_RELOC_SUBTRACTOR,
    };
    par.iter(objects)
        .enumerate()
        .map(|(index, object)| {
            Bounder { object, object_id: ObjectId::from_usize_unchecked(index), placements, folds, subtractor }.count()
        })
        .reduce(|| (0, 0), |a, b| (a.0 + b.0, a.1 + b.1))
}

struct Bounder<'a, 'link> {
    object: &'a MachoObject<'link>,
    object_id: ObjectId,
    placements: &'a MachoPlacements,
    folds: &'a FxHashMap<AtomId, AtomId>,
    subtractor: u8,
}

/// One object's entries: where each starts, whether it says anything (a
/// DWARF entry is not needed where one does), and where each function ends.
#[derive(Default)]
struct Places {
    starts: Vec<(Place, bool)>,
    ends: Vec<Place>,
    /// Entries counted as discovery does, for what could not be placed.
    unplaced: usize,
    lsdas: usize,
}

impl Bounder<'_, '_> {
    fn count(&self) -> (usize, usize) {
        let mut places = Places::default();
        for section in &self.object.sections {
            if section.is_section(SectionKind::CompactUnwind) {
                self.records(section, &mut places);
            }
        }
        let mut covered: Vec<Place> = (places.starts.iter()).filter(|&&(_, says)| says).map(|&(at, _)| at).collect();
        covered.sort_unstable();
        for section in &self.object.sections {
            if section.is_section(SectionKind::EhFrame) {
                self.frames(section, &covered, &mut places);
            }
        }
        // One entry per place: a function's own start wins over another's
        // end there, and repeats keep the first.
        let mut all: Vec<Place> = places.starts.iter().map(|&(at, _)| at).chain(places.ends).collect();
        all.sort_unstable();
        all.dedup();
        (all.len() + places.unplaced, places.lsdas)
    }

    /// Where `section`'s input address `address` is placed, `section`
    /// being an atom of this object.
    fn place_of(&self, section: InputSectionId, address: u64) -> Option<Place> {
        let input = self.object.sections.get(section.index())?;
        let within = address.checked_sub(input.addr)?;
        if within > input.size {
            return None;
        }
        let placement = self.placements.get(AtomId::new(self.object_id, section))?;
        place(placement.out_sec.index(), placement.offset.checked_add(within)?)
    }

    /// A pointer field's target atom and input address, as the pointer
    /// relocation `r` and the field's `value` name it.
    fn target(&self, r: &RelocationInfo, value: u64) -> Option<(InputSectionId, u64)> {
        if r.is_extern() {
            let symbol = SymbolId::from_raw(r.symbolnum());
            let nlist = self.object.symbols.get(symbol.index())?;
            if !nlist.is_defined_sect() {
                return None;
            }
            Some((*self.object.sym_sect.get(symbol.index())?, nlist.n_value.wrapping_add(value)))
        } else {
            Some((InputSectionId::from_macho_ordinal(r.symbolnum())?, value))
        }
    }

    fn records(&self, section: &MachoSection, places: &mut Places) {
        let bytes = self.object.section_bytes(section);
        let count = (section.size / 32) as usize;
        // Each record's function and LSDA relocations, by field.
        let mut function: Vec<Option<&RelocationInfo>> = vec![None; count];
        let mut lsda = vec![false; count];
        for r in &section.relocs {
            let Ok(at) = usize::try_from(r.r_address) else { continue };
            let (record, field) = (at / 32, at % 32);
            if record < count {
                match field {
                    0 => function[record] = Some(r),
                    24 => lsda[record] = true,
                    _ => {}
                }
            }
        }
        for (record, relocation) in function.into_iter().enumerate() {
            let at = record * 32;
            let target = relocation.and_then(|r| self.target(r, read_u64_le(bytes, at)?));
            if let Some((atom, _)) = target
                && self.folds.contains_key(&AtomId::new(self.object_id, atom))
            {
                continue;
            }
            // A function that is not placed has no entry.
            if let Some((atom, _)) = target
                && self.placements.get(AtomId::new(self.object_id, atom)).is_none()
            {
                continue;
            }
            let (Some(start), Some(length), Some(encoding)) = (
                target.and_then(|(atom, address)| self.place_of(atom, address)),
                read_u32_le(bytes, at + 8),
                read_u32_le(bytes, at + 12),
            ) else {
                places.unplaced += 2;
                places.lsdas += usize::from(lsda[record]);
                continue;
            };
            let encoding = encoding & !(UNWIND_IS_NOT_FUNCTION_START | UNWIND_HAS_LSDA | UNWIND_PERSONALITY_MASK);
            places.lsdas += usize::from(lsda[record]);
            places.starts.push((start, encoding != 0));
            places.ends.push(start + u64::from(length));
        }
    }

    /// A DWARF-mode entry, and one at its end, for each FDE whose function
    /// no record of this object covers.
    fn frames(&self, section: &MachoSection, covered: &[Place], places: &mut Places) {
        let bytes = self.object.section_bytes(section);
        let mut pointers: FxHashMap<usize, (Option<&RelocationInfo>, Option<&RelocationInfo>)> = FxHashMap::default();
        for r in &section.relocs {
            let Ok(at) = usize::try_from(r.r_address) else { continue };
            let pair = pointers.entry(at).or_default();
            match r.r_type() {
                t if t == self.subtractor => pair.0 = Some(r),
                UNSIGNED => pair.1 = Some(r),
                _ => {}
            }
        }
        for entry in bald_eh_frame_read::records(bytes, bald_binary_read::endian::Endian::Little) {
            let record = match entry {
                Ok(bald_eh_frame_read::Entry::Record(record)) => record,
                Ok(bald_eh_frame_read::Entry::Terminator { .. }) => break,
                Err(_) => {
                    // Discovery counted every FDE of an unreadable section.
                    places.unplaced += 2 * fde_count(bytes);
                    return;
                }
            };
            if !record.is_fde() {
                continue;
            }
            match self.frame(section, bytes, record.offset() + 8, &pointers) {
                Some(Frame::Placed(start, length)) => {
                    if covered.binary_search(&start).is_err() {
                        places.starts.push((start, true));
                        places.ends.push(start + length);
                    }
                }
                Some(Frame::Dead) => {}
                None => places.unplaced += 2,
            }
        }
    }

    /// The function an FDE's `pc_begin` field at `at` names, and its length.
    fn frame(
        &self,
        section: &MachoSection,
        bytes: &[u8],
        at: usize,
        pointers: &FxHashMap<usize, (Option<&RelocationInfo>, Option<&RelocationInfo>)>,
    ) -> Option<Frame> {
        let &(Some(minus), Some(plus)) = pointers.get(&at)? else { return None };
        let width = plus.field_width();
        let read = |at: usize| match width {
            8 => read_u64_le(bytes, at),
            4 => read_u32_le(bytes, at).map(|value| value as i32 as i64 as u64),
            _ => None,
        };
        let (value, length) = (read(at)?, read(at + width)?);
        // `pc_begin` holds `plus - minus + value`: the subtracted side must
        // be the field itself for the target to be `plus + value`.
        let field = section.addr.checked_add(at as u64)?;
        let (minus_atom, minus_address) = self.target(minus, 0)?;
        let (atom, address) = if minus.is_extern() {
            let (atom, address) = self.target(plus, value)?;
            (atom, address.wrapping_sub(minus_address).wrapping_add(field))
        } else {
            // A section-based pair holds `target - field` in input
            // addresses, the field's section subtracted.
            let atom = self.target(plus, 0)?.0;
            (atom, field.wrapping_add(value))
        };
        if !minus.is_extern() && !std::ptr::eq(self.object.sections.get(minus_atom.index())?, section) {
            return None;
        }
        if self.folds.contains_key(&AtomId::new(self.object_id, atom)) {
            return None;
        }
        if self.placements.get(AtomId::new(self.object_id, atom)).is_none() {
            return Some(Frame::Dead);
        }
        Some(Frame::Placed(self.place_of(atom, address)?, length))
    }
}

fn fde_count(bytes: &[u8]) -> usize {
    bald_eh_frame_read::records(bytes, bald_binary_read::endian::Endian::Little)
        .map_while(Result::ok)
        .filter(|entry| matches!(entry, bald_eh_frame_read::Entry::Record(record) if record.is_fde()))
        .count()
}

enum Frame {
    Placed(Place, u64),
    /// Its function is not placed: the FDE names no code.
    Dead,
}
