//! How large `__unwind_info` can be, known once atoms are placed in their
//! output sections and before any address is. Discovery reserves two
//! entries for every live compact-unwind record and two more for every FDE,
//! so a link whose functions have both (every Rust function does) reserves
//! four entries for what is one, or two at a gap. Here the same entries are
//! found by place: a function's start, and its end where nothing starts
//! there, each with the encoding relocation will give it, so that runs of
//! one encoding fold as [`bald_macho_unwind_table::encode_compressed`] folds
//! them. Whatever cannot be read counts against the bound: an entry that
//! cannot be placed, an encoding that cannot be known, a fold that might
//! not happen. The result never falls below what
//! `bald_macho_unwind_write::write_unwind_info` encodes.

use bald_binary_read::{read_u32_le, read_u64_le};
use bald_macho_core::{Arch64, MachoPlacements};
use bald_macho_ids::{AtomId, InputSectionId, InputSymbolId, ObjectId, PersonalityId, SymbolId};
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_names::{ObjectNames, SymbolKey};
use bald_macho_types::{
    ARM64_RELOC_SUBTRACTOR, RelocationInfo, SectionKind, UNWIND_HAS_LSDA, UNWIND_IS_NOT_FUNCTION_START,
    UNWIND_MODE_MASK, UNWIND_PERSONALITY_MASK, UNWIND_PERSONALITY_SHIFT, X86_64_RELOC_SUBTRACTOR,
};
use bald_macho_unwind_table::Counts;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// `*_RELOC_UNSIGNED`, 0 on both arm64 and x86-64.
const UNSIGNED: u8 = 0;

/// A place in the image: an output section's index above an offset in it.
type Place = u64;

fn place(out_sec: usize, offset: u64) -> Option<Place> {
    (offset < 1 << 40 && out_sec < 1 << 23).then_some(((out_sec as u64) << 40) | offset)
}

/// How an entry's encoding is known.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// Exactly, and it may fold into an equal neighbour.
    Fold,
    /// Exactly, but it keeps its own start: it has an LSDA, or reads
    /// its own function (x86-64's stack-indirect frames).
    Keep,
    /// Not before relocation (a DWARF entry carries its FDE's offset):
    /// counted as an encoding of its own that folds with nothing.
    Unique,
    /// A function's end: encoding 0, which another function's start at
    /// the same place replaces.
    End,
}

#[derive(Clone, Copy)]
struct Entry {
    at: Place,
    encoding: u32,
    kind: Kind,
}

/// What the bound reads besides the objects: their placement, which atoms
/// fold into others, and the personalities' indexes.
pub struct Inputs<'a, 'link> {
    pub arch: Arch64,
    pub objects: &'a [MachoObject<'link>],
    pub placements: &'a MachoPlacements,
    pub folds: &'a FxHashMap<AtomId, AtomId>,
    pub object_names: &'a ObjectNames,
    pub personality_indices: &'a FxHashMap<SymbolKey, PersonalityId>,
}

/// Upper bounds on what `bald_macho_unwind_write::write_unwind_info` encodes for `inputs`,
/// in an image whose entries span at most `span` bytes, with
/// `personalities` personalities.
pub fn counts(par: &bald_par::Par, inputs: &Inputs<'_, '_>, span: u64, personalities: usize) -> Counts {
    let subtractor = match inputs.arch {
        Arch64::Arm64 => ARM64_RELOC_SUBTRACTOR,
        Arch64::X86_64 => X86_64_RELOC_SUBTRACTOR,
    };
    let objects: Vec<Object> = par
        .iter(inputs.objects)
        .enumerate()
        .map(|(index, object)| {
            Bounder { inputs, object, object_id: ObjectId::from_usize_unchecked(index), subtractor }.object()
        })
        .collect();
    let unplaced: usize = objects.iter().map(|object| object.unplaced).sum();
    let lsdas = objects.iter().map(|object| object.lsdas).sum();
    let unique = objects.iter().flat_map(|object| &object.entries).filter(|entry| entry.kind == Kind::Unique).count();
    let known: FxHashSet<u32> = objects.iter().flat_map(|object| object.known.iter().copied()).collect();
    let encodings = known.len() + unique + unplaced;
    // Each object's code lies in one stretch of each section unless an
    // order interleaves them: then its runs add up to a bound on the
    // image's, an object's last entry at most one more than a neighbour's
    // first would fold. Otherwise fold the image's entries in place order.
    let mut stretches: Vec<(Place, Place, bool)> = objects.iter().flat_map(|object| object.stretches()).collect();
    stretches.sort_unstable();
    // Stretches may meet where one ends a function: the next one's start
    // replaces that end. Two starts at one place could fold differently.
    let apart = |a: &(Place, Place, bool), b: &(Place, Place, bool)| a.1 < b.0 || (a.1 == b.0 && a.2);
    let runs = if stretches.windows(2).all(|pair| apart(&pair[0], &pair[1])) {
        objects.iter().map(|object| runs(&object.entries)).sum()
    } else {
        let mut all: Vec<Entry> = objects.into_iter().flat_map(|object| object.entries).collect();
        par.sort_unstable_by_key(&mut all, |entry| entry.at);
        runs(&one_per_place(&all))
    };
    Counts { runs: runs + unplaced, encodings, lsdas, personalities, span }
}

/// How many entries `sorted`, one per place, fold into.
fn runs(sorted: &[Entry]) -> usize {
    let mut runs = 0;
    let mut head: Option<&Entry> = None;
    for entry in sorted {
        let folds = head.is_some_and(|head| {
            head.at >> 40 == entry.at >> 40
                && matches!(head.kind, Kind::Fold | Kind::End)
                && matches!(entry.kind, Kind::Fold | Kind::End)
                && head.encoding == entry.encoding
        });
        if !folds {
            runs += 1;
            head = Some(entry);
        }
    }
    runs
}

/// `sorted`, one entry per place: a function's start over an end there;
/// of differing starts, one whose encoding is not known.
fn one_per_place(sorted: &[Entry]) -> Vec<Entry> {
    let mut out: Vec<Entry> = Vec::with_capacity(sorted.len());
    for &entry in sorted {
        match out.last_mut() {
            Some(last) if last.at == entry.at => match (last.kind, entry.kind) {
                (_, Kind::End) => {}
                (Kind::End, _) => *last = entry,
                _ if last.kind == entry.kind && last.encoding == entry.encoding => {}
                _ => last.kind = Kind::Unique,
            },
            _ => out.push(entry),
        }
    }
    out
}

struct Bounder<'a, 'b, 'link> {
    inputs: &'a Inputs<'b, 'link>,
    object: &'a MachoObject<'link>,
    object_id: ObjectId,
    subtractor: u8,
}

/// One object's entries, one per place, and the encodings they may have.
#[derive(Default)]
struct Object {
    entries: Vec<Entry>,
    known: Vec<u32>,
    /// Entries that could not be placed: each its own run and encoding.
    unplaced: usize,
    lsdas: usize,
}

impl Object {
    /// The first and last place of each section this object's entries are
    /// in, and whether the last ends a function: its entries are sorted,
    /// and a section's index tops a place.
    fn stretches(&self) -> Vec<(Place, Place, bool)> {
        let mut out: Vec<(Place, Place, bool)> = Vec::new();
        for entry in &self.entries {
            let end = entry.kind == Kind::End;
            match out.last_mut() {
                Some(last) if last.0 >> 40 == entry.at >> 40 => (last.1, last.2) = (entry.at, end),
                _ => out.push((entry.at, entry.at, end)),
            }
        }
        out
    }
}

impl Bounder<'_, '_, '_> {
    fn object(&self) -> Object {
        let mut object = Object::default();
        for section in &self.object.sections {
            if section.is_section(SectionKind::CompactUnwind) {
                self.records(section, &mut object);
            }
        }
        // A DWARF entry is not needed where a record's says anything.
        let mut covered: Vec<Place> = (object.entries.iter())
            .filter(|entry| {
                entry.kind != Kind::End && entry.encoding & !UNWIND_PERSONALITY_MASK & !UNWIND_HAS_LSDA != 0
            })
            .map(|entry| entry.at)
            .collect();
        covered.sort_unstable();
        for section in &self.object.sections {
            if section.is_section(SectionKind::EhFrame) {
                self.frames(section, &covered, &mut object);
            }
        }
        object.entries.sort_unstable_by_key(|entry| entry.at);
        object.entries = one_per_place(&object.entries);
        object.known.sort_unstable();
        object.known.dedup();
        object
    }

    /// Where `section`'s input address `address` is placed, `section`
    /// being an atom of this object.
    fn place_of(&self, section: InputSectionId, address: u64) -> Option<Place> {
        let input = self.object.sections.get(section.index())?;
        let within = address.checked_sub(input.addr)?;
        if within > input.size {
            return None;
        }
        let placement = self.inputs.placements.get(AtomId::new(self.object_id, section))?;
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

    fn dwarf(&self, encoding: u32) -> bool {
        encoding & UNWIND_MODE_MASK
            == match self.inputs.arch {
                Arch64::Arm64 => 0x0300_0000,
                Arch64::X86_64 => 0x0400_0000,
            }
    }

    fn records(&self, section: &MachoSection, object: &mut Object) {
        let bytes = self.object.section_bytes(section);
        let count = (section.size / 32) as usize;
        // Each record's function, personality and LSDA relocations.
        let mut function: Vec<Option<&RelocationInfo>> = vec![None; count];
        let mut personality: Vec<Option<&RelocationInfo>> = vec![None; count];
        let mut lsda = vec![false; count];
        for r in &section.relocs {
            let Ok(at) = usize::try_from(r.r_address) else { continue };
            let (record, field) = (at / 32, at % 32);
            if record < count {
                match field {
                    0 => function[record] = Some(r),
                    16 => personality[record] = Some(r),
                    24 => lsda[record] = true,
                    _ => {}
                }
            }
        }
        let mut pointer_symbol = self.object.pointer_symbols();
        for (record, relocation) in function.into_iter().enumerate() {
            let at = record * 32;
            let target = relocation.and_then(|r| self.target(r, read_u64_le(bytes, at)?));
            if let Some((atom, _)) = target {
                let atom = AtomId::new(self.object_id, atom);
                // A folded function takes its representative's record, and
                // a function that is not placed has none.
                if self.inputs.folds.contains_key(&atom) || self.inputs.placements.get(atom).is_none() {
                    continue;
                }
            }
            let length = read_u32_le(bytes, at + 8);
            // An empty function gets no entry.
            if length == Some(0) {
                continue;
            }
            object.lsdas += usize::from(lsda[record]);
            let (Some(start), Some(length), Some(encoding)) =
                (target.and_then(|(atom, address)| self.place_of(atom, address)), length, read_u32_le(bytes, at + 12))
            else {
                object.unplaced += 2;
                continue;
            };
            let mut encoding = encoding & !(UNWIND_IS_NOT_FUNCTION_START | UNWIND_HAS_LSDA | UNWIND_PERSONALITY_MASK);
            let mut kind = Kind::Fold;
            if let Some(r) = personality[record] {
                match self.personality(bytes, r, &mut pointer_symbol) {
                    Some(Some(index)) => encoding |= index << UNWIND_PERSONALITY_SHIFT,
                    Some(None) => {}
                    None => kind = Kind::Unique,
                }
            }
            if self.dwarf(encoding) {
                kind = Kind::Unique;
            }
            if kind != Kind::Unique {
                object.known.push(encoding);
                if lsda[record] {
                    // The LSDA may not resolve, leaving the entry without it.
                    encoding |= UNWIND_HAS_LSDA;
                    object.known.push(encoding);
                    kind = Kind::Keep;
                } else if !bald_macho_unwind_table::foldable(encoding, self.inputs.arch == Arch64::X86_64) {
                    kind = Kind::Keep;
                }
            }
            object.entries.push(Entry { at: start, encoding, kind });
            object.entries.push(Entry { at: start + u64::from(length), encoding: 0, kind: Kind::End });
            object.known.push(0);
        }
    }

    /// A record's personality index, 1-based, as relocation sets it:
    /// `Some(None)` where the personality has none, `None` where the record
    /// cannot be read (relocation then fails the link).
    fn personality(
        &self,
        bytes: &[u8],
        r: &RelocationInfo,
        pointer_symbol: &mut impl FnMut(&[u8], &RelocationInfo) -> Option<SymbolId>,
    ) -> Option<Option<u32>> {
        let symbol = pointer_symbol(bytes, r)?;
        let input_symbol = InputSymbolId::new(self.object_id, symbol);
        let name = self.inputs.object_names.get(input_symbol);
        let key = SymbolKey::new(name, input_symbol, self.object.symbols.get(symbol.index())?.is_ext());
        let Some(index) = self.inputs.personality_indices.get(&key) else { return Some(None) };
        let index = index.get().checked_add(1)?;
        (index <= UNWIND_PERSONALITY_MASK >> UNWIND_PERSONALITY_SHIFT).then_some(Some(index))
    }

    /// A DWARF-mode entry, and one at its end, for each FDE whose function
    /// no record of this object covers.
    fn frames(&self, section: &MachoSection, covered: &[Place], object: &mut Object) {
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
                // Encoding reads on past a terminator too.
                Ok(bald_eh_frame_read::Entry::Terminator { .. }) => continue,
                Err(_) => {
                    // Discovery counted every FDE of an unreadable section.
                    object.unplaced += 2 * fde_count(bytes);
                    return;
                }
            };
            if !record.is_fde() {
                continue;
            }
            match self.frame(section, bytes, record.offset() + 8, &pointers) {
                Some(Frame::Placed(start, length)) => {
                    if length != 0 && covered.binary_search(&start).is_err() {
                        object.entries.push(Entry { at: start, encoding: 0, kind: Kind::Unique });
                        object.entries.push(Entry { at: start + length, encoding: 0, kind: Kind::End });
                        object.known.push(0);
                    }
                }
                Some(Frame::Dead) => {}
                None => object.unplaced += 2,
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
        // `pc_begin` holds `plus - minus + value`, relative to the field.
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
        let atom_id = AtomId::new(self.object_id, atom);
        if self.inputs.folds.contains_key(&atom_id) {
            return None;
        }
        if self.inputs.placements.get(atom_id).is_none() {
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
