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
//! `bald_macho_unwind_write::unwind_info` encodes.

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

/// What the records are read with besides the objects: which atoms are placed
/// and which fold into others, and the personalities' indexes.
pub struct Inputs<'a, 'link> {
    pub arch: Arch64,
    pub objects: &'a [MachoObject<'link>],
    pub placements: &'a MachoPlacements,
    pub folds: &'a bald_macho_folds::Folds,
    pub object_names: &'a ObjectNames,
    pub personality_indices: &'a FxHashMap<SymbolKey, PersonalityId>,
}

/// The functions that every object's unwind records and FDEs describe. Reading
/// them is most of the work, and branch thunks move atoms several times.
pub struct Functions(Vec<Object>);

impl Functions {
    pub fn read(par: &bald_par::Par, inputs: &Inputs<'_, '_>) -> Self {
        let subtractor = match inputs.arch {
            Arch64::Arm64 => ARM64_RELOC_SUBTRACTOR,
            Arch64::X86_64 => X86_64_RELOC_SUBTRACTOR,
        };
        let objects = (par.iter(inputs.objects).enumerate())
            .map(|(index, object)| {
                Reader { inputs, object, object_id: ObjectId::from_usize_unchecked(index), subtractor }.object()
            })
            .collect();
        Self(objects)
    }

    /// Upper bounds on what `bald_macho_unwind_write::unwind_info`
    /// encodes with the atoms at `placements`, the same ones placed as when
    /// they were read, in an image whose entries span at most `span` bytes,
    /// with `personalities` personalities.
    pub fn counts(&self, par: &bald_par::Par, placements: &MachoPlacements, span: u64, personalities: usize) -> Counts {
        let objects = &self.0;
        // Each object's code lies in one stretch of each section unless an
        // order interleaves them: then its runs add up to a bound on the
        // image's, an object's last entry at most one more than a neighbour's
        // first would fold. Otherwise fold the image's entries in place order.
        let alone: Vec<Alone> = (par.iter(objects).enumerate())
            .with_min_len(16)
            .map(|(index, object)| {
                let mut entries = Vec::new();
                let unplaced = object.place(ObjectId::from_usize_unchecked(index), placements, &mut entries);
                entries.sort_unstable_by_key(|entry| entry.at);
                one_per_place(&mut entries);
                Alone {
                    runs: runs(&entries),
                    unique: entries.iter().filter(|entry| entry.kind == Kind::Unique).count(),
                    unplaced: object.unplaced + unplaced,
                    stretches: stretches(&entries),
                }
            })
            .collect();
        let unplaced: usize = alone.iter().map(|object| object.unplaced).sum();
        let unique: usize = alone.iter().map(|object| object.unique).sum();
        let lsdas = objects.iter().map(|object| object.lsdas).sum();
        let known: FxHashSet<u32> = objects.iter().flat_map(|object| object.known.iter().copied()).collect();
        let encodings = known.len() + unique + unplaced;
        let mut stretches: Vec<Stretch> = alone.iter().flat_map(|object| object.stretches.iter().copied()).collect();
        par.sort_unstable(&mut stretches);
        // Stretches may meet where one ends a function: the next one's start
        // replaces that end. Two starts at one place could fold differently.
        let apart = |a: &Stretch, b: &Stretch| a.1 < b.0 || (a.1 == b.0 && a.2);
        let runs = if stretches.windows(2).all(|pair| apart(&pair[0], &pair[1])) {
            alone.iter().map(|object| object.runs).sum()
        } else {
            let mut all = Vec::new();
            for (index, object) in objects.iter().enumerate() {
                object.place(ObjectId::from_usize_unchecked(index), placements, &mut all);
            }
            par.sort_unstable_by_key(&mut all, |entry| entry.at);
            one_per_place(&mut all);
            runs(&all)
        };
        Counts { runs: runs + unplaced, encodings, lsdas, personalities, span }
    }
}

/// The first and last place of an object's entries in a section, and whether
/// the last ends a function.
type Stretch = (Place, Place, bool);

/// What an object's entries come to by themselves.
struct Alone {
    runs: usize,
    unique: usize,
    unplaced: usize,
    stretches: Vec<Stretch>,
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

/// Leave one entry per place in `sorted`: a function's start over an end
/// there; of differing starts, one whose encoding is not known.
fn one_per_place(sorted: &mut Vec<Entry>) {
    sorted.dedup_by(|entry, last| {
        let same = entry.at == last.at;
        if same {
            match (last.kind, entry.kind) {
                (_, Kind::End) => {}
                (Kind::End, _) => *last = *entry,
                _ if last.kind == entry.kind && last.encoding == entry.encoding => {}
                _ => last.kind = Kind::Unique,
            }
        }
        same
    });
}

/// `entries` are sorted, and a section's index tops a place.
fn stretches(entries: &[Entry]) -> Vec<Stretch> {
    let mut out: Vec<Stretch> = Vec::new();
    for entry in entries {
        let end = entry.kind == Kind::End;
        match out.last_mut() {
            Some(last) if last.0 >> 40 == entry.at >> 40 => (last.1, last.2) = (entry.at, end),
            _ => out.push((entry.at, entry.at, end)),
        }
    }
    out
}

/// A function, `within` bytes into an atom.
struct Function {
    atom: InputSectionId,
    kind: Kind,
    encoding: u32,
    within: u64,
    length: u64,
}

/// One object's functions, and the encodings their entries may have.
#[derive(Default)]
struct Object {
    functions: Vec<Function>,
    known: Vec<u32>,
    /// Entries that could not be placed: each its own run and encoding.
    unplaced: usize,
    lsdas: usize,
}

impl Object {
    /// Add an entry for each function's start and end. Returns how many
    /// could not be placed.
    fn place(&self, id: ObjectId, placements: &MachoPlacements, entries: &mut Vec<Entry>) -> usize {
        entries.reserve(2 * self.functions.len());
        let before = entries.len();
        for &Function { atom, kind, encoding, within, length } in &self.functions {
            let start = placements
                .get(AtomId::new(id, atom))
                .and_then(|atom| place(atom.out_sec.index(), atom.offset.checked_add(within)?));
            if let Some(at) = start {
                entries.push(Entry { at, encoding, kind });
                entries.push(Entry { at: at.saturating_add(length), encoding: 0, kind: Kind::End });
            }
        }
        2 * self.functions.len() - (entries.len() - before)
    }
}

struct Reader<'a, 'b, 'link> {
    inputs: &'a Inputs<'b, 'link>,
    object: &'a MachoObject<'link>,
    object_id: ObjectId,
    subtractor: u8,
}

impl Reader<'_, '_, '_> {
    fn object(&self) -> Object {
        let mut object = Object::default();
        for section in &self.object.sections {
            if section.is_section(SectionKind::CompactUnwind) {
                self.records(section, &mut object);
            }
        }
        // A DWARF entry is not needed where a record's says anything.
        let mut covered: Vec<(InputSectionId, u64)> = (object.functions.iter())
            .filter(|function| function.encoding & !UNWIND_PERSONALITY_MASK & !UNWIND_HAS_LSDA != 0)
            .map(|function| (function.atom, function.within))
            .collect();
        if !covered.is_sorted() {
            covered.sort_unstable();
        }
        for section in &self.object.sections {
            if section.is_section(SectionKind::EhFrame) {
                self.frames(section, &covered, &mut object);
            }
        }
        object.known.sort_unstable();
        object.known.dedup();
        object
    }

    /// How far into `section`, an atom of this object, its input address
    /// `address` is.
    fn within(&self, section: InputSectionId, address: u64) -> Option<u64> {
        let input = self.object.sections.get(section.index())?;
        address.checked_sub(input.addr).filter(|&within| within <= input.size)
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
        let mut pointer_symbols = bald_macho_input::PointerSymbols::default();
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
            let (Some((atom, within)), Some(length), Some(encoding)) = (
                target.and_then(|(atom, address)| Some((atom, self.within(atom, address)?))),
                length,
                read_u32_le(bytes, at + 12),
            ) else {
                object.unplaced += 2;
                continue;
            };
            let mut encoding = encoding & !(UNWIND_IS_NOT_FUNCTION_START | UNWIND_HAS_LSDA | UNWIND_PERSONALITY_MASK);
            let mut kind = Kind::Fold;
            if let Some(r) = personality[record] {
                match self.personality(bytes, r, &mut pointer_symbols) {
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
            object.functions.push(Function { atom, kind, encoding, within, length: length.into() });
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
        pointer_symbols: &mut bald_macho_input::PointerSymbols,
    ) -> Option<Option<u32>> {
        let symbol = pointer_symbols.find(self.object, bytes, r)?;
        let input_symbol = InputSymbolId::new(self.object_id, symbol);
        let name = self.inputs.object_names.get(input_symbol);
        let key = SymbolKey::new(name, input_symbol, self.object.symbols.get(symbol.index())?.is_ext());
        let Some(index) = self.inputs.personality_indices.get(&key) else { return Some(None) };
        let index = index.get().checked_add(1)?;
        (index <= UNWIND_PERSONALITY_MASK >> UNWIND_PERSONALITY_SHIFT).then_some(Some(index))
    }

    /// A DWARF-mode entry, and one at its end, for each FDE whose function
    /// no record of this object covers.
    fn frames(&self, section: &MachoSection, covered: &[(InputSectionId, u64)], object: &mut Object) {
        let bytes = self.object.section_bytes(section);
        let mut pointers: Vec<(usize, u32)> = (section.relocs.iter().zip(0..))
            .filter_map(|(r, index)| Some((usize::try_from(r.r_address).ok()?, index)))
            .collect();
        // Compilers write them last to first.
        if !pointers.is_sorted() {
            pointers.sort_unstable();
        }
        let mut pointers = pointers.into_iter().peekable();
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
            // The records are visited in address order too.
            let at = record.offset() + 8;
            while pointers.next_if(|&(pointer, _)| pointer < at).is_some() {}
            let mut pair = (None, None);
            while let Some((_, index)) = pointers.next_if(|&(pointer, _)| pointer == at) {
                let r = &section.relocs[index as usize];
                match r.r_type() {
                    t if t == self.subtractor => pair.0 = Some(r),
                    UNSIGNED => pair.1 = Some(r),
                    _ => {}
                }
            }
            // Before relocation, a length that is the distance between two
            // symbols is not in the field.
            let next = pointers.peek().map(|&(pointer, _)| pointer);
            let pair = pair.0.zip(pair.1).filter(|(_, plus)| next != Some(at + plus.field_width()));
            match pair.and_then(|pair| self.frame(section, bytes, at, pair)) {
                Some(Frame::Placed(atom, within, length)) => {
                    if length != 0 && covered.binary_search(&(atom, within)).is_err() {
                        object.functions.push(Function { atom, kind: Kind::Unique, encoding: 0, within, length });
                        object.known.push(0);
                    }
                }
                Some(Frame::Dead) => {}
                None => object.unplaced += 2,
            }
        }
    }

    /// The function that an FDE's `pc_begin` field at `at` names by a pair of
    /// relocations, and its length.
    fn frame(
        &self,
        section: &MachoSection,
        bytes: &[u8],
        at: usize,
        (minus, plus): (&RelocationInfo, &RelocationInfo),
    ) -> Option<Frame> {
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
        Some(Frame::Placed(atom, self.within(atom, address)?, length))
    }
}

fn fde_count(bytes: &[u8]) -> usize {
    bald_eh_frame_read::records(bytes, bald_binary_read::endian::Endian::Little)
        .map_while(Result::ok)
        .filter(|entry| matches!(entry, bald_eh_frame_read::Entry::Record(record) if record.is_fde()))
        .count()
}

enum Frame {
    /// So far into an atom, and so long.
    Placed(InputSectionId, u64, u64),
    /// Its function is not placed: the FDE names no code.
    Dead,
}
