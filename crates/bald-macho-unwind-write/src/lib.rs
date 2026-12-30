use anyhow::{Result, bail};
use bald_binary_read::{read_u32_le, read_u64_le};
use bald_macho_name_map::NameMap;
use bald_par::Par;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

use bald_macho_core::{Arch64, Def, Imports, MachoPlacements, OutSec};
use bald_macho_ids::{AtomId, InputSectionId, InputSymbolId, ObjectId, OutputSectionId, PersonalityId, SymbolId};
use bald_macho_input::{MachoObject, MachoSection, PointerSymbols};
use bald_macho_names::{ObjectNames, SymbolKey};
use bald_macho_reloc_target::section_out_addr;
use bald_macho_types::{
    Nlist64, RelocationInfo, S_ATTR_PURE_INSTRUCTIONS, S_ATTR_SOME_INSTRUCTIONS, UNWIND_ARM64_MODE_DWARF,
    UNWIND_DWARF_OFFSET_MASK, UNWIND_HAS_LSDA, UNWIND_IS_NOT_FUNCTION_START, UNWIND_MODE_MASK, UNWIND_PERSONALITY_MASK,
    UNWIND_PERSONALITY_SHIFT, UNWIND_X86_64_MODE_DWARF,
};
use bald_macho_unwind::Fde;
use bald_macho_unwind_table::{UnwindEntry, encode, encode_compressed};

struct CuResolver<'a> {
    out_secs: &'a [OutSec],
    placements: &'a MachoPlacements,
    objects: &'a [MachoObject<'a>],
    object_index: ObjectId,
    bytes: &'a [u8],
    relocations: &'a FxHashMap<i64, RelocationInfo>,
    base: u64,
}

impl CuResolver<'_> {
    /// The relocation of the field at `field_off`. No section is as large as `i64` allows.
    #[inline(always)]
    fn relocation(&self, field_off: usize) -> Option<&RelocationInfo> {
        self.relocations.get(&(field_off as i64))
    }

    /// The atom a field's relocation reaches.
    fn atom(&self, field_off: usize) -> Option<InputSectionId> {
        let obj = &self.objects[self.object_index.index()];
        let r = self.relocation(field_off)?;
        if r.is_extern() {
            obj.sym_sect.get(r.symbolnum() as usize).copied()
        } else {
            InputSectionId::from_macho_ordinal(r.symbolnum())
        }
    }

    /// The atom of the function a record names, if it ends at `end`, the
    /// image offset the function does.
    fn fills(&self, field_off: usize, end: u64) -> Option<AtomId> {
        let atom = self.atom(field_off)?;
        let size = self.objects[self.object_index.index()].sections.get(atom.index())?.size;
        let start = section_out_addr(self.out_secs, self.placements, self.object_index, atom)?;
        (start.checked_add(size)?.checked_sub(self.base)? == end).then_some(AtomId::new(self.object_index, atom))
    }

    fn resolve(&self, field_off: usize) -> Option<u64> {
        let obj = &self.objects[self.object_index.index()];
        let r = self.relocation(field_off)?;
        if r.is_extern() {
            let symbol_id = SymbolId::from_raw(r.symbolnum());
            let sym = obj.symbols.get(symbol_id.index())?;
            return bald_macho_unwind::symbol_offset(sym, self.bytes, field_off, self.base, || {
                let sect = *obj.sym_sect.get(symbol_id.index())?;
                let out = section_out_addr(self.out_secs, self.placements, self.object_index, sect)?;
                Some((out, obj.sections.get(sect.index())?.addr))
            });
        }
        // Non-extern: the field holds the in-object address; rebase it into the
        // referenced section's output location.
        let field_val = read_u64_le(self.bytes, field_off)?;
        let sect = InputSectionId::from_macho_ordinal(r.symbolnum())?;
        let in_sec = obj.sections.get(sect.index())?;
        let out = section_out_addr(self.out_secs, self.placements, self.object_index, sect)?;
        let addr = out.checked_add(field_val.checked_sub(in_sec.addr)?)?;
        addr.checked_sub(self.base)
    }

    /// A field whose extern relocation names a symbol this object leaves
    /// undefined: the image offset of the global defining it. `None` when
    /// the field is not such a reference.
    fn global(&self, field_off: usize, globals: &NameMap<Def>, object_names: &ObjectNames) -> Result<Option<u64>> {
        let obj = &self.objects[self.object_index.index()];
        let Some(r) = self.relocation(field_off) else {
            return Ok(None);
        };
        let symbol_id = SymbolId::from_raw(r.symbolnum());
        let Some(symbol) = obj.symbols.get(symbol_id.index()).filter(|symbol| r.is_extern() && symbol.is_undef())
        else {
            return Ok(None);
        };
        let name = object_names.get(InputSymbolId::new(self.object_index, symbol_id));
        let resolved = match globals.get(&name) {
            Some(&Def::Section { obj: definer, sect, value }) => {
                let addend = read_u64_le(self.bytes, field_off);
                let in_sec = self.objects[definer.index()].sections.get(sect.index());
                section_out_addr(self.out_secs, self.placements, definer, sect).zip(in_sec).zip(addend).and_then(
                    |((out, in_sec), addend)| {
                        out.checked_add(value.checked_sub(in_sec.addr)?)?.checked_add(addend)?.checked_sub(self.base)
                    },
                )
            }
            _ => None,
        };
        match resolved {
            Some(offset) => Ok(Some(offset)),
            None => Err(self.undefined_lsda(symbol)),
        }
    }

    #[cold]
    fn undefined_lsda(&self, symbol: &Nlist64) -> anyhow::Error {
        let obj = &self.objects[self.object_index.index()];
        anyhow::anyhow!(
            "{}: compact-unwind LSDA {} is not defined in a section of the image",
            obj.name,
            String::from_utf8_lossy(obj.sym_name(symbol))
        )
    }
}

/// The compact-unwind mode that defers to an `__eh_frame` FDE.
fn dwarf_mode(arch: Arch64) -> u32 {
    match arch {
        Arch64::Arm64 => UNWIND_ARM64_MODE_DWARF,
        Arch64::X86_64 => UNWIND_X86_64_MODE_DWARF,
    }
}

/// A record's encoding with the bits that belong to the linker, whatever
/// the compiler left there: the personality's index from one, or zero, and
/// whether there is an LSDA.
#[inline(always)]
fn linked(encoding: u32, personality: u32, lsda: bool) -> u32 {
    let kept = encoding & RULES;
    let lsda = if lsda { UNWIND_HAS_LSDA } else { 0 };
    kept | (personality << UNWIND_PERSONALITY_SHIFT) | lsda
}

/// The bits of an encoding that say how to unwind.
const RULES: u32 = !(UNWIND_IS_NOT_FUNCTION_START | UNWIND_HAS_LSDA | UNWIND_PERSONALITY_MASK);

/// `encoding`, which defers to the FDE at `offset` in `__eh_frame`: its low
/// 24 bits, which the compiler leaves zero, hold the offset.
#[inline(always)]
fn deferred(encoding: u32, offset: u32) -> u32 {
    (encoding & !UNWIND_DWARF_OFFSET_MASK) | dwarf_offset_hint(offset)
}

fn dwarf_offset_hint(offset: u32) -> u32 {
    // With a zero hint, the unwinder searches from the start of __eh_frame.
    if offset <= UNWIND_DWARF_OFFSET_MASK { offset } else { 0 }
}

pub struct UnwindInfoInputs<'a> {
    pub arch: Arch64,
    pub unwind_sec: OutputSectionId,
    pub out_secs: &'a [OutSec],
    pub placements: &'a MachoPlacements,
    pub objects: &'a [MachoObject<'a>],
    pub imports: &'a Imports,
    pub object_names: &'a ObjectNames,
    pub personality_indices: &'a FxHashMap<SymbolKey, PersonalityId>,
    /// Each global's definition: an LSDA may live in another object.
    pub globals: &'a NameMap<Def>,
    /// Each FDE, sorted by function address, with one entry per address.
    pub fde_offsets: &'a [Fde],
    pub base: u64,
    /// Atoms placed at another's address: a losing weak copy, or an
    /// identical function. The atom they fold into brings its own record.
    pub folds: Option<&'a bald_macho_folds::Folds>,
    /// Fold runs and write compressed pages, as `bald_macho_unwind_bound::counts` sizes the
    /// section for; regular pages otherwise, which a patch can read back.
    pub compressed: bool,
    pub room: Room<'a>,
}

/// Where the room of an atom ends, in an image that keeps some after its
/// code: only padding lies between, so a function that fills its atom ends
/// there, which the next function's start replaces.
#[derive(Clone, Copy)]
pub enum Room<'a> {
    /// Something else may follow the code.
    Unknown,
    /// Each atom's reaches up to the next one in its output section, if
    /// that is `ordered`. Branch thunks follow those in `islands`.
    Placed { ordered: &'a [bool], islands: &'a FxHashSet<AtomId> },
    /// The address where it ends, for the atoms that have any.
    Slots(&'a FxHashMap<AtomId, u64>),
}

impl UnwindInfoInputs<'_> {
    fn room_end(&self, atom: AtomId) -> Option<u64> {
        match self.room {
            Room::Unknown => None,
            Room::Placed { ordered, islands } => {
                let placement = self.placements.get(atom)?;
                let section = &self.out_secs[placement.out_sec.index()];
                if !ordered[placement.out_sec.index()] || islands.contains(&atom) {
                    return None;
                }
                let next = section.parts.partition_point(|&(_, offset)| offset <= placement.offset);
                section.addr.checked_add(section.parts.get(next)?.1)
            }
            Room::Slots(ends) => ends.get(&atom).copied(),
        }
    }
}

/// The `__unwind_info` section from every object's `__compact_unwind`
/// records, which must fit what its output section reserves.
pub fn unwind_info(par: &bald_par::Par, inputs: &UnwindInfoInputs<'_>) -> Result<Vec<u8>> {
    let personalities = personalities(inputs)?;
    let (entries, end_off) = all_entries(par, inputs)?;
    let (entries, end_off) = complete_entries(par, inputs, entries, end_off);
    let blob = if inputs.compressed {
        encode_compressed(&entries, &personalities, end_off, inputs.arch == Arch64::X86_64)?
    } else {
        encode(&entries, &personalities, end_off)?
    };
    check_reserve(inputs, blob.len())?;
    Ok(blob)
}

/// The entries of all objects, and where the last function ends.
fn all_entries(par: &Par, inputs: &UnwindInfoInputs<'_>) -> Result<(Vec<UnwindEntry>, u32)> {
    // Each object's records resolve independently; concatenating them in
    // object order keeps the stable sort and first-wins dedup below exact.
    let per_object =
        par.iter(inputs.objects).enumerate().map(|(oi, _)| object_entries(inputs, oi)).collect::<Result<Vec<_>>>()?;
    let mut count = 0;
    for (entries, _) in &per_object {
        count += entries.len();
    }
    let mut all: Vec<UnwindEntry> = Vec::with_capacity(count);
    let mut end_off = 0u32;
    for (entries, end) in per_object {
        end_off = end_off.max(end);
        drop_met_end(&mut all, entries.first());
        all.extend(entries);
    }
    Ok((all, end_off))
}

/// Whether the section has room for `len` bytes.
fn check_reserve(inputs: &UnwindInfoInputs<'_>, len: usize) -> Result<()> {
    let Some(section) = inputs.out_secs.get(inputs.unwind_sec.index()) else {
        bail!("Mach-O unwind output-section index is out of range");
    };
    let reserved = section.extent.allocated();
    if len as u64 > reserved {
        bail!("Mach-O unwind section reserved {reserved} bytes, but encoding produced {len}");
    }
    Ok(())
}

/// Whether an entry says anything: encoding 0 without an LSDA is "no
/// unwind information", what the end of a function starts.
fn is_empty(entry: &UnwindEntry) -> bool {
    entry.encoding == 0 && entry.lsda_off.is_none()
}

/// Drop the end `entries` stops with where `next` starts: its entry would
/// replace that end. In layout order, the entries then stay sorted.
fn drop_met_end(entries: &mut Vec<UnwindEntry>, next: Option<&UnwindEntry>) {
    if let (Some(last), Some(next)) = (entries.last(), next)
        && last.func_off == next.func_off
        && is_empty(last)
        && !is_empty(next)
    {
        entries.pop();
    }
}

fn entry_key(entry: &UnwindEntry) -> u64 {
    (u64::from(entry.func_off) << 1) | u64::from(is_empty(entry))
}

/// How many entries [`mostly_repeats`] looks at.
const SAMPLE: usize = 256;

/// Whether entries from all over a long list often have the same key.
fn mostly_repeats(entries: &[UnwindEntry]) -> bool {
    let step = entries.len() / SAMPLE;
    let mut seen = FxHashSet::default();
    let mut at = 0;
    for _ in 0..SAMPLE {
        seen.insert(entry_key(&entries[at]));
        at += step;
    }
    seen.len() <= SAMPLE / 4 * 3
}

fn sort_entries(par: &Par, entries: &mut Vec<UnwindEntry>) {
    // ICF can leave thousands of records for just a few addresses. Remove
    // repeated keys before sorting, keeping exactly the first entry for each
    // key, as the stable sort would. Sample first so ordinary lists pay only
    // a bounded check instead of allocating a hash set for every function.
    if entries.len() >= 1024 && mostly_repeats(entries) {
        let mut seen = FxHashSet::default();
        entries.retain(|entry| seen.insert(entry_key(entry)));
    }
    // Stable, so the first entry for each key still leads its run.
    par.sort_by_key(entries, entry_key);
}

/// Every function's entry, sorted and one per address, from `entries` (the
/// compact-unwind records' and the encoding-0 entries at their ends), and
/// the new end offset.
///
/// A lookup takes the last entry at or before the pc, so a function without
/// an entry of its own would inherit the encoding, personality and LSDA of
/// the function before it. As ld64 and lld do, a function with only an FDE
/// gets a DWARF-mode entry naming it, and the end of each function starts
/// an encoding-0 entry, which the next function's own entry overrides where
/// they meet.
fn complete_entries(
    par: &Par,
    inputs: &UnwindInfoInputs<'_>,
    mut entries: Vec<UnwindEntry>,
    mut end_off: u32,
) -> (Vec<UnwindEntry>, u32) {
    // A function's own entry wins over the end of the one before it.
    // Folded functions share an address and each kept its own record; the
    // encoder needs strictly increasing offsets, and equivalent code has
    // equivalent unwind, so keep the first.
    sort_entries(par, &mut entries);
    if !inputs.fde_offsets.is_empty() {
        let mut next = 0;
        let mut added = Vec::new();
        add_dwarf_entries(inputs, &mut added, &mut end_off, |func_off| has_entry(&entries, &mut next, func_off));
        if !added.is_empty() {
            entries = merge(par, entries, added);
        }
    }
    finish(entries, end_off)
}

/// Whether a function at `func_off` has an entry of its own in the sorted `entries`. Those before `next` are at
/// lower offsets.
#[inline(always)]
fn has_entry(entries: &[UnwindEntry], next: &mut usize, func_off: u32) -> bool {
    while *next < entries.len() {
        let entry = &entries[*next];
        if entry.func_off >= func_off {
            return entry.func_off == func_off && !is_empty(entry);
        }
        *next += 1;
    }
    false
}

/// As [`complete_entries`] of `kept` followed by `added`, where `kept`,
/// an image's own entries, is already complete, sorted and one per address:
/// only `added` is completed and sorted, then merged in.
///
/// `kept` ended at `old_end`, implied by its sentinel: code there that no
/// added function covers has no unwind info, which an encoding-0 entry
/// says once entries follow it. An added function that starts before it
/// and grows or moves past it keeps its own encoding across it.
///
/// `added` starts with an encoding-0 entry at each range the patch freed:
/// the function before one may end there only by the entry it replaced.
pub fn complete_added(
    par: &bald_par::Par,
    inputs: &UnwindInfoInputs<'_>,
    kept: Vec<UnwindEntry>,
    mut added: Vec<UnwindEntry>,
    mut end_off: u32,
    old_end: u32,
) -> (Vec<UnwindEntry>, u32) {
    let mut covered: Vec<u32> = (added.iter()).filter(|entry| !is_empty(entry)).map(|entry| entry.func_off).collect();
    covered.sort_unstable();
    let kept_covers = |func_off: u32| {
        (kept.binary_search_by_key(&func_off, |entry| entry.func_off)).is_ok_and(|index| !is_empty(&kept[index]))
    };
    add_dwarf_entries(inputs, &mut added, &mut end_off, |func_off| {
        covered.binary_search(&func_off).is_ok() || kept_covers(func_off)
    });
    // Each function adds its entry, then the encoding-0 one at its end.
    let spans_old_end = added.windows(2).any(|pair| {
        !is_empty(&pair[0]) && is_empty(&pair[1]) && pair[0].func_off < old_end && pair[1].func_off > old_end
    });
    if !spans_old_end {
        added.insert(0, UnwindEntry { func_off: old_end, encoding: 0, lsda_off: None });
    }
    let entries = merge(par, kept, added);
    finish(entries, end_off)
}

/// `kept`, sorted, and `added`, in the order a stable sort of the two
/// would leave them: a kept entry before an added one of the same key.
fn merge(par: &Par, kept: Vec<UnwindEntry>, mut added: Vec<UnwindEntry>) -> Vec<UnwindEntry> {
    if added.is_empty() {
        return kept;
    }
    sort_entries(par, &mut added);
    // A small patch often changes a handful of entries in a table of
    // hundreds of thousands. Make room from the end, moving each run
    // once. Equal keys from kept precede the new ones, even on ties.
    if added.len() <= kept.len() / 32 {
        let mut kept = kept;
        let mut end = kept.len();
        kept.resize(end + added.len(), added[0]);
        while let Some(entry) = added.pop() {
            let i = added.len();
            let key = entry_key(&entry);
            let at = kept[..end].partition_point(|old| entry_key(old) <= key);
            kept.copy_within(at..end, at + i + 1);
            kept[at + i] = entry;
            end = at;
        }
        return kept;
    }
    let mut entries = Vec::with_capacity(kept.len() + added.len());
    let mut added = added.into_iter().peekable();
    merge_prefix(kept, &mut added, |entry| entries.push(entry));
    entries.extend(added);
    entries
}

#[inline(always)]
fn merge_prefix(
    kept: impl IntoIterator<Item = UnwindEntry>,
    added: &mut std::iter::Peekable<impl Iterator<Item = UnwindEntry>>,
    mut emit: impl FnMut(UnwindEntry),
) {
    for entry in kept {
        while let Some(next) = added.next_if(|next| entry_key(next) < entry_key(&entry)) {
            emit(next);
        }
        emit(entry);
    }
}

/// A DWARF-mode entry for each FDE of placed code that `covered` says has
/// no entry of its own, and the encoding-0 entry at its end.
fn add_dwarf_entries(
    inputs: &UnwindInfoInputs<'_>,
    entries: &mut Vec<UnwindEntry>,
    end_off: &mut u32,
    mut covered: impl FnMut(u32) -> bool,
) {
    let &UnwindInfoInputs { arch, out_secs, fde_offsets, base, .. } = inputs;
    let code = |address: u64| {
        out_secs.iter().any(|section| {
            section.flags & (S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS) != 0
                && (section.addr..section.addr + section.extent.allocated()).contains(&address)
        })
    };
    for fde in fde_offsets {
        // An FDE of a function that was not placed names no code, and an
        // empty function has none.
        if fde.length == 0 || !code(fde.address) {
            continue;
        }
        let Some(func_off) = (fde.address.checked_sub(base)).and_then(|o| u32::try_from(o).ok()) else {
            continue;
        };
        if covered(func_off) {
            continue;
        }
        entries.push(UnwindEntry { func_off, encoding: deferred(dwarf_mode(arch), fde.offset), lsda_off: None });
        if let Some(end) = u32::try_from(fde.length).ok().and_then(|length| func_off.checked_add(length)) {
            *end_off = (*end_off).max(end);
            entries.push(UnwindEntry { func_off: end, encoding: 0, lsda_off: None });
        }
    }
}

#[inline(always)]
fn keep(entry: &UnwindEntry, end_off: u32) -> bool {
    entry.func_off < end_off || !is_empty(entry)
}

/// Sorted `entries`, one per address, the first of each, and one for each
/// run without unwind information; nothing past the last function.
fn finish(mut entries: Vec<UnwindEntry>, end_off: u32) -> (Vec<UnwindEntry>, u32) {
    let kept = compact(&mut entries, end_off);
    entries.truncate(kept);
    (entries, end_off)
}

/// Move the entries that [`finish`] keeps to the front, and count them.
fn compact(entries: &mut [UnwindEntry], end_off: u32) -> usize {
    let mut last: Option<UnwindEntry> = None;
    let mut kept = 0;
    let mut at = 0;
    while at < entries.len() {
        let entry = entries[at];
        at += 1;
        if !repeats(&entry, last) {
            last = Some(entry);
            if keep(&entry, end_off) {
                entries[kept] = entry;
                kept += 1;
            }
        }
    }
    kept
}

/// Whether the entry before already says what `entry` does.
#[inline(always)]
fn repeats(entry: &UnwindEntry, last: Option<UnwindEntry>) -> bool {
    match last {
        Some(last) => entry.func_off == last.func_off || is_empty(entry) && is_empty(&last),
        None => false,
    }
}

/// The personality array: the image offset of each discovered
/// personality's GOT slot, by its index.
fn personalities(inputs: &UnwindInfoInputs<'_>) -> Result<Vec<u32>> {
    let &UnwindInfoInputs { imports, personality_indices: pers_idx, base, .. } = inputs;
    // The slot is the import GOT's for a
    // dylib's personality, the local GOT's for one defined here.
    let mut personalities = vec![0u32; pers_idx.len()];
    for (key, &i) in pers_idx {
        let slot = match key {
            SymbolKey::Name(name) => imports.got.get(name).or_else(|| imports.local_got.get(name)),
            SymbolKey::Local(symbol) => imports.local_got_symbol.get(symbol),
        };
        if let Some(&slot) = slot {
            let Some(offset) = slot.checked_sub(base) else {
                bail!("Mach-O compact-unwind personality precedes the image base");
            };
            let Ok(offset) = u32::try_from(offset) else {
                bail!("Mach-O compact-unwind personality offset exceeds u32");
            };
            let Some(personality) = personalities.get_mut(i.index()) else {
                bail!("Mach-O compact-unwind personality index is out of range");
            };
            *personality = offset;
        }
    }
    Ok(personalities)
}

/// The functions' frames by address, and where the last search ended.
struct Frames<'a> {
    fdes: &'a [Fde],
    next: usize,
}

impl Frames<'_> {
    /// The offset of the function's FDE. An object's functions and their
    /// FDEs are mostly in the same order, and far apart in the search.
    #[inline(always)]
    fn offset(&mut self, address: u64) -> Option<u32> {
        let index = match self.fdes.get(self.next) {
            Some(fde) if fde.address == address => self.next,
            _ => self.fdes.binary_search_by_key(&address, |fde| fde.address).ok()?,
        };
        self.next = index + 1;
        Some(self.fdes[index].offset)
    }
}

/// The size of a `__compact_unwind` record: its function, length, encoding,
/// personality and LSDA.
const RECORD: usize = 32;

impl CuResolver<'_> {
    /// The personality that the record at `at` names: its index from one in
    /// `indices`, or zero.
    #[inline(always)]
    fn personality(
        &self,
        at: usize,
        indices: &FxHashMap<SymbolKey, PersonalityId>,
        object_names: &ObjectNames,
        pointer_symbols: &mut PointerSymbols,
    ) -> Result<u32> {
        let Some(r) = self.relocation(at + 16) else {
            return Ok(0);
        };
        // A personality defined in this object may be named by section; it
        // is the external symbol at that address.
        let object = &self.objects[self.object_index.index()];
        let Some(symbol_id) = pointer_symbols.find(object, self.bytes, r) else {
            return Err(self.unnamed_personality(at));
        };
        let symbol = InputSymbolId::new(self.object_index, symbol_id);
        let external = object.symbols[symbol_id.index()].is_ext();
        let Some(&index) = indices.get(&SymbolKey::new(object_names.get(symbol), symbol, external)) else {
            return Ok(0);
        };
        let index = index.get();
        if index >= UNWIND_PERSONALITY_MASK >> UNWIND_PERSONALITY_SHIFT {
            bail!("Mach-O compact unwind supports at most three personalities");
        }
        Ok(index + 1)
    }

    #[cold]
    fn unnamed_personality(&self, at: usize) -> anyhow::Error {
        anyhow::anyhow!(
            "{}: compact-unwind record {} names its personality by section, at an address no symbol is defined at",
            self.objects[self.object_index.index()].name,
            at / RECORD
        )
    }

    /// The image offset of the exception table that the record at `at`
    /// names, which another object may define.
    #[inline(always)]
    fn lsda(&self, at: usize, globals: &NameMap<Def>, object_names: &ObjectNames) -> Result<Option<u32>> {
        let offset = match self.resolve(at + 24) {
            Some(offset) => offset,
            None => match self.global(at + 24, globals, object_names)? {
                Some(offset) => offset,
                None => return Ok(None),
            },
        };
        match u32::try_from(offset) {
            Ok(offset) => Ok(Some(offset)),
            Err(_) => bail!("Mach-O compact-unwind LSDA offset exceeds u32"),
        }
    }

    #[cold]
    fn no_frame(&self, address: u64) -> anyhow::Error {
        anyhow::anyhow!(
            "{}: no __eh_frame FDE for DWARF compact-unwind function at {address:#x}",
            self.objects[self.object_index.index()].name
        )
    }

    /// Whether the record's function is folded. It takes the record of the
    /// atom it folds into: its own would describe other code (a losing weak
    /// copy's) at that address.
    #[inline(always)]
    fn is_folded(&self, folds: Option<&bald_macho_folds::Folds>, at: usize) -> bool {
        let Some(folds) = folds else {
            return false;
        };
        if folds.is_empty() {
            return false;
        }
        match self.atom(at) {
            Some(atom) => folds.contains_key(&AtomId::new(self.object_index, atom)),
            None => false,
        }
    }

    /// `encoding` names a personality or an LSDA, but not how to unwind. The
    /// unwinder would stop there, so it goes to the function's FDE, if any.
    #[cold]
    fn without_rules(&self, arch: Arch64, encoding: u32, func_off: u64, frames: &mut Frames<'_>) -> u32 {
        let Some(address) = func_off.checked_add(self.base) else {
            return encoding;
        };
        match frames.offset(address) {
            Some(offset) => deferred(encoding | dwarf_mode(arch), offset),
            None => encoding,
        }
    }

    /// `encoding` with the record's personality and whether it has an LSDA.
    /// A DWARF-mode one also gets the offset of the function's FDE.
    #[inline(always)]
    fn encoding(
        &self,
        arch: Arch64,
        encoding: u32,
        personality: u32,
        lsda: bool,
        func_off: u64,
        frames: &mut Frames<'_>,
    ) -> Result<u32> {
        let encoding = linked(encoding, personality, lsda);
        if encoding & UNWIND_MODE_MASK != dwarf_mode(arch) {
            if encoding & RULES == 0 && encoding != 0 {
                return Ok(self.without_rules(arch, encoding, func_off, frames));
            }
            return Ok(encoding);
        }
        let Some(address) = func_off.checked_add(self.base) else {
            bail!("Mach-O compact-unwind function address overflows u64");
        };
        match frames.offset(address) {
            Some(offset) => Ok(deferred(encoding, offset)),
            None => Err(self.no_frame(address)),
        }
    }

    /// Where the entry after the function of the record at `at` goes, which
    /// ends at `end`: past the room that its atom has.
    #[inline(always)]
    fn boundary(&self, inputs: &UnwindInfoInputs<'_>, at: usize, end: u32) -> u32 {
        if let Room::Unknown = inputs.room {
            return end;
        }
        let Some(atom) = self.fills(at, u64::from(end)) else {
            return end;
        };
        let Some(room) = inputs.room_end(atom) else {
            return end;
        };
        let Some(room) = room.checked_sub(self.base) else {
            return end;
        };
        match u32::try_from(room) {
            Ok(room) => end.max(room),
            Err(_) => end,
        }
    }

    /// The entry of the record at `at` and the one that ends its function,
    /// unless no entry of the image is this record's.
    #[inline(always)]
    fn entry(
        &self,
        inputs: &UnwindInfoInputs<'_>,
        at: usize,
        frames: &mut Frames<'_>,
        pointer_symbols: &mut PointerSymbols,
    ) -> Result<Option<[UnwindEntry; 2]>> {
        if self.is_folded(inputs.folds, at) {
            return Ok(None);
        }
        let Some(func_off) = self.resolve(at) else {
            return Ok(None);
        };
        let Some(length) = read_u32_le(self.bytes, at + 8) else {
            bail!("truncated __compact_unwind record");
        };
        // An empty function has no pc to look up: at its address another
        // function begins, whose own entry must be the one found.
        if length == 0 {
            return Ok(None);
        }
        let Some(encoding) = read_u32_le(self.bytes, at + 12) else {
            bail!("truncated __compact_unwind record");
        };
        let personality = self.personality(at, inputs.personality_indices, inputs.object_names, pointer_symbols)?;
        let lsda_off = self.lsda(at, inputs.globals, inputs.object_names)?;
        let encoding = self.encoding(inputs.arch, encoding, personality, lsda_off.is_some(), func_off, frames)?;
        let Ok(func_off) = u32::try_from(func_off) else {
            bail!("Mach-O compact-unwind function offset exceeds u32");
        };
        let Some([entry, end]) = (UnwindEntry { func_off, encoding, lsda_off }).with_end(length) else {
            bail!("Mach-O compact-unwind function end exceeds u32");
        };
        let end = UnwindEntry { func_off: self.boundary(inputs, at, end.func_off), ..end };
        Ok(Some([entry, end]))
    }

    /// Add what the record at `at` says to `found`.
    #[inline(always)]
    fn add(&self, inputs: &UnwindInfoInputs<'_>, at: usize, found: &mut Found<'_>) -> Result<()> {
        let Some([entry, end]) = self.entry(inputs, at, &mut found.frames, &mut found.pointer_symbols)? else {
            return Ok(());
        };
        found.end_off = found.end_off.max(end.func_off);
        drop_met_end(&mut found.entries, Some(&entry));
        found.entries.push(entry);
        found.entries.push(end);
        Ok(())
    }
}

/// The entries of an object so far, and where its last function ends.
struct Found<'a> {
    entries: Vec<UnwindEntry>,
    end_off: u32,
    frames: Frames<'a>,
    pointer_symbols: PointerSymbols,
}

/// A section's relocations by the offsets of their fields. The last one of a field counts.
fn by_offset(relocations: &[RelocationInfo]) -> FxHashMap<i64, RelocationInfo> {
    let mut found = FxHashMap::with_capacity_and_hasher(relocations.len(), rustc_hash::FxBuildHasher);
    for relocation in relocations {
        found.insert(i64::from(relocation.r_address), *relocation);
    }
    found
}

/// Object `oi`'s unwind entries, from its `__compact_unwind` records, and
/// where its last function ends.
pub fn object_entries(inputs: &UnwindInfoInputs<'_>, oi: usize) -> Result<(Vec<UnwindEntry>, u32)> {
    let mut found = Found {
        entries: Vec::new(),
        end_off: 0,
        frames: Frames { fdes: inputs.fde_offsets, next: 0 },
        pointer_symbols: PointerSymbols::default(),
    };
    for section in &inputs.objects[oi].sections {
        if section.is_section(bald_macho_types::SectionKind::CompactUnwind) {
            section_entries(inputs, oi, section, &mut found)?;
        }
    }
    Ok((found.entries, found.end_off))
}

/// Add what the records in one `__compact_unwind` section of object `oi` say.
fn section_entries(
    inputs: &UnwindInfoInputs<'_>,
    oi: usize,
    section: &MachoSection,
    found: &mut Found<'_>,
) -> Result<()> {
    let relocations = by_offset(&section.relocs);
    let resolver = CuResolver {
        out_secs: inputs.out_secs,
        placements: inputs.placements,
        objects: inputs.objects,
        object_index: ObjectId::from_usize_unchecked(oi),
        bytes: inputs.objects[oi].section_bytes(section),
        relocations: &relocations,
        base: inputs.base,
    };
    let Ok(size) = usize::try_from(section.size) else {
        bail!("Mach-O compact-unwind section size exceeds usize");
    };
    let mut at = 0;
    for _ in 0..size / RECORD {
        resolver.add(inputs, at, found)?;
        at += RECORD;
    }
    Ok(())
}

#[cfg(test)]
mod ordering_tests {
    use super::{dwarf_offset_hint, entry_key, finish, is_empty, merge, sort_entries};
    use bald_macho_unwind_table::UnwindEntry;
    use bald_test_support_par::par;

    #[test]
    fn dwarf_offsets_past_the_compact_unwind_limit_use_the_section_start() {
        assert_eq!(dwarf_offset_hint(0x00ff_ffff), 0x00ff_ffff);
        assert_eq!(dwarf_offset_hint(0x0100_0000), 0);
        assert_eq!(dwarf_offset_hint(0x0212_7bc4), 0);
    }

    #[test]
    fn repeated_addresses_preserve_stable_first_wins_and_nonempty_priority() {
        for count in [8, 1024, 8192] {
            for distinct in [32, count] {
                let make = || {
                    (0..count)
                        .map(|i| UnwindEntry {
                            func_off: ((count - i - 1) % distinct) as u32,
                            encoding: if i % 3 == 0 { 0 } else { i as u32 },
                            // Encoding zero with an LSDA still counts as nonempty.
                            lsda_off: (i % 5 == 0).then_some(i as u32),
                        })
                        .collect::<Vec<_>>()
                };
                let mut expected = make();
                expected.sort_by_key(|entry| (entry.func_off, is_empty(entry)));
                expected.dedup_by_key(|entry| entry.func_off);
                let mut actual = make();
                par(|par| sort_entries(par, &mut actual));
                actual.dedup_by_key(|entry| entry.func_off);
                let values = |entries: Vec<UnwindEntry>| {
                    entries
                        .into_iter()
                        .map(|entry| (entry.func_off, entry.encoding, entry.lsda_off))
                        .collect::<Vec<_>>()
                };
                assert_eq!(values(actual), values(expected));
            }
        }
    }

    #[test]
    fn sparse_insertions_preserve_stable_order_across_the_merge_threshold() {
        let entry = |func_off, encoding| UnwindEntry { func_off, encoding, lsda_off: None };
        let kept = (1..=4096).map(|i| entry(i * 4, if i % 3 == 0 { 0 } else { i })).collect::<Vec<_>>();
        for n in [0, 1, 2, 9, 127, 128, 129] {
            let added = (0..n)
                .map(|i| match i % 7 {
                    0 => entry(0, i),
                    1 => entry(u32::MAX, i),
                    2 => entry(4, i + 100),
                    3 => entry(12, 0),
                    4 => entry(12, i + 100),
                    _ => entry(16_384 - i * 117, i),
                })
                .collect::<Vec<_>>();
            let mut expected = kept.clone();
            expected.extend_from_slice(&added);
            expected.sort_by_key(entry_key);
            let actual = par(|par| merge(par, kept.clone(), added));
            let fields = |row: &UnwindEntry| (row.func_off, row.encoding, row.lsda_off);
            assert!(actual.iter().map(fields).eq(expected.iter().map(fields)), "added {n}");
        }
    }

    #[test]
    fn merging_kept_entries_matches_sorting_everything() {
        let entry = |func_off: u32, i: u32| UnwindEntry {
            func_off,
            encoding: if i.is_multiple_of(3) { 0 } else { i },
            lsda_off: i.is_multiple_of(7).then_some(i),
        };
        for seed in 0..64u32 {
            let mut state = seed.wrapping_mul(2_654_435_761) | 1;
            let mut next = || {
                state ^= state << 13;
                state ^= state >> 17;
                state ^= state << 5;
                state
            };
            // A complete table: sorted, one entry per address.
            let mut kept: Vec<UnwindEntry> = (0..200).map(|i| entry(next() % 400, i)).collect();
            par(|par| sort_entries(par, &mut kept));
            kept.dedup_by_key(|entry| entry.func_off);
            let added: Vec<UnwindEntry> = (0..next() % 40).map(|i| entry(next() % 420, 1000 + i)).collect();
            let end = 380 + next() % 60;
            let copy = |entry: &UnwindEntry| UnwindEntry { ..*entry };
            let mut all: Vec<UnwindEntry> = kept.iter().chain(&added).map(copy).collect();
            par(|par| sort_entries(par, &mut all));
            let values = |entries: Vec<UnwindEntry>| {
                entries.into_iter().map(|entry| (entry.func_off, entry.encoding, entry.lsda_off)).collect::<Vec<_>>()
            };
            assert_eq!(
                values(finish(par(|par| merge(par, kept, added)), end).0),
                values(finish(all, end).0),
                "seed {seed}"
            );
        }
    }
}
