use anyhow::{Context, Result, bail};
use bald_binary_read::{read_u32_le, read_u64_le};
use bald_error::implementation::integer_context as int_context;
use bald_macho_name_map::NameMap;
use bald_par::Par;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

use bald_macho_core::{Arch64, Def, Imports, MachoPlacements, OutSec};
use bald_macho_ids::{InputSectionId, InputSymbolId, ObjectId, OutputSectionId, PersonalityId, SymbolId};
use bald_macho_input::MachoObject;
use bald_macho_names::{ObjectNames, SymbolKey};
use bald_macho_reloc_target::section_out_addr;
use bald_macho_types::{
    RelocationInfo, S_ATTR_PURE_INSTRUCTIONS, S_ATTR_SOME_INSTRUCTIONS, UNWIND_ARM64_MODE_DWARF,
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
    /// The atom a field's relocation reaches.
    fn atom(&self, field_off: usize) -> Option<InputSectionId> {
        let obj = &self.objects[self.object_index.index()];
        let r = *self.relocations.get(&i64::try_from(field_off).ok()?)?;
        if r.is_extern() {
            obj.sym_sect.get(r.symbolnum() as usize).copied()
        } else {
            InputSectionId::from_macho_ordinal(r.symbolnum())
        }
    }

    /// The atom of the function a record names, if it ends at `end`, the
    /// image offset the function does.
    fn fills(&self, field_off: usize, end: u64) -> Option<bald_macho_ids::AtomId> {
        let atom = self.atom(field_off)?;
        let size = self.objects[self.object_index.index()].sections.get(atom.index())?.size;
        let start = section_out_addr(self.out_secs, self.placements, self.object_index, atom)?;
        (start.checked_add(size)?.checked_sub(self.base)? == end)
            .then_some(bald_macho_ids::AtomId::new(self.object_index, atom))
    }

    fn resolve(&self, field_off: usize) -> Option<u64> {
        let obj = &self.objects[self.object_index.index()];
        let field_off_i64 = i64::try_from(field_off).ok()?;
        let r = *self.relocations.get(&field_off_i64)?;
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
        let Some(r) = i64::try_from(field_off).ok().and_then(|field| self.relocations.get(&field)) else {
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
            None => bail!(
                "{}: compact-unwind LSDA {} is not defined in a section of the image",
                obj.name,
                String::from_utf8_lossy(obj.sym_name(symbol))
            ),
        }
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
    let kept = encoding & !(UNWIND_IS_NOT_FUNCTION_START | UNWIND_HAS_LSDA | UNWIND_PERSONALITY_MASK);
    let lsda = if lsda { UNWIND_HAS_LSDA } else { 0 };
    kept | (personality << UNWIND_PERSONALITY_SHIFT) | lsda
}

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
    /// Where the room of an atom ends, in an image that keeps some after
    /// its code: only padding lies between, so a function that fills its
    /// atom ends there, which the next function's start replaces. `None`
    /// where something else may follow the code.
    pub room_end: Option<&'a (dyn Fn(bald_macho_ids::AtomId) -> Option<u64> + Sync)>,
}

/// The `__unwind_info` section from every object's `__compact_unwind`
/// records, which must fit what its output section reserves.
pub fn unwind_info(par: &bald_par::Par, inputs: &UnwindInfoInputs<'_>) -> Result<Vec<u8>> {
    let &UnwindInfoInputs { unwind_sec, out_secs, objects, .. } = inputs;
    let personalities = personalities(inputs)?;
    // Each object's records resolve independently; concatenating them in
    // object order keeps the stable sort and first-wins dedup below exact.
    let per_object =
        par.iter(objects).enumerate().map(|(oi, _)| object_entries(inputs, oi)).collect::<Result<Vec<_>>>()?;
    let end_off = per_object.iter().map(|(_, end)| *end).max().unwrap_or(0);
    let mut entries: Vec<UnwindEntry> = Vec::with_capacity(per_object.iter().map(|(entries, _)| entries.len()).sum());
    for (object, _) in per_object {
        drop_met_end(&mut entries, object.first());
        entries.extend(object);
    }
    let (entries, end_off) = complete_entries(par, inputs, entries, end_off);
    let blob = if inputs.compressed {
        encode_compressed(&entries, &personalities, end_off, inputs.arch == Arch64::X86_64)?
    } else {
        encode(&entries, &personalities, end_off)?
    };
    let section = out_secs.get(unwind_sec.index()).context("Mach-O unwind output-section index is out of range")?;
    let reserved = usize::try_from(section.extent.allocated())
        .map_err(|e| int_context(e, "Mach-O unwind output size exceeds usize"))?;
    if blob.len() > reserved {
        bail!("Mach-O unwind section reserved {reserved} bytes, but encoding produced {}", blob.len());
    }
    Ok(blob)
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

fn sort_entries(par: &Par, entries: &mut Vec<UnwindEntry>) {
    // ICF can leave thousands of records for just a few addresses. Remove
    // repeated keys before sorting, keeping exactly the first entry for each
    // key, as the stable sort would. Sample first so ordinary lists pay only
    // a bounded check instead of allocating a hash set for every function.
    if entries.len() >= 1024 {
        let mut seen = FxHashSet::default();
        for entry in entries.iter().step_by(entries.len() / 256).take(256) {
            seen.insert(entry_key(entry));
        }
        if seen.len() <= 192 {
            seen.clear();
            entries.retain(|entry| seen.insert(entry_key(entry)));
        }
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
        let mut remaining = entries.as_slice();
        let mut added = Vec::new();
        add_dwarf_entries(inputs, &mut added, &mut end_off, |func_off| {
            while let Some((entry, rest)) = remaining.split_first() {
                if entry.func_off >= func_off {
                    return entry.func_off == func_off && !is_empty(entry);
                }
                remaining = rest;
            }
            false
        });
        if !added.is_empty() {
            entries = merge(par, entries, added);
        }
    }
    finish(entries, end_off)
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
        for (i, entry) in added.into_iter().enumerate().rev() {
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
            let personality =
                personalities.get_mut(i.index()).context("Mach-O compact-unwind personality index is out of range")?;
            let offset = slot.checked_sub(base).context("Mach-O compact-unwind personality precedes the image base")?;
            *personality = u32::try_from(offset)
                .map_err(|error| int_context(error, "Mach-O compact-unwind personality offset exceeds u32"))?;
        }
    }
    Ok(personalities)
}

/// Object `oi`'s unwind entries, from its `__compact_unwind` records, and
/// where its last function ends.
pub fn object_entries(inputs: &UnwindInfoInputs<'_>, oi: usize) -> Result<(Vec<UnwindEntry>, u32)> {
    let &UnwindInfoInputs {
        arch,
        out_secs,
        placements,
        objects,
        object_names,
        personality_indices: pers_idx,
        fde_offsets: fde_at,
        base,
        folds,
        globals,
        ..
    } = inputs;
    let obj = &objects[oi];
    let mut entries: Vec<UnwindEntry> = Vec::new();
    let mut end_off = 0u32;
    let mut pointer_symbol = obj.pointer_symbols();
    let mut next_fde = 0;
    for sec in &obj.sections {
        if !sec.is_section(bald_macho_types::SectionKind::CompactUnwind) {
            continue;
        }
        let cu = obj.section_bytes(sec);
        let reloc_at: FxHashMap<i64, RelocationInfo> =
            sec.relocs.iter().map(|r| (i64::from(r.r_address), *r)).collect();
        let resolver = CuResolver {
            out_secs,
            placements,
            objects,
            object_index: ObjectId::from_usize_unchecked(oi),
            bytes: cu,
            relocations: &reloc_at,
            base,
        };
        let n = usize::try_from(sec.size / 32)
            .map_err(|error| int_context(error, "Mach-O compact-unwind record count exceeds usize"))?;
        for e in 0..n {
            let bebase = e.checked_mul(32).context("Mach-O compact-unwind record offset overflows usize")?;
            // A folded function takes the record of the atom it folds into:
            // its own would describe other code (a losing weak copy's) at
            // that address.
            if let Some(folds) = folds.filter(|folds| !folds.is_empty())
                && resolver.atom(bebase).is_some_and(|atom| {
                    folds.contains_key(&bald_macho_ids::AtomId::new(ObjectId::from_usize_unchecked(oi), atom))
                })
            {
                continue;
            }
            let Some(func_off) = resolver.resolve(bebase) else {
                continue;
            };
            let Some(length) = read_u32_le(cu, bebase + 8) else {
                bail!("truncated __compact_unwind record");
            };
            // An empty function has no pc to look up: at its address another
            // function begins, whose own entry must be the one found.
            if length == 0 {
                continue;
            }
            let Some(encoding) = read_u32_le(cu, bebase + 12) else {
                bail!("truncated __compact_unwind record");
            };
            // Personality (field +16): its index from one, in the encoding.
            let mut personality_number = 0;
            let personality_field = bebase
                .checked_add(16)
                .and_then(|offset| i64::try_from(offset).ok())
                .context("Mach-O compact-unwind personality field exceeds i64")?;
            let personality = reloc_at.get(&personality_field);
            if let Some(r) = personality {
                // A personality defined in this object may be named by
                // section; it is the external symbol at that address.
                let Some(symbol_id) = pointer_symbol(cu, r) else {
                    bail!(
                        "{}: compact-unwind record {e} names its personality by section, at an \
                         address no symbol is defined at",
                        obj.name
                    );
                };
                let name = object_names.get(InputSymbolId::new(ObjectId::from_usize_unchecked(oi), symbol_id));
                let input_symbol = InputSymbolId::new(ObjectId::from_usize_unchecked(oi), symbol_id);
                let key = SymbolKey::new(name, input_symbol, obj.symbols[symbol_id.index()].is_ext());
                if let Some(&pi) = pers_idx.get(&key) {
                    let pi =
                        pi.get().checked_add(1).context("Mach-O compact-unwind personality index overflows u32")?;
                    if pi > UNWIND_PERSONALITY_MASK >> UNWIND_PERSONALITY_SHIFT {
                        bail!("Mach-O compact unwind supports at most three personalities");
                    }
                    personality_number = pi;
                }
            }
            // LSDA (field +24): image offset of the exception table, which
            // another object may define.
            let lsda_field = bebase.checked_add(24).context("Mach-O compact-unwind LSDA field overflows usize")?;
            let lsda_off = match resolver.resolve(lsda_field) {
                Some(offset) => Some(offset),
                None => resolver.global(lsda_field, globals, object_names)?,
            };
            let lsda_off =
                lsda_off.map(u32::try_from).transpose().context("Mach-O compact-unwind LSDA offset exceeds u32")?;
            let mut encoding = linked(encoding, personality_number, lsda_off.is_some());
            // A DWARF-mode entry defers to an FDE.
            if encoding & UNWIND_MODE_MASK == dwarf_mode(arch) {
                let function_address =
                    func_off.checked_add(base).context("Mach-O compact-unwind function address overflows u64")?;
                // An object's functions and their FDEs are mostly in the same
                // order, and far apart in the search.
                let found = match fde_at.get(next_fde) {
                    Some(fde) if fde.address == function_address => Some(next_fde),
                    _ => fde_at.binary_search_by_key(&function_address, |fde| fde.address).ok(),
                };
                next_fde = found.map_or(next_fde, |index| index + 1);
                let found = found.map(|index| fde_at[index].offset);
                let Some(o) = found else {
                    bail!(
                        "{}: no __eh_frame FDE for DWARF compact-unwind function at {:#x}",
                        obj.name,
                        function_address
                    );
                };
                encoding = deferred(encoding, o);
            }
            let func_off = u32::try_from(func_off)
                .map_err(|error| int_context(error, "Mach-O compact-unwind function offset exceeds u32"))?;
            let [entry, mut boundary] = UnwindEntry { func_off, encoding, lsda_off }
                .with_end(length)
                .context("Mach-O compact-unwind function end exceeds u32")?;
            if let Some(room_end) = inputs.room_end
                && let Some(end) = resolver.fills(bebase, u64::from(boundary.func_off)).and_then(room_end)
                && let Some(end) = end.checked_sub(base).and_then(|end| u32::try_from(end).ok())
            {
                boundary.func_off = boundary.func_off.max(end);
            }
            end_off = end_off.max(boundary.func_off);
            drop_met_end(&mut entries, Some(&entry));
            entries.push(entry);
            entries.push(boundary);
        }
    }
    Ok((entries, end_off))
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
