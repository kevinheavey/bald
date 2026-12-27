//! Space in `.bss` for the data an executable copy-relocates from shared
//! libraries, one slot per library address.

use anyhow::{Result, bail};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::hash_map::Entry;

use bald_arithmetic::align_up_pow2 as align_up;
use bald_elf_types::{SHF_ALLOC, SHF_WRITE, SHT_NOBITS};
use bald_input_types::{DsoId, GlobalId};
use bald_layout_dyn_select::EffectiveDynamic;
use bald_layout_script_types::OutSecs;
use bald_layout_types::{CopyAlias, CopyRelocation};
use bald_resolve_types::{Global, PositionalHistory, Resolution};

use bald_layout_dyn_strings::base::dynamic_metadata;

/// Copies that replaced the executable's own COMMON definition (GNU binds
/// one to initialized shared data). The program declared a variable of its
/// own there, so the copy shares neither its slot nor the library's other
/// names at that address, as in GNU ld.
pub fn displaced_commons(copies: &[CopyRelocation], resolution: &Resolution) -> FxHashSet<GlobalId> {
    if copies.is_empty() {
        return FxHashSet::default();
    }
    let commons: FxHashSet<GlobalId> = (resolution.positional_history.iter())
        .filter_map(|history| match *history {
            PositionalHistory::CommonDefinition { global, .. } => Some(global),
            PositionalHistory::Demand { .. } | PositionalHistory::WeakDefinition { .. } => None,
        })
        .collect();
    if commons.is_empty() {
        return commons;
    }
    (copies.iter()).map(|copy| copy.global).filter(|global| commons.contains(global)).collect()
}

/// Keep the name's ID so the caller can report its reference sites.
#[derive(Debug)]
pub struct EmptyCopy {
    pub global: GlobalId,
    name: String,
}

impl std::fmt::Display for EmptyCopy {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "cannot copy-relocate zero-sized object {} from a shared library", self.name)
    }
}

/// Give each copied library address one slot in `.bss`, as large as the
/// largest object the library defines there: names of different sizes may
/// share an address (an array and its first element), and the slot holds
/// all of each. The COPY record names that largest object, a copied name
/// or one of `aliases` (the address's other names), so the loader copies
/// the whole of it, as GNU ld sizes its copy; the other names share the
/// slot without a record. A displaced COMMON has a slot of its own.
/// GNU mode warns of a name whose slot is empty, since LLD mode refuses it.
pub fn allocate(
    (copies, aliases): (&mut [CopyRelocation], &mut [CopyAlias]),
    displaced: &FxHashSet<GlobalId>,
    dsos: &[bald_dynamic::SharedObject],
    resolution: &Resolution,
    outsecs: &mut OutSecs,
    effective: &FxHashMap<GlobalId, EffectiveDynamic>,
    (lld, diagnostics): (bool, Option<&bald_args_diagnostics::Diagnostics>),
) -> Result<()> {
    let scripted_bss = !outsecs.by_command.is_empty();
    if scripted_bss
        && !lld
        && outsecs.by_name.get(b".bss".as_slice()).is_none_or(|id| outsecs.secs[*id].script_index().is_none())
    {
        // GNU ld makes `.dynbss` before it knows whether anything needs it,
        // and even an empty one decides where a script's `.bss` orphans go.
        let id = outsecs.get_sec(b".dynbss", SHF_ALLOC | SHF_WRITE, SHT_NOBITS);
        outsecs.secs[id].set_generated_alignment(1);
    }
    if copies.is_empty() {
        return Ok(());
    }
    let common_alignments =
        if displaced.is_empty() { FxHashMap::default() } else { copy_alignments(&resolution.positional_history) };
    let sources = Sources { displaced, dsos, resolution, effective, common_alignments: &common_alignments, lld };
    let (mut slots, slot_of_copy) = assign(copies, &sources)?;
    share_with_aliases(aliases, &slot_of_copy, &mut slots);

    if let Some(empty) = slots.iter().find(|slot| slot.size == 0) {
        if lld {
            let global = copies[empty.lead].global;
            let name = String::from_utf8_lossy(resolution.globals[global.index()].name()).into_owned();
            return Err(anyhow::Error::msg(EmptyCopy { global, name }));
        }
        for (copy, &slot) in std::iter::zip(&*copies, &slot_of_copy) {
            if slots[slot].size == 0 {
                warn_empty(copy.global, dsos, resolution, effective, diagnostics);
            }
        }
    }
    let addresses = make_rooms(&slots, aliases, outsecs, scripted_bss);
    finish(copies, (&slots, &slot_of_copy, &addresses), &resolution.globals, lld);
    Ok(())
}

/// Give each slot its room behind the contents of its section, and return the offsets.
#[inline(always)]
fn make_rooms(slots: &[Slot], aliases: &mut [CopyAlias], outsecs: &mut OutSecs, scripted_bss: bool) -> Vec<u64> {
    let mut addresses = Vec::with_capacity(slots.len());
    for slot in slots {
        addresses.push(make_room(slot, outsecs, scripted_bss));
        match slot.largest {
            Largest::Copy(_) => {}
            Largest::Alias(alias) => aliases[alias].copy_record = !slot.zero_initialized,
        }
    }
    addresses
}

#[inline(always)]
fn make_room(slot: &Slot, outsecs: &mut OutSecs, scripted_bss: bool) -> u64 {
    let (name, ty): (&[u8], u32) = if slot.readonly {
        (b".data.rel.ro", bald_elf_types::SHT_PROGBITS)
    } else {
        (if scripted_bss { b".dynbss" } else { b".bss" }, SHT_NOBITS)
    };
    let id = if scripted_bss && slot.readonly {
        // Keep COPY storage distinct from regular inputs and script data,
        // so replay places the generated block once at its pattern.
        outsecs.get_payload_sec(name, SHF_ALLOC | SHF_WRITE, ty)
    } else if !scripted_bss {
        // The inputs' section of the name, which is where the offsets
        // count from, even when an input made `.bss` file-backed.
        outsecs.get_default_sec(name, SHF_ALLOC | SHF_WRITE, ty)
    } else {
        outsecs.get_sec(name, SHF_ALLOC | SHF_WRITE, ty)
    };
    let section = &mut outsecs.secs[id];
    section.align = section.align.max(slot.alignment);
    let address = slot.place_after(section.size);
    section.size = address + slot.size;
    if scripted_bss {
        section.set_generated_alignment(section.align);
    }
    address
}

/// GNU ld says nothing here, but the program and the library then read what happens to follow in `.bss`
/// and not the library's value.
#[cold]
fn warn_empty(
    global: GlobalId,
    dsos: &[bald_dynamic::SharedObject],
    resolution: &Resolution,
    effective: &FxHashMap<GlobalId, EffectiveDynamic>,
    diagnostics: Option<&bald_args_diagnostics::Diagnostics>,
) {
    let library = dynamic_metadata(global, resolution, effective).and_then(|m| dsos.get(m.source.dso()?.index()));
    if let (Some(diagnostics), Some(library)) = (diagnostics, library) {
        diagnostics.warn(format_args!(
            "`{}' has no size in {}, so its value is not copied; set its size, or recompile with -fPIC",
            String::from_utf8_lossy(resolution.globals[global.index()].name()),
            library.name
        ));
    }
}

/// Where the copied objects come from.
struct Sources<'a, 'link> {
    displaced: &'a FxHashSet<GlobalId>,
    dsos: &'a [bald_dynamic::SharedObject<'link>],
    resolution: &'a Resolution<'link>,
    effective: &'a FxHashMap<GlobalId, EffectiveDynamic>,
    common_alignments: &'a FxHashMap<GlobalId, u64>,
    lld: bool,
}

/// What a copied name stands for in its library.
struct Source {
    dso: DsoId,
    value: u64,
    size: u64,
    alignment: u64,
    weak: bool,
    readonly: bool,
    zero_initialized: bool,
    /// It shares its slot with no other name.
    alone: bool,
}

/// The slots, and the slot of each copy. The first copy of an address leads its slot. Every name
/// at a library address shares one slot in both drivers: GNU ld gives two strong names their own
/// copies, so a write through one is lost to the library's reads through the other.
fn assign(copies: &mut [CopyRelocation], sources: &Sources<'_, '_>) -> Result<(Vec<Slot>, Vec<usize>)> {
    let mut by_source = FxHashMap::default();
    let mut slot_of_copy = Vec::with_capacity(copies.len());
    let mut slots: Vec<Slot> = Vec::new();
    for (index, copy) in copies.iter_mut().enumerate() {
        let source = copied_object(copy.global, sources)?;
        copy.weak = source.weak;
        copy.readonly = source.readonly;
        let solitary = if source.alone { Some(index) } else { None };
        let slot = match by_source.entry((source.dso, source.value, solitary)) {
            Entry::Occupied(entry) => *entry.get(),
            Entry::Vacant(entry) => {
                let slot = slots.len();
                slots.push(Slot {
                    lead: index,
                    largest: Largest::Copy(index),
                    size: source.size,
                    alignment: source.alignment,
                    readonly: source.readonly,
                    zero_initialized: source.zero_initialized,
                });
                entry.insert(slot);
                slot
            }
        };
        slot_of_copy.push(slot);
        slots[slot].fit(source.size, Largest::Copy(index));
    }
    Ok((slots, slot_of_copy))
}

/// Aliases hang off their address's leading copy.
fn share_with_aliases(aliases: &[CopyAlias], slot_of_copy: &[usize], slots: &mut [Slot]) {
    for (index, alias) in aliases.iter().enumerate() {
        if let Some(&slot) = slot_of_copy.get(alias.copy.index())
            && slots[slot].lead == alias.copy.index()
        {
            slots[slot].fit(alias.size, Largest::Alias(index));
        }
    }
}

/// Tell each copy its address, and whether the loader copies its object into the slot.
fn finish(
    copies: &mut [CopyRelocation],
    (slots, slot_of_copy, addresses): (&[Slot], &[usize], &[u64]),
    globals: &[Global<'_>],
    lld: bool,
) {
    for (index, copy) in copies.iter_mut().enumerate() {
        let slot = slot_of_copy[index];
        copy.address = addresses[slot];
        copy.duplicate = !slots[slot].copied_by(index);
        // Slot/alias selection uses the provider's binding; only the emitted
        // COPY symbol keeps its prevailing IR COMMON's original strong binding.
        if copy.weak && !lld && strong_common(globals, copy.global) {
            copy.weak = false;
        }
    }
}

fn strong_common(globals: &[Global<'_>], global: GlobalId) -> bool {
    globals[global.index()].undef_type & bald_resolve_types::IR_COMMON_PROVIDER != 0
}

fn copied_object(global_index: GlobalId, sources: &Sources<'_, '_>) -> Result<Source> {
    let &Sources { displaced, dsos, resolution, effective, common_alignments, lld } = sources;
    let metadata = dynamic_metadata(global_index, resolution, effective).ok_or_else(|| {
        bald_error::internal(format!(
            "internal error: COPY relocation global {} has no dynamic provider",
            global_index.get()
        ))
    })?;
    let dso = metadata
        .source
        .dso()
        .ok_or_else(|| bald_error::internal("internal error: COPY relocation provider is not a shared object"))?;
    let library = dsos
        .get(dso.index())
        .ok_or_else(|| bald_error::internal("internal error: COPY relocation source DSO is out of range"))?;
    let global = resolution
        .globals
        .get(global_index.index())
        .ok_or_else(|| bald_error::internal("internal error: COPY relocation global is out of range"))?;
    let symbol = library.definition(global.name());
    if symbol.is_some_and(|symbol| symbol.is_absolute()) {
        bail!(
            "cannot create COPY relocation for absolute symbol '{}' from '{}'; use a GOT reference or a pointer-sized dynamic relocation",
            String::from_utf8_lossy(global.name()),
            library.name
        );
    }
    let (value, alignment) = symbol.map_or((0, 1), |symbol| (symbol.value, library.copy_alignment(symbol)));
    let zero_initialized = !lld && symbol.is_some_and(|s| s.is_common());
    let alone = zero_initialized || displaced.contains(&global_index);
    let alignment = if alone && !common_alignments.is_empty() {
        common_alignments.get(&global_index).copied().unwrap_or(alignment)
    } else {
        alignment
    };
    Ok(Source {
        dso,
        value,
        size: metadata.size,
        alignment,
        weak: symbol.is_some_and(|s| s.weak),
        readonly: !zero_initialized && symbol.is_some_and(|s| s.readonly),
        zero_initialized,
        alone,
    })
}

/// One library address's slot.
struct Slot {
    /// The first copy of the address.
    lead: usize,
    /// The largest object there, which the COPY record names.
    largest: Largest,
    size: u64,
    alignment: u64,
    readonly: bool,
    zero_initialized: bool,
}

impl Slot {
    /// The first aligned place at or after `end`.
    fn place_after(&self, end: u64) -> u64 {
        align_up(end, self.alignment)
    }

    /// Whether the COPY record of the slot names the copy `index`.
    fn copied_by(&self, index: usize) -> bool {
        !self.zero_initialized && self.size != 0 && self.largest == Largest::Copy(index)
    }

    /// Make room for another object at the address.
    fn fit(&mut self, size: u64, object: Largest) {
        if size > self.size {
            self.size = size;
            self.largest = object;
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Largest {
    /// A copied name, by index in the copies.
    Copy(usize),
    /// One of the address's other names, by index in the aliases.
    Alias(usize),
}

// Existing COMMON-history padding carries exact alignment only for the rare
// early weak/NOBITS provider case. Ordinary copies do not construct this map.
fn copy_alignments(history: &[PositionalHistory]) -> FxHashMap<GlobalId, u64> {
    history
        .iter()
        .filter_map(|entry| match *entry {
            PositionalHistory::CommonDefinition { global, copy_alignment } => {
                (copy_alignment != 0).then(|| (global, 1u64 << (copy_alignment - 1)))
            }
            PositionalHistory::Demand { .. } | PositionalHistory::WeakDefinition { .. } => None,
        })
        .collect()
}

#[cfg(test)]
mod common_alignment_tests {
    use super::copy_alignments;
    use bald_input_types::GlobalId;
    use bald_resolve_types::PositionalHistory;
    #[test]
    fn common_copy_alignment_uses_existing_history_padding() {
        let ids = [0, 1, 2, 3].map(GlobalId::from_usize_unchecked);
        let history = std::iter::zip(ids, [0, 1, 7, 64])
            .map(|(global, copy_alignment)| PositionalHistory::CommonDefinition { global, copy_alignment })
            .collect::<Vec<_>>();
        let overrides = copy_alignments(&history);
        assert_eq!(overrides.get(&ids[0]), None);
        assert_eq!(overrides.get(&ids[1]), Some(&1));
        assert_eq!(overrides.get(&ids[2]), Some(&64));
        assert_eq!(overrides.get(&ids[3]), Some(&(1u64 << 63)));
    }
}
