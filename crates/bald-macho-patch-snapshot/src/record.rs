use crate::fingerprint::{can_omit_member_hash, content, plain, structure, supported, window_bytes};
use crate::providers::Providers;
use crate::{FileRecord, MemberKind, MemberRecord, ObjectRecord, SectionRecord, Snapshot};
use bald_address_domains::FileOffset;
use bald_input_fingerprint::probe_hash;
use bald_macho_atoms::Folds;
use bald_macho_core::MachoPlacements;
use bald_macho_ids::AtomId;
use bald_macho_incr_slots_state::atom_slots::AtomRecord;
use bald_macho_input::MachoObject;
use bald_par::ParIteratorExt;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// What a snapshot reads of a finished link: what it placed where. See
/// `MachoOpts::record_patch`.
pub struct PatchSource<'link> {
    pub objects: Vec<MachoObject<'link>>,
    pub placements: MachoPlacements,
    pub folds: Folds,
    /// A change to these bytes can reorder other atoms.
    pub order_inputs: Vec<AtomId>,
    /// Each output section's file offset, by output section index.
    pub section_offsets: Vec<u64>,
    pub unsigned_hashes: Vec<[u8; 32]>,
    pub incremental: Option<IncrementalSource<'link>>,
}

/// What an `--incremental` image's state also reads of the link.
pub struct IncrementalSource<'link> {
    pub island_growth: FxHashMap<AtomId, u64>,
    pub lto_facts: bald_macho_core::LtoFacts,
    pub weak_dylib_imports: bald_macho_name_map::NameSet,
    pub has_weak_exports: bool,
    pub dead_strip: bool,
    pub optional_dylibs: Vec<u32>,
    /// The install names of the dylibs dropped as unused.
    pub left_out_dylibs: Vec<String>,
    /// What a dropped dylib exported and no kept one does.
    pub left_out_exports: bald_macho_name_map::NameSet,
    pub has_weak_dylib_exports: bool,
    pub has_weak_rust_dylib_exports: bool,
    pub names: bald_macho_names::NameTable<'link>,
    pub object_names: bald_macho_names::ObjectNames,
    pub globals: bald_macho_name_map::NameMap<bald_macho_core::Def>,
    /// The output sections, without their atom lists.
    pub sections: Vec<bald_macho_core::OutSec>,
    pub imports: bald_macho_core::Imports,
    pub import_ordinal: bald_macho_name_map::NameMap<bald_macho_ids::DylibOrdinal>,
    pub weak_imports: bald_macho_name_map::NameSet,
}

impl<'link> PatchSource<'link> {
    /// Take a finished link's objects, placements and folds, leaving the
    /// link empty ones, with `section_offsets` from [`Self::offsets`].
    pub fn take(
        objects: &mut Vec<MachoObject<'link>>,
        placements: &mut MachoPlacements,
        folds: &mut Folds,
        section_offsets: Vec<u64>,
        incremental: Option<IncrementalSource<'link>>,
    ) -> Self {
        Self {
            objects: std::mem::take(objects),
            placements: std::mem::replace(placements, MachoPlacements::new([])),
            folds: std::mem::take(folds),
            order_inputs: Vec::new(),
            section_offsets,
            incremental,
            unsigned_hashes: Vec::new(),
        }
    }

    /// The output sections without their atom lists, which placements hold.
    pub fn sections(sections: &[bald_macho_core::OutSec]) -> Vec<bald_macho_core::OutSec> {
        (sections.iter()).map(|section| bald_macho_core::OutSec { parts: Vec::new(), ..section.clone() }).collect()
    }

    pub fn offsets(sections: &[bald_macho_core::OutSec]) -> Vec<u64> {
        (sections.iter()).map(|section| u64::from(section.offset)).collect()
    }
}

/// One input file the link read, with its bytes, and for an archive its
/// members as the link named them (`archive(member)`).
pub struct InputFile<'a> {
    pub path: String,
    pub data: &'a [u8],
    pub members: Option<Vec<(&'a str, &'a [u8])>>,
}

/// The executed image and the cache that supplied its inputs have independent identities.
pub struct ImageUuid(pub [u8; 16]);
pub struct CacheGeneration(pub [u8; 16]);

/// The snapshot of a link whose output has `uuid`.
pub fn record(
    par: &bald_par::Par,
    ImageUuid(uuid): ImageUuid,
    CacheGeneration(generation): CacheGeneration,
    direct_files: Vec<Option<usize>>,
    files: &[InputFile<'_>],
    linked: &mut PatchSource<'_>,
) -> Snapshot {
    let mut by_name: FxHashMap<&str, Option<usize>> =
        FxHashMap::with_capacity_and_hasher(linked.objects.len(), Default::default());
    for (index, object) in linked.objects.iter().enumerate() {
        by_name.entry(object.name.as_str()).and_modify(|index| *index = None).or_insert(Some(index));
    }
    // The linked objects of a repeated name, by where their bytes are.
    let mut repeated: FxHashMap<(&str, usize), Option<usize>> = FxHashMap::default();
    if by_name.values().any(Option::is_none) {
        for (index, object) in linked.objects.iter().enumerate() {
            if by_name.get(object.name.as_str()) == Some(&None) {
                (repeated.entry((object.name.as_str(), object.data.as_ptr() as usize)))
                    .and_modify(|index| *index = None)
                    .or_insert(Some(index));
            }
        }
    }
    // The object a member of `archive` was linked as. Members may share a
    // name, and the link may have left some of them out.
    let linked_as = |name: &str, data: &[u8], archive: Option<&[u8]>| -> Option<Option<usize>> {
        let found = *by_name.get(name)?;
        let Some(archive) = archive else { return Some(found) };
        let Some(index) = found else {
            return Some(repeated.get(&(name, data.as_ptr() as usize)).copied().flatten());
        };
        let object = linked.objects[index].data;
        let same = std::ptr::eq(object.as_ptr(), data.as_ptr())
            // A thin archive's member, or a copy, lies elsewhere.
            || !archive.as_ptr_range().contains(&object.as_ptr()) && object == data;
        same.then_some(found)
    };
    let mut protected: FxHashSet<AtomId> =
        (linked.folds.iter()).flat_map(|(atom, representative)| [atom, representative]).collect();
    protected.extend(std::mem::take(&mut linked.order_inputs));
    let member = |name: &str, member: String, data: &[u8], archive: Option<&[u8]>| -> MemberRecord {
        let mut providers = Providers::default();
        let kind = match linked_as(name, data, archive) {
            Some(Some(index)) => MemberKind::Linked(object_record(index, linked, &protected)),
            // One input name cannot identify multiple output contributions.
            // Unchanged copies can still null-link; an edit must replan all.
            Some(None) => MemberKind::Linked(ObjectRecord { structure: None, sections: Vec::new() }),
            None => MemberKind::Unlinked { symbols: selection_symbols(name, data, Some(&mut providers)) },
        };
        MemberRecord {
            name: member,
            // Inspection already identifies changed loose files. Only the
            // general archive placer needs a member-level equality shortcut.
            content: if archive.is_none() || (linked.incremental.is_none() && can_omit_member_hash(&kind, data)) {
                0
            } else {
                probe_hash(data)
            },
            loading: crate::loading::Loading::of(data).unwrap_or(crate::loading::Loading::UNKNOWN),
            providers,
            kind,
        }
    };
    let files = {
        (par.iter(files))
            .map_par(|par, file| match &file.members {
                None => FileRecord {
                    path: file.path.clone(),
                    archive: false,
                    members: vec![member(&file.path, String::new(), file.data, None)],
                },
                Some(members) => FileRecord {
                    path: file.path.clone(),
                    archive: true,
                    members: (par.iter(members))
                        .map(|&(name, data)| member(name, member_name(&file.path, name), data, Some(file.data)))
                        .collect(),
                },
            })
            .collect()
    };
    let unsigned_hashes = std::mem::take(&mut linked.unsigned_hashes);
    Snapshot { uuid, generation, unsigned_hashes, direct_files, files, debug_map: Default::default() }
}

/// A member's own name, inside the archive's `path(...)`.
pub fn member_name(archive: &str, full: &str) -> String {
    (full.strip_prefix(archive))
        .and_then(|rest| rest.strip_prefix('('))
        .and_then(|rest| rest.strip_suffix(')'))
        .unwrap_or(full)
        .to_owned()
}

/// What archive selection reads of a member: its external names, and which
/// of them are data. A member the link left out stays out while these are
/// unchanged.
pub fn selection_symbols(name: &str, data: &[u8], providers: Option<&mut Providers>) -> u64 {
    selection_digest(name, data, providers).unwrap_or(u64::MAX)
}

/// MAX is reserved for unavailable evidence in existing snapshots.
pub fn selection_digest(name: &str, data: &[u8], mut providers: Option<&mut Providers>) -> Option<u64> {
    let mut hash = 0x243F_6A88_85A3_08D3u64;
    let mut add = |bytes: &[u8]| {
        let value = probe_hash(bytes);
        hash = (hash ^ value).wrapping_mul(0x0000_0100_0000_01B3);
        value
    };
    match bald_macho_input::archive::scan_archive_symbols(name, data) {
        Ok(Some(symbols)) => {
            for (defined, data) in symbols.defined.into_iter().zip(symbols.data) {
                // Only data overrides a common that a loaded object declares.
                add(if data { b"D" } else { b"T" });
                let provider = add(defined.bytes());
                if let Some(providers) = providers.as_mut() {
                    providers.push(provider);
                }
            }
            for undefined in symbols.undefined {
                add(b"U");
                add(undefined.bytes());
            }
        }
        // Unusual layouts: every external symbol, as the full parser reads it.
        Ok(None) => match bald_macho_input::parse_bytes(name.to_owned(), data) {
            Ok(object) => {
                for symbol in object.symbols.iter().filter(|symbol| symbol.is_ext()) {
                    add(&[symbol.n_type, symbol.n_sect]);
                    let provider = add(object.sym_name(symbol));
                    if (symbol.is_defined_sect() || symbol.is_common() || symbol.is_absolute())
                        && let Some(providers) = providers.as_mut()
                    {
                        providers.push(provider);
                    }
                }
            }
            Err(_) => return None,
        },
        Err(_) => return None,
    }
    if let Some(providers) = providers {
        providers.finish();
    }
    (hash != u64::MAX).then_some(hash)
}

fn object_record(index: usize, linked: &PatchSource<'_>, protected: &FxHashSet<AtomId>) -> ObjectRecord {
    placed_object_record(&linked.objects[index], |atom_index| {
        let id = AtomId::from_indices_unchecked(index, atom_index);
        let Some(placement) = linked.placements.get(id) else { return AtomPlacement::Unplaced };
        let output = linked.section_offsets.get(placement.out_sec.index()).map(|&base| base + placement.offset);
        AtomPlacement::at(output, || protected.contains(&id))
    })
}

pub enum AtomPlacement {
    Unplaced,
    Invalid,
    Shared(FileOffset),
    Exclusive(FileOffset),
}

impl AtomPlacement {
    pub fn at(output: Option<u64>, shared: impl FnOnce() -> bool) -> Self {
        match output {
            None => Self::Invalid,
            Some(at) if shared() => Self::Shared(FileOffset::new(at)),
            Some(at) => Self::Exclusive(FileOffset::new(at)),
        }
    }
}

/// Only exclusive, unmodified atoms can receive plain-byte edits.
pub fn placed_object_record(object: &MachoObject<'_>, placed: impl Fn(usize) -> AtomPlacement) -> ObjectRecord {
    let unpatchable = ObjectRecord { structure: None, sections: Vec::new() };
    let Ok(original) = bald_macho_input::parse_bytes(object.name.clone(), object.data) else {
        return unpatchable;
    };
    if !supported(&original) {
        return unpatchable;
    }
    let mut sections: Vec<SectionRecord> = (original.sections.iter())
        .map(|section| SectionRecord {
            content: 0,
            windows: window_bytes(&original, section),
            patchable: plain(section),
            atoms: Default::default(),
        })
        .collect();
    for (atom_index, atom) in object.sections.iter().enumerate() {
        let place = placed(atom_index);
        if atom.is_zerofill() || atom.size == 0 {
            continue;
        }
        let output = match place {
            AtomPlacement::Unplaced => continue,
            AtomPlacement::Invalid => return unpatchable,
            AtomPlacement::Shared(at) | AtomPlacement::Exclusive(at) => at.get(),
        };
        let Some((home, section)) = (original.sections.iter().enumerate()).find(|(_, section)| {
            !section.is_zerofill()
                && atom.offset >= section.offset
                && u64::from(atom.offset) + atom.size <= u64::from(section.offset) + section.size
        }) else {
            return unpatchable;
        };
        let record = &mut sections[home];
        if atom.rewritten().is_some() || matches!(place, AtomPlacement::Shared(_)) {
            record.patchable = false;
        }
        record.atoms.push(AtomRecord { start: u64::from(atom.offset - section.offset), size: atom.size, output });
    }
    // Placed plain bytes are proved against the output by the patcher.
    // Keep hashes for derived and unplaced sections, where bytes alone do
    // not describe what the linker generated or discarded.
    for (section, recorded) in original.sections.iter().zip(&mut sections) {
        if !recorded.patchable || recorded.atoms.is_empty() {
            recorded.content = content(&original, section);
        }
    }
    ObjectRecord { structure: std::num::NonZeroU64::new(structure(&original)), sections }
}

#[test]
fn missing_output_is_invalid_even_for_an_exclusive_atom() {
    assert!(matches!(AtomPlacement::at(None, || unreachable!()), AtomPlacement::Invalid));
    assert!(matches!(AtomPlacement::at(Some(0), || true), AtomPlacement::Shared(at) if at.get() == 0));
    assert!(matches!(AtomPlacement::at(Some(8), || false), AtomPlacement::Exclusive(at) if at.get() == 8));
}
