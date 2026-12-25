use bald_macho_ids::{AtomId, InputSymbolId};
use bald_macho_incr_live::placement::{defines_external, slot};
use bald_macho_incr_live::{atom_key, atom_symbols};
use bald_macho_incr_refs::commons::allocated;
use bald_macho_incr_state::{AtomState, GlobalState, IncrState, ObjectState, SectionState};
use bald_macho_names::NameId;
use bald_macho_patch_snapshot::record::{IncrementalSource, PatchSource};
use rustc_hash::{FxHashMap, FxHashSet};
/// The state of the image with `uuid`, or `None` if the link was not
/// incremental.
pub fn record(uuid: [u8; 16], source: &PatchSource<'_>) -> Option<IncrState> {
    let link = source.incremental.as_ref()?;
    let objects = &source.objects;
    // Per-atom flags, indexed from each object's first atom: a hash set of
    // every fold took a tenth of the recording.
    let starts: Vec<usize> = (objects.iter())
        .scan(0, |next, object| {
            let start = *next;
            *next += object.sections.len();
            Some(start)
        })
        .collect();
    let atoms = objects.iter().map(|object| object.sections.len()).sum();
    let flag = |id: AtomId| starts[id.object().index()] + id.section().index();
    // An atom another object's atom was folded into must keep its bytes.
    let mut shared = vec![false; atoms];
    let mut folded = vec![false; atoms];
    for (&atom, &representative) in &source.folds {
        folded[flag(atom)] = true;
        if atom.object() != representative.object() {
            shared[flag(representative)] = true;
        }
    }
    let folded = |id: AtomId| folded[flag(id)];
    let mut cursor = vec![0u64; link.sections.len()];
    let mut states = Vec::with_capacity(objects.len());
    let mut names = FxHashSet::with_capacity_and_hasher(objects.len(), Default::default());
    // The frames the layout weighed, to slot them as it did.
    let frames: u64 = (objects.iter().enumerate())
        .flat_map(|(object_index, object)| {
            (object.sections.iter().enumerate()).filter_map(move |(atom_index, atom)| {
                let id = AtomId::from_indices_unchecked(object_index, atom_index);
                (atom.in_segment(bald_macho_types::Segment::Text)
                    && atom.is_section(bald_macho_types::SectionKind::EhFrame))
                .then_some((id, atom.size))
            })
        })
        .filter(|&(id, _)| source.placements.get(id).is_some() && !folded(id))
        .map(|(_, size)| size)
        .sum();
    // Code takes the room level the layout chose from the same atoms.
    let code: Vec<u64> = (objects.iter().enumerate())
        .flat_map(|(object_index, object)| {
            (object.sections.iter().enumerate()).filter_map(move |(atom_index, atom)| {
                let id = AtomId::from_indices_unchecked(object_index, atom_index);
                (atom.flags & bald_macho_types::S_ATTR_PURE_INSTRUCTIONS != 0).then_some((id, atom.size))
            })
        })
        .filter(|&(id, _)| source.placements.get(id).is_some() && !folded(id))
        .map(|(_, size)| size)
        .collect();
    let slack = bald_incremental_slots::IncrementalSlack {
        frames: bald_macho_core::eh_frame_slack(frames),
        code: bald_incremental_slots::incremental_code_level(
            &code,
            objects.first().is_some_and(|object| object.cputype == bald_macho_types::CPU_TYPE_ARM64),
        ),
    };
    let mut flat = FxHashSet::default();
    for (object_index, object) in objects.iter().enumerate() {
        // Changed-object lookup is by name. A repeated input would otherwise
        // replace just one of its contributions and certify the stale others.
        // Different members of an archive may share a name: the lookup
        // refuses an edit to one of those, and other objects patch.
        let member = object.name.ends_with(')') && object.name.contains('(');
        if !names.insert((object.name.as_str(), if member { object.data.as_ptr() as usize } else { 0 })) {
            return None;
        }
        let mut atoms = Vec::new();
        let by_atom = atom_symbols(object);
        let mut ranks: FxHashMap<(&str, &str), usize> = FxHashMap::default();
        for (atom_index, atom) in object.sections.iter().enumerate() {
            let rank = ranks.entry(bald_macho_literal_fold::key_names(atom)).or_default();
            *rank += 1;
            let id = AtomId::from_indices_unchecked(object_index, atom_index);
            let Some(placement) = source.placements.get(id) else {
                continue;
            };
            if folded(id) {
                // A label of a losing copy names the copy selected instead,
                // which another object may hold: record it as an empty
                // atom's, whose address tells no patch whose label it is.
                if source.folds.get(&id).is_some_and(|kept| kept.object() != id.object())
                    && by_atom[atom_index].iter().any(|&symbol| {
                        let symbol = &object.symbols[symbol];
                        !symbol.is_ext() && !bald_macho_core::is_temporary_name(object.sym_name(symbol))
                    })
                {
                    atoms.push(AtomState {
                        key: atom_key(object, atom_index, *rank - 1, &by_atom[atom_index]),
                        addr: link.sections.get(placement.out_sec.index())?.addr + placement.offset,
                        size: 0,
                        slot: 0,
                        out_sec: u32::try_from(placement.out_sec.index()).ok()?,
                        section_attrs: atom.flags & !bald_macho_types::SECTION_TYPE,
                        pinned: true,
                        shared: false,
                        end_label: true,
                    });
                }
                continue;
            }
            let section = link.sections.get(placement.out_sec.index())?;
            let slot = slot(atom, slack) + link.island_growth.get(&id).copied().unwrap_or(0);
            let end = &mut cursor[placement.out_sec.index()];
            *end = (*end).max(placement.offset + slot);
            atoms.push(AtomState {
                key: atom_key(object, atom_index, *rank - 1, &by_atom[atom_index]),
                addr: section.addr + placement.offset,
                size: atom.size,
                slot,
                out_sec: u32::try_from(placement.out_sec.index()).ok()?,
                section_attrs: atom.flags & !bald_macho_types::SECTION_TYPE,
                pinned: defines_external(object, &by_atom[atom_index]) || shared[flag(id)],
                shared: shared[flag(id)],
                end_label: bald_macho_incr_symtab_stale::has_end_label(object, atom_index, &by_atom[atom_index]),
            });
        }
        let mut seen = FxHashSet::default();
        let (mut refs, mut weak_refs) = bald_macho_incr_import_strength::references::<false>(object, |symbol_index| {
            let name = link.object_names.get(InputSymbolId::from_indices_unchecked(object_index, symbol_index));
            allocated(&mut cursor, link, name, &object.symbols[symbol_index]);
            if link.imports.objc_stub.contains_key(&name) {
                return None;
            }
            let resolved = link.globals.contains_key(&name)
                || link.import_ordinal.contains_key(&name)
                || link.imports.names.contains(&name);
            // `-undefined dynamic_lookup` lets dead code name what nothing
            // defines. An archive member that comes to define it would load.
            let unresolved = !resolved
                && link.dead_strip
                && object.symbols[symbol_index].is_undef()
                && !bald_macho_names::unreported_undefined(link.names.get(name))
                && !link.names.get(name).starts_with(b"_objc_msgSend$");
            if unresolved {
                flat.insert(name);
            }
            ((resolved || unresolved) && seen.insert(name)).then(|| name_string(link, name))
        });
        let selector_refs = bald_macho_incr_refs::slots::selectors(
            objects,
            &source.placements,
            &link.object_names,
            &link.imports.objc_stub,
            object_index,
        );
        let symbol_name =
            |symbol| link.names.get(link.object_names.get(InputSymbolId::from_indices_unchecked(object_index, symbol)));
        let placed = |atom| source.placements.get(AtomId::from_indices_unchecked(object_index, atom)).is_some();
        let mut dead_refs = if link.dead_strip {
            bald_macho_incr_import_strength::dead_references(
                object,
                &refs,
                |atom| placed(atom) && !folded(AtomId::from_indices_unchecked(object_index, atom)),
                symbol_name,
            )
        } else {
            bald_macho_incr_import_strength::dropped_references(object, &refs, placed, symbol_name)
        };
        if !selector_refs.is_empty() {
            dead_refs.retain(|name| name != "_objc_msgSend");
        }
        bald_macho_incr_refs::slots::objc_references(&mut refs, &mut weak_refs, !selector_refs.is_empty());
        states.push(ObjectState {
            commons: bald_macho_incr_refs::commons::shape(object, |name| {
                link.names
                    .find(name)
                    .is_some_and(|name| matches!(link.globals.get(&name), Some(bald_macho_core::Def::Common { .. })))
            }),
            selector_refs,
            name: object.name.clone(),
            atoms,
            refs,
            weak_refs,
            dead_refs,
            weak_copies: (bald_macho_live::roots::weak_copies(object))
                .map(|(symbol_index, hidden)| {
                    let name = link.object_names.get(InputSymbolId::from_indices_unchecked(object_index, symbol_index));
                    (name_string(link, name), hidden)
                })
                .collect(),
            tentative: bald_macho_incr_refs::commons::declared(object),
        });
    }
    // Codegen may remove an IR declaration while its source still determines
    // the load command's strength. Keep those declarations on an immutable
    // generated contribution, independently of native users of the same name.
    if let Some(index) = objects.iter().position(|object| object.lto_generated) {
        let object = &mut states[index];
        for (name, weak) in &link.lto_facts.references {
            let Some(id) = link.names.find(name) else { continue };
            if link.globals.contains_key(&id) || !link.import_ordinal.contains_key(&id) {
                continue;
            }
            let name = name_string(link, id);
            if !object.refs.contains(&name) {
                object.refs.push(name.clone());
                object.dead_refs.push(name.clone());
                if *weak {
                    object.weak_refs.push(name.clone());
                }
            } else if !weak {
                object.weak_refs.retain(|old| old != &name);
            }
        }
        object.weak_refs.sort_unstable();
        object.weak_refs.dedup();
        object.dead_refs.sort_unstable();
        object.dead_refs.dedup();
    }
    let mut globals = bald_macho_incr_refs::globals(source, link);
    // Without LTO there is nothing to mark, so no name is copied into it.
    let mut indices: FxHashMap<_, _> = if link.lto_facts.definitions.is_empty() {
        FxHashMap::default()
    } else {
        globals.iter().enumerate().map(|(i, global)| (global.name.clone(), i)).collect()
    };
    for (name, weak) in &link.lto_facts.definitions {
        let name = bald_macho_names::lossy_string(name);
        if let Some(&index) = indices.get(&name) {
            globals[index].flags |= GlobalState::LTO;
        } else {
            indices.insert(name.clone(), globals.len());
            globals.push(GlobalState {
                name,
                addr: 0,
                definer: None,
                flags: GlobalState::LTO | if *weak { GlobalState::WEAK } else { 0 },
            });
        }
    }
    // The stub and GOT tables are the linker's own: their used slots end
    // at the last one assigned.
    for (index, section) in link.sections.iter().enumerate() {
        let (slots, width): (Vec<u64>, u64) = match bald_macho_types::SectionKind::of(&section.sectname) {
            bald_macho_types::SectionKind::Stubs => (
                (link.imports.stub.values().chain(link.imports.weak_stub.values()).copied()).collect(),
                u64::from(section.reserved2.max(1)),
            ),
            bald_macho_types::SectionKind::Got => (
                (link
                    .imports
                    .got
                    .values()
                    .chain(link.imports.local_got.values())
                    .chain(link.imports.local_got_symbol.values())
                    .copied())
                .collect(),
                8,
            ),
            bald_macho_types::SectionKind::CompactUnwind
            | bald_macho_types::SectionKind::EhFrame
            | bald_macho_types::SectionKind::ObjcImageInfo
            | bald_macho_types::SectionKind::ModInitFunc
            | bald_macho_types::SectionKind::ModTermFunc
            | bald_macho_types::SectionKind::InitOffsets
            | bald_macho_types::SectionKind::CgProfile
            | bald_macho_types::SectionKind::StubHelper
            | bald_macho_types::SectionKind::ObjcStubs
            | bald_macho_types::SectionKind::ThreadPtrs
            | bald_macho_types::SectionKind::UnwindInfo
            | bald_macho_types::SectionKind::Other => continue,
        };
        cursor[index] = slots.iter().map(|&slot| slot - section.addr + width).max().unwrap_or(0);
    }
    // Dead definitions that left the globals still satisfy their references.
    for (object_index, object) in objects.iter().enumerate().take(if flat.is_empty() { 0 } else { usize::MAX }) {
        for (symbol_index, symbol) in object.symbols.iter().enumerate() {
            if !symbol.is_stab() && symbol.is_ext() && !symbol.is_undef() {
                flat.remove(&link.object_names.get(InputSymbolId::from_indices_unchecked(object_index, symbol_index)));
            }
        }
    }
    let mut imports = bald_macho_incr_refs::slots::imports(
        source,
        &cursor,
        states.iter().flat_map(|object| object.selector_refs.values()),
    )?;
    imports.extend(flat.into_iter().map(|name| bald_macho_incr_state::ImportState {
        name: name_string(link, name),
        kind: bald_macho_incr_state::ImportKind::Ordinary {
            ordinal: i64::from(bald_macho_types::BIND_SPECIAL_DYLIB_FLAT_LOOKUP),
            weak: link.weak_imports.contains(&name),
            weak_definition: false,
            held: false,
            stub: None,
        },
        got: None,
        tlv: None,
    }));
    let sections = (link.sections.iter().zip(cursor))
        .map(|(section, cursor)| SectionState {
            segname: section.segname.clone(),
            sectname: section.sectname.clone(),
            flags: section.flags,
            align_pow2: section.align_pow2,
            addr: section.addr,
            offset: u64::from(section.offset),
            size: section.extent.allocated(),
            cursor,
        })
        .collect();
    Some(IncrState {
        optional_dylibs: link.optional_dylibs.clone(),
        left_out_dylibs: link.left_out_dylibs.clone(),
        has_weak_exports: link.has_weak_exports,
        has_weak_dylib_exports: link.has_weak_dylib_exports,
        has_weak_rust_dylib_exports: link.has_weak_rust_dylib_exports,
        uuid,
        strings_used: 0,
        object_bytes: objects.iter().map(|object| object.data.len() as u64).sum(),
        sections,
        globals,
        imports,
        local_got: (link.imports.local_got.iter()).map(|(&name, &slot)| (name_string(link, name), slot)).collect(),
        local_symbol_slots: bald_macho_incr_refs::slots::record(link)?,
        objects: states,
    })
}
fn name_string(link: &IncrementalSource<'_>, name: NameId) -> String {
    bald_macho_names::lossy_string(link.names.get(name))
}
