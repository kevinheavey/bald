//! Persist source-owned synthetic cells without conflating local symbol names.
use bald_macho_incr_slots_state::local_slots::{LocalSlot, LocalSlots};
use bald_macho_incr_state::ImportState;
use bald_macho_names::NameId;
use bald_macho_patch_snapshot::record::IncrementalSource;
use rustc_hash::FxHashSet;
/// Locals cannot be referenced by other source objects. Only the owner of
/// each cell must survive a patch: all of that owner's references are relocated.
pub fn record(link: &IncrementalSource<'_>) -> Option<LocalSlots> {
    let mut slots = LocalSlots::default();
    for (entries, name) in [(&link.imports.local_got_symbol, "__got"), (&link.imports.tlv_symbol, "__thread_ptrs")] {
        if entries.is_empty() {
            continue;
        }
        let section = link.sections.iter().find(|section| section.sectname == name)?;
        let mut owners = vec![u32::MAX; usize::try_from(section.extent.allocated() / 8).ok()?];
        for (&id, &address) in entries {
            let offset = address.checked_sub(section.addr)?;
            if offset % 8 != 0 {
                return None;
            }
            let entry = owners.get_mut(usize::try_from(offset / 8).ok()?)?;
            let owner = id.object().index() as u32;
            if *entry != u32::MAX && *entry != owner {
                return None;
            }
            *entry = owner;
        }
        for (index, object) in owners.into_iter().enumerate() {
            if object != u32::MAX {
                slots.push(LocalSlot { object, slot: section.addr + index as u64 * 8 });
            }
        }
    }
    Some(slots)
}

/// Full writer selector cells and strings follow input contributions; stub
/// addresses preserve its first-reference order without another source scan.
fn objc(
    link: &IncrementalSource<'_>,
    cursors: &[u64],
    arch: bald_macho_core::Arch64,
) -> bald_macho_incr_slots_state::objc_slots::Slots {
    let start = |seg: &str, name: &str| {
        link.sections
            .iter()
            .enumerate()
            .find(|(_, section)| section.segname == seg && section.sectname == name)
            .map(|(index, section)| section.addr + cursors[index])
            .unwrap_or(0)
    };
    let refs = start("__DATA", "__objc_selrefs");
    let mut string = start("__TEXT", "__objc_methname");
    let width = match arch {
        bald_macho_core::Arch64::Arm64 => 32,
        bald_macho_core::Arch64::X86_64 => 13,
    };
    let base = link.imports.objc_stub.values().copied().min().unwrap();
    let mut names = vec![None; link.imports.objc_stub.len()];
    for (&name, &stub) in &link.imports.objc_stub {
        names[((stub - base) / width) as usize] = Some((stub, name));
    }
    let ordered = names.into_iter().enumerate().map(|(index, entry)| {
        let (stub, name) = entry.expect("contiguous Objective-C stub addresses");
        let slot = bald_macho_incr_slots_state::objc_slots::ObjcSlot {
            stub,
            selref: refs + index as u64 * 8,
            string,
            span: 8,
            users: Default::default(),
        };
        string += (link.names.get(name).len() - b"_objc_msgSend$".len() + 1) as u64;
        slot
    });
    bald_macho_incr_slots_state::objc_slots::Slots::ordered(width.try_into().unwrap(), ordered)
}
/// Selector stubs have one strong underlying runtime import per source object.
pub fn objc_references(refs: &mut Vec<String>, weak: &mut Vec<String>, has_selectors: bool) {
    if has_selectors {
        if !refs.iter().any(|name| name == "_objc_msgSend") {
            refs.push("_objc_msgSend".into());
        }
        weak.retain(|name| name != "_objc_msgSend");
    }
}

pub fn selectors(
    objects: &[bald_macho_input::MachoObject<'_>],
    placements: &bald_macho_core::MachoPlacements,
    names: &bald_macho_names::ObjectNames,
    slots: &rustc_hash::FxHashMap<bald_macho_names::NameId, u64>,
    oi: usize,
) -> bald_macho_incr_slots_state::selector_refs::SelectorRefs {
    if slots.is_empty() {
        return Default::default();
    }
    let object = &objects[oi];
    let Some(arch) = bald_macho_core::Arch::from_cputype(object.cputype) else {
        return Default::default();
    };
    let mut values = Vec::new();
    for (ai, section) in object.sections.iter().enumerate() {
        if placements.get(bald_macho_ids::AtomId::from_indices_unchecked(oi, ai)).is_none() {
            continue;
        }
        for r in &section.relocs {
            if !r.is_extern()
                || !matches!(bald_macho_core::import_ref_kind(arch, r.r_type()), Some(bald_macho_core::ImportRef::Call))
            {
                continue;
            }
            let name = names.get(bald_macho_ids::InputSymbolId::from_indices_unchecked(oi, r.symbolnum() as usize));
            if let Some(&stub) = slots.get(&name) {
                values.push(stub);
            }
        }
    }
    bald_macho_incr_slots_state::selector_refs::SelectorRefs::from_values(values.into_iter())
}

/// The imports only dead code or an IR input refers to. Dylib exports that
/// nothing refers to are left out: a stub's are not read, so the provider
/// the link gave such a name need not be the first that exports it.
fn unlinked_references(
    source: &bald_macho_patch_snapshot::record::PatchSource<'_>,
    link: &bald_macho_patch_snapshot::record::IncrementalSource<'_>,
) -> Vec<NameId> {
    let mut unseen: FxHashSet<NameId> =
        link.import_ordinal.keys().copied().filter(|name| !link.imports.names.contains(name)).collect();
    let mut found: Vec<NameId> = (link.lto_facts.references.iter())
        .filter_map(|(name, _)| link.names.find(name))
        .filter(|name| unseen.remove(name))
        .collect();
    for (oi, object) in source.objects.iter().enumerate() {
        if unseen.is_empty() {
            break;
        }
        for (si, symbol) in object.symbols.iter().enumerate() {
            if symbol.is_stab() || !symbol.is_ext() || !(symbol.is_undef() || symbol.is_common()) {
                continue;
            }
            let name = link.object_names.get(bald_macho_ids::InputSymbolId::from_indices_unchecked(oi, si));
            if unseen.remove(&name) {
                found.push(name);
            }
        }
    }
    found
}

/// Count and serialize selectors against the very same link. A source
/// with no objects needs no architecture unless it requests selector stubs.
pub fn imports(
    source: &bald_macho_patch_snapshot::record::PatchSource<'_>,
    cursors: &[u64],
    mut references: impl Iterator<Item = u64>,
) -> Option<Vec<ImportState>> {
    let link = source.incremental.as_ref()?;
    let slots = &link.imports;
    let objc = if slots.objc_stub.is_empty() {
        if references.next().is_some() {
            return None;
        }
        Default::default()
    } else {
        let arch = bald_macho_core::Arch::from_cputype(source.objects.first()?.cputype)?.as_64()?;
        let mut table = objc(link, cursors, arch);
        table.count(references)?;
        table
    };
    let names: FxHashSet<NameId> = (slots.names.iter().copied())
        .chain(unlinked_references(source, link))
        .chain(slots.stub.keys().copied())
        .chain(slots.got.keys().copied())
        .chain(slots.tlv.keys().copied())
        .chain(slots.objc_stub.keys().copied())
        .collect();
    // Sort compact identities and strings before constructing the larger
    // records. Moving every record during sorting penalizes dense slot tables.
    let mut names: Vec<_> =
        names.into_iter().map(|name| (name, bald_macho_names::lossy_string(link.names.get(name)))).collect();
    names.sort_unstable_by(|left, right| left.1.cmp(&right.1));
    Some(
        names
            .into_iter()
            .map(|(name, spelling)| ImportState {
                name: spelling,
                kind: if let Some(slot) = slots.objc_stub.get(&name) {
                    bald_macho_incr_state::ImportKind::Selector(objc.get(*slot).expect("ordered selector slot"))
                } else {
                    bald_macho_incr_state::ImportKind::Ordinary {
                        ordinal: if link.globals.contains_key(&name) {
                            0
                        } else {
                            link.import_ordinal.get(&name).map_or_else(
                                || {
                                    if slots.names.contains(&name) {
                                        i64::from(bald_macho_types::BIND_SPECIAL_DYLIB_FLAT_LOOKUP)
                                    } else {
                                        0
                                    }
                                },
                                |ordinal| ordinal.raw(),
                            )
                        },
                        weak: link.weak_imports.contains(&name),
                        weak_definition: !link.globals.contains_key(&name) && link.weak_dylib_imports.contains(&name),
                        held: false,
                        stub: slots.stub.get(&name).copied(),
                    }
                },
                got: slots.got.get(&name).copied(),
                tlv: slots.tlv.get(&name).copied(),
            })
            .collect(),
    )
}

#[test]
fn selectors_follow_their_source_and_only_require_architecture_when_present() {
    use bald_macho_patch_snapshot::record::PatchSource;
    let mut source = PatchSource {
        objects: vec![],
        placements: bald_macho_core::MachoPlacements::new([]),
        folds: Default::default(),
        section_offsets: vec![],
        unsigned_hashes: vec![],
        incremental: Some(IncrementalSource {
            island_growth: Default::default(),
            lto_facts: Default::default(),
            weak_dylib_imports: Default::default(),
            has_weak_exports: false,
            dead_strip: false,
            optional_dylibs: vec![],
            left_out_dylibs: Vec::new(),
            left_out_exports: Default::default(),
            has_weak_dylib_exports: false,
            has_weak_rust_dylib_exports: false,
            names: Default::default(),
            object_names: bald_macho_names::ObjectNamesBuilder::default().finish(),
            globals: Default::default(),
            sections: vec![],
            imports: Default::default(),
            import_ordinal: Default::default(),
            weak_imports: Default::default(),
        }),
    };
    assert!(imports(&source, &[], std::iter::empty()).unwrap().is_empty());
    assert!(imports(&source, &[], std::iter::once(32)).is_none());
    let link = source.incremental.as_mut().unwrap();
    let a = link.names.intern_unchecked(b"_objc_msgSend$a");
    let b = link.names.intern_unchecked(b"_objc_msgSend$b");
    link.imports.objc_stub.insert(a, 32);
    assert!(imports(&source, &[], std::iter::empty()).is_none());
    source.objects = vec![bald_macho_input::MachoObject::empty(bald_macho_types::CPU_TYPE_ARM)];
    assert!(imports(&source, &[], std::iter::empty()).is_none());
    for (cpu, width) in [(bald_macho_types::CPU_TYPE_ARM64, 32), (bald_macho_types::CPU_TYPE_X86_64, 13)] {
        source.objects = vec![bald_macho_input::MachoObject::empty(cpu)];
        for (first, second) in [(a, b), (b, a)] {
            let slots = &mut source.incremental.as_mut().unwrap().imports.objc_stub;
            slots.insert(first, 32);
            slots.insert(second, 32 + width);
            assert!(imports(&source, &[], [33].into_iter()).is_none());
            let rows = imports(&source, &[], [32, 32].into_iter()).unwrap();
            assert_eq!(rows.len(), 2);
            for (i, row) in rows.iter().enumerate() {
                let bald_macho_incr_state::ImportKind::Selector(slot) = &row.kind else { panic!() };
                let head = (i == 0) == (first == a);
                assert_eq!(slot.stub, if head { 32 } else { 32 + width });
                assert_eq!(slot.users.live, if head { 2 } else { 0 });
            }
        }
    }
}
