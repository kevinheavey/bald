use bald_dso_selection_policy::collect_nonpositional_common;
use bald_dynamic::SharedObject;
use bald_input_storage::{ArenaAlloc, LinkStorage};
use bald_input_types::DsoId;
use bald_layout_dyn_demand::DemandState;
use bald_layout_dyn_demand::ranks::{DsoRanks, FileRanks, InputRanks};
use bald_resolve_types::{Definition, DynamicSource, NSHARDS, PositionalHistory, Resolution, Shard, intern_extra};
use bald_test_support_elf_images::shared_image;
use bald_test_support_resolution::empty_resolution;

fn resolution<'a>(storage: &'a LinkStorage) -> Resolution<'a> {
    Resolution {
        shards: bald_resolve_types::NameIndex::new(
            (0..NSHARDS).map(|_| Shard::new_in(ArenaAlloc::new(storage))).collect(),
            None,
        ),
        ..empty_resolution(storage.name_hash().keys(), Vec::new())
    }
}

#[test]
fn cached_confirmations_follow_definition_order_after_an_edit() {
    let storage = LinkStorage::new();
    let keys = storage.name_hash().keys();
    let image = shared_image(0x11);
    let mut library =
        bald_test_support_par::par(|par| SharedObject::parse(par, &storage, "lib.so".into(), "lib.so", &image, true))
            .unwrap();
    let check = |dso: &SharedObject<'_>| {
        let expected: Vec<_> = dso.defs.keys().map(|name| bald_resolve_types::name_confirm(keys, name)).collect();
        bald_test_support_par::par(|par| {
            assert_eq!(dso.defs.confirms(par, keys), Some(expected.as_slice()));
        });
    };
    check(&library);
    assert!(library.defs.map_mut().remove(b"f3".as_slice()).is_some());
    check(&library);
}

#[test]
fn positions_preserve_kind_and_generated_tail_gaps() {
    use bald_dso_selection_policy::order::InputOrder;
    use bald_input_types::FileId;
    let order =
        InputOrder { positional: true, ranks: InputRanks { files: FileRanks(&[6, 1, 11]), dsos: DsoRanks(&[2, 4]) } };
    assert_eq!(order.file_position(FileId::from_u32(0)), Some(6));
    assert_eq!(order.dso_position(DsoId::from_u32(0)), Some(2));
    assert_eq!(order.file_position(FileId::from_u32(2)), Some(11));
    assert_eq!(order.dso_position(DsoId::from_u32(2)), None);
    let empty = InputOrder { positional: false, ranks: InputRanks { files: FileRanks(&[]), dsos: DsoRanks(&[]) } };
    assert_eq!(empty.file_position(FileId::from_u32(0)), None);
    assert_eq!(empty.dso_position(DsoId::from_u32(0)), None);
}

#[test]
fn final_common_fallback_respects_visibility_and_the_original_lto_library_read() {
    let storage = LinkStorage::new();
    let mut resolution = resolution(&storage);
    let keys = storage.name_hash().keys();
    let id = intern_extra(&mut resolution.shards, &mut resolution.globals, keys, b"f3");
    resolution.globals[id.index()].def = Definition::Common { size: 8, align: 8 };
    let image = shared_image(0x11);
    let mut library =
        bald_test_support_par::par(|par| SharedObject::parse(par, &storage, "lib.so".into(), "lib.so", &image, true))
            .unwrap();
    for checked in [false, true] {
        for visibility in [0, 1, 2, 3] {
            library.common_checked = checked;
            resolution.globals[id.index()].visibility = visibility;
            let mut state = DemandState::default();
            bald_test_support_par::par(|par| {
                collect_nonpositional_common(par, std::slice::from_ref(&library), &resolution, &mut state)
            });
            assert_eq!(
                state.unresolved.get(b"f3".as_slice()).is_some_and(|d| d.common),
                !checked && visibility == 0,
                "checked={checked}, visibility={visibility}"
            );
        }
    }
    let provider = DsoId::from_usize_unchecked(1);
    resolution.globals[id.index()].visibility = 0;
    resolution.globals[id.index()].def =
        Definition::Dynamic { source: DynamicSource::provider(provider), sym_type: 1, size: 8, weak: false };
    resolution.positional_history.push(PositionalHistory::CommonDefinition { global: id, copy_alignment: 0 });
    let mut state = DemandState::default();
    bald_test_support_par::par(|par| collect_nonpositional_common(par, &[], &resolution, &mut state));
    assert_eq!(state.common_providers.get(b"f3".as_slice()), Some(&provider));
}
