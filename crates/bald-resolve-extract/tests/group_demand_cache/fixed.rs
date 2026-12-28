use super::*;
use bald_resolve_extract_types::expressions::Plan;

fn definitions(count: usize) -> Vec<u8> {
    definitions_with(count, &[])
}

fn definitions_with(count: usize, extra: &[LazySym<'_>]) -> Vec<u8> {
    let names: Vec<_> = (0..count).map(|i| format!("api_{i}")).collect();
    let symbols: Vec<_> =
        names.iter().map(|name| LazySym::StrongDef(name.as_bytes())).chain(extra.iter().copied()).collect();
    dso_image(&symbols)
}

fn provider<'a, 'link>(dso: &'a SharedObject<'link>) -> Input<'a, 'link> {
    Input { library: Some(dso), symbols: &[], metadata: &[], visible: true, grouped: true, rank: 1 }
}

fn meta(keys: &NameHashKeys, name: &[u8]) -> GsymMeta {
    GsymMeta { h: name_bytes_hash(name), c: name_confirm(keys, name), len: name.len() as u32, flags: 0 }
}

#[test]
fn the_empty_query_set_excludes_every_large_library_definition() {
    let storage = LinkStorage::new();
    let keys = storage.name_hash().keys();
    let renames = bald_wrap_rename::build_wrap_rename(&storage, &[]);
    let count_hits = |size, roots, symbols| {
        let image = definitions(size);
        let library = parse_dso(&storage, "large.so", &image, true);
        let inputs = [Input { library: None, symbols, ..provider(&library) }, provider(&library)];
        let scan = bald_test_support_par::par(|par| {
            DemandScan::group_scan(par, keys, &inputs, &[true; 2], &mut None, Some((&roots, &renames)))
        });
        let mut hits = Vec::new();
        // Inspect the prepared index without changing the selection.
        scan.as_ref().as_ref().unwrap().note_summary::<false>(
            keys,
            &[LazySym::StrongUndef(b"api_0")],
            &[meta(keys, b"api_0")],
            &mut hits,
        );
        hits.len()
    };
    assert_eq!(count_hits(4095, Roots::default(), &[]), 1);
    assert_eq!(count_hits(4096, Roots::default(), &[]), 0);
    let missing_meta = [LazySym::StrongUndef(b"api_0")];
    assert_eq!(count_hits(4096, Roots::default(), &missing_meta), 1);
    let plan = Plan { late_names: vec!["later".into()], ..Plan::default() };
    assert_eq!(count_hits(4096, Roots { expressions: Some(&plan), ..Roots::default() }, &[]), 1);
}

#[test]
fn later_members_and_library_references_keep_their_own_slots() {
    let storage = LinkStorage::new();
    let keys = storage.name_hash().keys();
    let renames = bald_wrap_rename::build_wrap_rename(&storage, &[]);
    let image = definitions(4096);
    let reference = dso_image(&[LazySym::StrongUndef(b"api_0")]);
    let library = parse_dso(&storage, "large.so", &image, true);
    let referrer = parse_dso(&storage, "ref.so", &reference, false);
    let metadata = [meta(keys, b"api_4095")];
    let regular = Input {
        library: None,
        symbols: &[LazySym::StrongUndef(b"api_4095")],
        metadata: &metadata,
        visible: true,
        grouped: true,
        rank: 1,
    };
    let files = [regular, provider(&referrer), provider(&library)];
    // The referrer is hidden at the first pass only.
    let mut views =
        files.each_ref().map(|file| bald_resolve_extract_types::group_input::Input { file, visible: true, pass: 0 });
    views[1].visible = false;
    let roots = Roots::default();
    let fixed = Some((&roots, &renames));
    let mut group = bald_test_support_par::par(|par| {
        DemandScan::group_scan(par, keys, &views, &[false, true, true], &mut None, fixed)
    });
    let scan = group.as_mut().as_mut().unwrap();
    let mut hits = Vec::new();
    for name in [b"api_0".as_slice(), b"api_4095"] {
        scan.note_summary::<false>(keys, &[LazySym::StrongUndef(name)], &[meta(keys, name)], &mut hits);
    }
    assert_eq!(hits.len(), 2);
    assert_ne!(hits[0].0, hits[1].0);
    for live in [[false, true, true], [true; 3], [true, false, true], [false, false, true]] {
        group.as_mut().as_mut().unwrap().prepare_group_query(&live);
        assert_eq!(demanded(keys, &files, &[2], &live, &mut group), demanded(keys, &files, &[2], &live, &mut None));
    }
}

#[test]
fn fixed_group_roots_and_wrap_targets_survive_the_filter() {
    let storage = LinkStorage::new();
    let keys = storage.name_hash().keys();
    let renames = bald_wrap_rename::build_wrap_rename(&storage, &["api_5".into()]);
    let image = definitions_with(4096, &[LazySym::StrongDef(b"__wrap_api_5")]);
    let library = parse_dso(&storage, "large.so", &image, true);
    let forced = ["api_7".into()];
    let undefined = ["api_3".into()];
    let roots = Roots { forced: &forced, undefined: &undefined, ..Roots::default() };
    let files = [provider(&library)];
    let group = bald_test_support_par::par(|par| {
        DemandScan::group_scan(par, keys, &files, &[true], &mut None, Some((&roots, &renames)))
    });
    let mut hits = Vec::new();
    for name in [b"api_3".as_slice(), b"api_5", b"api_7", b"__wrap_api_5"] {
        group.as_ref().as_ref().unwrap().note_summary::<false>(
            keys,
            &[LazySym::StrongUndef(name)],
            &[meta(keys, name)],
            &mut hits,
        );
    }
    assert_eq!(hits.len(), 4);
}

#[test]
fn equal_routing_samples_still_get_distinct_demand_slots() {
    let storage = LinkStorage::new();
    let keys = storage.name_hash().keys();
    let renames = bald_wrap_rename::build_wrap_rename(&storage, &[]);
    let names: [&[u8]; 2] = [
        b"renderer_v1_create_context_for_offscreen_surface_with_options",
        b"renderer_v2_create_context_for_offscreen_surface_with_options",
    ];
    let symbols = names.map(LazySym::StrongUndef);
    let metadata = names.map(|name| meta(keys, name));
    assert_eq!(metadata[0].h, metadata[1].h);
    let image = definitions_with(8192, &names.map(LazySym::StrongDef));
    let library = parse_dso(&storage, "large.so", &image, true);
    let regular = Input { library: None, symbols: &symbols, metadata: &metadata, ..provider(&library) };
    let files = [regular, provider(&library)];
    let roots = Roots::default();
    let group = bald_test_support_par::par(|par| {
        DemandScan::group_scan(par, keys, &files, &[true; 2], &mut None, Some((&roots, &renames)))
    });
    let mut hits = Vec::new();
    group.as_ref().as_ref().unwrap().note_summary::<false>(keys, &symbols, &metadata, &mut hits);
    assert_eq!(hits.len(), 2);
    assert_ne!(hits[0].0, hits[1].0);
}
