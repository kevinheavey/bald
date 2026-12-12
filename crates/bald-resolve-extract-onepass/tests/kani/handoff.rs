{
    // The fixture passes the same three immutable inputs through all three
    // stages. Check the complete state read by plan.rs, including the
    // identity of the root's entry, before using it as a fresh input.
    let ExtractionView::Object(consumer) = files[0].extraction_view() else { unreachable!() };
    let strong = consumer.symbols[0].binding == bald_elf_types::STB_GLOBAL;
    let earlier = !consumer.symbols[1].undefined;
    assert!(end == 3 && pre.is_none() && on_parsed.is_none());
    assert!(roots.undefined.is_empty() && roots.forced.is_empty());
    let expected = prepared_map(earlier);
    assert!(map.buckets.len() == 1);
    let actual = &map.buckets[0];
    let wanted = &expected.buckets[0];
    assert!(actual.entries.len() == wanted.entries.len());
    assert!(actual.table.0.len() == wanted.table.0.len());
    assert!(actual.definers.is_empty());
    for i in 0..2 {
        assert!(actual.table.0[i] == wanted.table.0[i]);
        let (a, b) = (&actual.entries[i], &wanted.entries[i]);
        assert!(a.confirm == b.confirm && a.len == b.len && a.bucket == b.bucket);
        assert!(a.first == b.first && a.definers == b.definers);
        assert!(a.object.load(Relaxed) == b.object.load(Relaxed));
        assert!(a.shared.load(Relaxed) == b.shared.load(Relaxed));
        assert!(a.local_ref.load(Relaxed) == b.local_ref.load(Relaxed));
    }
    let demand = prepared_roots(&map, strong);
    assert!(roots_list.len() == demand.len());
    if strong {
        check_root(roots_list[0], demand[0]);
    }
    for i in 0..3 {
        match (member(i), prepared_member(files, i)) {
            (None, None) => {}
            (Some((a, ma)), Some((b, mb))) => {
                assert!(std::ptr::eq(a.0, b.0) && std::ptr::eq(ma, mb));
            }
            _ => unreachable!(),
        }
    }
    kani::cover!(strong && !earlier, "strong demand reaches planning");
    kani::cover!(strong && earlier, "satisfied dependent reaches planning");
    kani::cover!(!strong, "weak demand reaches planning without a root");
    // End the first-stage check here. Only the final harness calls
    // the actual planner or inspects the resulting selection.
    None
}
