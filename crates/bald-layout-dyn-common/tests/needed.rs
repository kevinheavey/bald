use bald_dynamic::SharedObject;
use bald_input_storage::LinkStorage;
use bald_layout_dyn_common::needed::{Found, NeededLibraries, closure};

#[test]
fn retention_enumerates_the_original_direct_and_transitive_graph() {
    #[repr(align(8))]
    struct Header([u8; 64]);
    let mut header = Header([0; 64]);
    header.0[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    header.0[16] = 3;
    header.0[18] = 62;
    let storage = LinkStorage::new();
    let dso = |name: &str| {
        bald_test_support_par::par(|par| SharedObject::parse(par, &storage, name.into(), name, &header.0, false))
            .unwrap()
    };
    let mut direct = [dso("A"), dso("B")];
    direct[0].needed = vec![b"C"];
    let mut graph = NeededLibraries::default();
    assert_eq!(closure(&direct, |i| i == 0, &graph).libraries()[0].name, "A");
    graph.libraries = vec![dso("D"), dso("C")];
    graph.line.insert("A".into(), vec![Found::Loaded(1)]);
    graph.loaded = vec![vec![], vec![]];
    for index in [0, 1] {
        let kept = closure(&direct, |i| i == index, &graph);
        assert_eq!(kept.libraries().iter().map(|dso| dso.name.as_str()).collect::<Vec<_>>(), ["A", "C"]);
        assert_eq!(kept.searches().map(|(dso, _)| dso.name.as_str()).collect::<Vec<_>>(), ["A", "C"]);
        direct.swap(0, 1);
        graph.libraries.swap(0, 1);
        graph.line.insert("A".into(), vec![Found::Loaded(index)]);
    }
}
