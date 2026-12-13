#[test]
fn small_links_do_not_construct_a_shared_searcher() {
    let patterns = (0..8).map(|i| format!("*anchor_{i}*;")).collect::<String>();
    let script = crate::VersionScript::parse(&format!("{{ global: {patterns} local: *; }};")).unwrap();
    let expected = script.classify(b"anchor_7");
    assert!(expected.is_some());
    let classify = |count| script.classify_global::<false>(&vec![b"anchor_7".as_slice(); count], 0);
    for count in [8, 4095] {
        assert_eq!(classify(count), expected);
        assert!(!script.nodes[0].filters[0].has_shared_searcher());
    }
    assert_eq!(classify(4096), expected);
    assert!(script.nodes[0].filters[0].has_shared_searcher());
}
