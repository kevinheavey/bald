use bald_macho_tbd_syntax::properties::has_properties;

#[test]
fn a_document_tag_is_no_node_property() {
    let mut state = 1u64;
    for _ in 0..20_000 {
        let mut text = String::new();
        for _ in 0..12 {
            state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            let parts = [" ", "\t", "\x0c", "\n", "\r", "---", "\n---", "- ", "\n--- !tapi-tbd", " !tapi-tbd"];
            text.push_str(parts[(state >> 33) as usize % parts.len()]);
        }
        // Another tag asks for the same scan, but is never a document's.
        let mut simple = text.clone();
        for (at, _) in text.match_indices('!') {
            let line = text[..at].rsplit(['\n', '\r']).next().unwrap();
            if line.trim_ascii() != "---" {
                simple.replace_range(at..at + 9, "!other-tb");
            }
        }
        assert_eq!(has_properties(&text), has_properties(&simple), "{text:?}");
    }
}

#[test]
fn a_line_of_tags_takes_linear_time() {
    assert!(!has_properties(&format!("a: b{}", " !tapi-tbd".repeat(300_000))));
}
