use bald_c2_inputs::{Graph, Inputs};

#[test]
fn full_debug_needs_owners_without_requesting_an_ipdb() {
    let full = Inputs::parse(b"BC26\x64\x86\x00\x41!").unwrap();
    assert!(full.debug && full.gc && !full.incremental && !full.omit_types);
    let preserved = Inputs::parse(b"BC26\x64\x86\0\0!").unwrap();
    assert!(!preserved.debug && !preserved.incremental && !preserved.omit_types);
    for version in *b"56" {
        let mut bytes = *b"BC25\x64\x86\x00\x02!";
        bytes[3] = version;
        let incremental = Inputs::parse(&bytes).unwrap();
        assert!(incremental.debug && incremental.incremental);
    }
    let release = Inputs::parse(b"BC26\x64\x86\x00\x22!").unwrap();
    assert!(!release.debug && release.incremental && release.omit_types);
    for bytes in [b"BC25\x64\x86\x00\x40!", b"BC26\x64\x86\x00\x60!", b"BC26\x64\x86\x00\x42!"] {
        assert!(Inputs::parse(bytes).is_err());
    }
}

#[test]
fn image_directives_work_with_library_search_disabled() {
    let inputs =
        Inputs::parse(b"BC26\x4c\x01\x00\x14Tentry:custom\0Texport:public=_internal,DATA\0Tthrowingnew:\0!").unwrap();
    let mut graph = Graph::new(&inputs, false).unwrap();
    assert!(graph.throwing_new && !inputs.discover);
    assert!(graph.external.contains(b"_custom".as_slice()));
    assert!(graph.external.contains(b"_internal".as_slice()));
    graph.directives(b"/DEFAULTLIB:unused /EXPORT:fwd=other.func").unwrap();
    assert!(graph.next_member(&inputs.units).is_none());
    assert!(graph.take_libraries().is_none());
    assert!(!graph.external.contains(b"other.func".as_slice()));
    assert!(Inputs::parse(b"BC25\x64\x86\0\x03Tentry:custom\0!").is_err());
    assert!(Inputs::parse(b"BC26\x64\x86\0\x14L/defaultlib:x\0!").is_err());
}

#[test]
fn largest_leaders_belong_to_current_native_units_only() {
    let mut bytes = b"BC26\x64\x86\0\x01N\x01".to_vec();
    bytes.extend([0; 12]);
    bytes.extend(b"Dfoo\0Zfoo\0!");
    let inputs = Inputs::parse(&bytes).unwrap();
    assert_eq!(inputs.units[0].largest, inputs.units[0].defines);
    for tag in *b"MGP" {
        bytes[8] = tag;
        assert!(Inputs::parse(&bytes).is_err());
    }
    bytes[3] = b'5';
    bytes[8] = b'N';
    assert!(Inputs::parse(&bytes).is_err());
    assert!(Inputs::parse(b"BC26\x64\x86\0\x01Zfoo\0!").is_err());
}
