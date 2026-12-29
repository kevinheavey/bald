use bald_pe_msvc_inputs::manifest::Manifest;

fn weak(target: u32, search: u32) -> Vec<u8> {
    let mut input = vec![0; 20];
    input[..2].copy_from_slice(&0x8664u16.to_le_bytes());
    input[8] = 20;
    input[12] = 3;
    input.extend_from_slice(b"hook\0\0\0\0");
    input.extend_from_slice(&[0, 0, 0, 0, 0, 0, 0, 0, 105, 1]);
    input.extend_from_slice(&target.to_le_bytes());
    input.extend_from_slice(&search.to_le_bytes());
    input.extend_from_slice(&[0; 10]);
    input.extend_from_slice(b"alt\0\0\0\0\0");
    input.extend_from_slice(&[0, 0, 0, 0, 0, 0, 0, 0, 2, 0]);
    input.extend_from_slice(&4u32.to_le_bytes());
    input
}

#[test]
fn incremental_codegen_is_independent_of_section_gc() {
    for (gc, incremental, flags) in [(false, false, 0), (true, false, 1), (false, true, 2), (true, true, 3)] {
        let graph = Manifest::new(0x8664, false, gc, incremental);
        assert_eq!(graph.finish()[7], flags);
    }
}

#[test]
fn only_code_imports_provide_thunks() {
    for (kind, tag) in [(0, b'M'), (1, b'N'), (2, b'N')] {
        let mut input = [0u8; 20];
        input[2..4].fill(255);
        input[6..8].copy_from_slice(&0x8664u16.to_le_bytes());
        input[18] = kind | 4;
        let mut graph = Manifest::new(0x8664, false, true, false);
        graph.unit(0, 100, &input, false).unwrap();
        assert_eq!(graph.finish()[8], tag);
    }
}

#[test]
fn weak_search_does_not_strengthen_an_alias_to_an_undefined_reference() {
    for search in 1..=4 {
        let mut graph = Manifest::new(0x8664, false, true, false);
        graph.directive(b"AlternateName", b"unused=other").unwrap();
        graph.input(0, &weak(2, search), false).unwrap();
        let bytes = graph.finish();
        assert_eq!(&bytes[8..22], b"Aunused=other\0");
        assert_eq!(&bytes[36..42], b"Whook\0");
        assert_eq!(u32::from(bytes[42]), search);
        assert_eq!(&bytes[43..], b"Ralt\0!");
    }
}

#[test]
fn malformed_weak_records_are_rejected() {
    for (target, search) in [(3, 1), (2, 5), (2, 0)] {
        let mut graph = Manifest::new(0x8664, false, true, false);
        assert!(graph.input(0, &weak(target, search), false).is_err());
    }
}
