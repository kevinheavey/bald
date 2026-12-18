use bald_c2_inputs::{Graph, Inputs};

fn manifest(command: &[u8]) -> Vec<u8> {
    let mut bytes = b"BC26\x64\x86\x00\x11".to_vec();
    bytes.extend_from_slice(command);
    for (i, records) in
        [b"Dplain\0Dkeep_local\0".as_slice(), b"Dfetch\0Dloaded\0", b"Dkeep_one\0Dkeep_two\0", b"Dunused\0"]
            .into_iter()
            .enumerate()
    {
        bytes.extend([b'G', u8::from(i == 0)]);
        bytes.extend((i as u32).to_le_bytes());
        bytes.extend([0; 8]);
        bytes.extend_from_slice(records);
    }
    bytes.push(b'!');
    bytes
}

#[test]
fn optional_roots_observe_the_end_of_ordinary_extraction() {
    let inputs = Inputs::parse(&manifest(b"Oloaded\0Oabsent\0Oplain\0Ifetch\0Bkeep_[olt]*\0")).unwrap();
    let mut graph = Graph::new(&inputs, false).unwrap();
    graph.select(0, &inputs.units[0]).unwrap();
    for expected in [1, 2] {
        assert_eq!(graph.next_member(&inputs.units), Some(expected));
        graph.select(expected, &inputs.units[expected]).unwrap();
    }
    assert_eq!(graph.next_member(&inputs.units), None);
    for name in [b"keep_local".as_slice(), b"keep_one", b"keep_two", b"fetch"] {
        assert!(graph.external.contains(name));
    }
    for name in [b"loaded".as_slice(), b"absent", b"plain", b"unused"] {
        assert!(!graph.external.contains(name));
    }
    let mut expected = Vec::new();
    for name in [b"keep_one", b"keep_two"] {
        expected.extend((u32::MAX - 2).to_le_bytes());
        expected.extend(8u32.to_le_bytes());
        expected.extend(name);
    }
    assert_eq!(graph.selection(&inputs.units).unwrap(), expected);
}

#[test]
fn legacy_or_per_member_optional_records_are_rejected() {
    let mut old = manifest(b"Okeep_one\0");
    old[3] = b'5';
    old[7] = 1;
    assert!(Inputs::parse(&old).is_err());
    let mut late = manifest(b"");
    late.pop();
    late.extend_from_slice(b"B*\0!");
    assert!(Inputs::parse(&late).is_err());
}
