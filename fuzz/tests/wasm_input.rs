use bald_fuzz::wasm_input::visit;

fn inputs(data: &[u8]) -> Vec<Vec<u8>> {
    let mut inputs = Vec::new();
    visit(data, |bytes| inputs.push(bytes.to_vec()));
    inputs
}

#[test]
fn templates_parse_and_mutations_keep_the_module_header() {
    let header = b"\0asm\x01\0\0\0";
    let original = inputs(&[]);
    assert_eq!(original.len(), 6);
    for object in &original[2..] {
        bald_wasm_parse::parse::parse("seed.o".into(), object).unwrap();
    }
    let changed = inputs(&[1]);
    assert_eq!(changed[0], [1]);
    assert_eq!(changed[1], [header.as_slice(), &[1]].concat());
    for (before, after) in original[2..].iter().zip(&changed[2..]) {
        assert!(after.starts_with(header));
        assert_ne!(before, after);
    }
    assert_eq!(inputs(&[1; 9])[2..], inputs(&[1; 8])[2..]);
    let last = inputs(&[0, 0, 1, 0, 2, 0, 3, 1]);
    for (before, after) in original[2..].iter().zip(&last[2..]) {
        assert_eq!(before[header.len() + 3] ^ 1, after[header.len() + 3]);
    }
    assert_eq!(inputs(&[]), original);
}
