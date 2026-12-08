use bald_script::parse_linking_for;
use bald_script_sections::SecCommand;

fn fill_bytes(expression: &str, lld: bool) -> Vec<u8> {
    let text = format!("SECTIONS {{ .probe : {{ FILL({expression}); . += 7; }} }}");
    let script = parse_linking_for(&text, None, false, lld).unwrap();
    let output = script.sections.as_ref().unwrap().output(b".probe").unwrap();
    match &output.body[0] {
        SecCommand::Fill(fill) => fill.bytes.clone(),
        other @ (SecCommand::Assign(_) | SecCommand::Input(_) | SecCommand::Data(_)) => {
            panic!("expected a FILL, got {other:?}")
        }
    }
}

/// Both personalities follow GNU ld (checked against ld.bfd): a bare hex
/// literal is its own byte pattern, whatever its length (LLD #63919), and
/// any other expression fills with its four-byte big-endian value.
#[test]
fn bare_hex_fills_are_byte_patterns_and_expressions_have_four_bytes() {
    let cases: [(&str, &[u8]); 6] = [
        ("0x90", &[0x90]),
        ("0x123", &[0x01, 0x23]),
        ("+(0x1234)", &[0x12, 0x34]),
        ("0x100000000", &[1, 0, 0, 0, 0]),
        ("0x90 + 0", &[0, 0, 0, 0x90]),
        ("144", &[0, 0, 0, 0x90]),
    ];
    for (expression, bytes) in cases {
        for lld in [true, false] {
            assert_eq!(fill_bytes(expression, lld), bytes, "FILL({expression}), lld={lld}");
        }
    }
}

/// A computed fill value that does not fit in 32 bits is an error in
/// ld.lld mode; GNU ld keeps its low four bytes.
#[test]
fn lld_rejects_computed_fill_values_over_32_bits() {
    for (expression, gnu) in [("-1", [0xff; 4]), ("0x100000000 + 0", [0; 4]), ("4294967296", [0; 4])] {
        let text = format!("SECTIONS {{ .probe : {{ FILL({expression}); }} }}");
        assert!(parse_linking_for(&text, None, false, true).is_err(), "FILL({expression})");
        assert_eq!(fill_bytes(expression, false), gnu, "FILL({expression})");
    }
}
