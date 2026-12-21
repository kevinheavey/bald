//! Drive the lazy archive reader through real module and custom section
//! framing, including the linking metadata after the width decision.
use bald_wasm_archive::archive::Lazy;

fn section(bytes: &mut Vec<u8>, id: u8, data: &[u8]) {
    assert!(data.len() < 128);
    bytes.extend([id, u8::try_from(data.len()).unwrap()]);
    bytes.extend(data);
}

fn check(id: u8, payload: &[u8], wide: bool) {
    let mut bytes = b"\0asm\x01\0\0\0".to_vec();
    section(&mut bytes, id, payload);
    // One defined function named "f" in a version-2 linking symbol table.
    section(&mut bytes, 0, b"\x07linking\x02\x08\x06\x01\0\0\0\x01f");
    for target in [None, Some(false), Some(true)] {
        let member = Lazy::read("m.o", &bytes, target);
        if target.is_none_or(|w| w == wide) {
            assert_eq!(member.unwrap().native_definitions(), ["f"]);
        } else {
            assert_eq!(member.err().unwrap().to_string(), "memory width mismatch");
        }
    }
}

#[test]
fn defined_and_imported_memories() {
    for flags in [1, 3, 5, 7] {
        let wide = flags & 4 != 0;
        for limits in [&[0, 0][..], &[1, 127], &[0x80, 1, 0xff, 2]] {
            check(5, &[&[1, flags], limits].concat(), wide);
            check(2, &[&[1, 1, b'm', 1, b'f', 2, flags], limits].concat(), wide);
            check(2, &[&b"\x01\x03env\x0f__linear_memory\x02"[..], &[flags], limits].concat(), wide);
            // An earlier function import forces the general scan.
            check(2, &[&b"\x02\x01a\x01f\0\0\x01m\x01f\x02"[..], &[flags], limits].concat(), wide);
        }
    }
}

#[test]
fn enabled_features_require_an_exact_name() {
    for (list, wide) in [
        (&b"\x00"[..], false),
        (b"\x01-\x08memory64", false),
        (b"\x01+\x08memory64", true),
        (b"\x02+\x08memory63+\x09memory64x", false),
        (b"\x03-\x08memory64+\x08memory64-\x08memory64", true),
        (b"\x02+\x09reference+\x08memory64", true),
    ] {
        check(0, &[&b"\x0ftarget_features"[..], list].concat(), wide);
    }
}

#[test]
fn only_a_needed_scan_reports_truncation() {
    for (id, payload) in
        [(2, &b"\x01\x03env\x0f__linear_memory\x02"[..]), (5, b"\x01"), (0, b"\x0ftarget_features\x01+\x08memory6")]
    {
        let mut bytes = b"\0asm\x01\0\0\0".to_vec();
        section(&mut bytes, id, payload);
        section(&mut bytes, 0, b"\x07linking\x02");
        assert!(Lazy::read("m.o", &bytes, None).is_ok());
        for target in [false, true] {
            let message = Lazy::read("m.o", &bytes, Some(target)).err().unwrap().to_string();
            assert!(message.contains("truncated") || message.contains("LEB128"), "{message}");
        }
    }
}
