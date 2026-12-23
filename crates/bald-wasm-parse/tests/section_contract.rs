use bald_wasm_binary::binary::{name, section};
use bald_wasm_parse::parse::parse;

fn object(sections: &[(u8, &[u8])]) -> Vec<u8> {
    let mut bytes = b"\0asm\x01\0\0\0".to_vec();
    for &(id, body) in sections {
        section(&mut bytes, id, body);
    }
    let mut linking = Vec::new();
    name(&mut linking, "linking");
    linking.push(2);
    section(&mut bytes, 0, &linking);
    bytes
}
fn reversed(first: u8, second: u8) {
    let body = |id| {
        if id == 5 { &b"\x01\x00\x00"[..] } else { &b"\x00"[..] }
    };
    let bytes = object(&[(first, body(first)), (second, body(second))]);
    assert!(parse("bad.o".into(), &bytes).is_err());
}
#[test]
fn imports_before_types() {
    reversed(2, 1);
}
#[test]
fn functions_before_imports() {
    reversed(3, 2);
}
#[test]
fn tables_before_functions() {
    reversed(4, 3);
}
#[test]
fn memories_before_tables() {
    reversed(5, 4);
}
#[test]
fn tags_before_memories() {
    reversed(13, 5);
}
#[test]
fn globals_before_tags() {
    reversed(6, 13);
}
#[test]
fn exports_before_globals() {
    reversed(7, 6);
}
#[test]
fn elements_before_exports() {
    reversed(9, 7);
}
#[test]
fn code_before_data_count() {
    reversed(10, 12);
}
#[test]
fn data_before_code() {
    reversed(11, 10);
}

#[test]
fn proposal_section_order_and_interleaved_custom_sections_are_valid() {
    let mut sections = Vec::new();
    for id in [1, 2, 3, 4, 5, 13, 6, 7, 9, 12, 10, 11] {
        sections.push((id, if id == 5 { &b"\x01\x00\x00"[..] } else { &b"\x00"[..] }));
        sections.push((0, &[1, b'x'][..]));
    }
    assert!(parse("valid.o".into(), &object(&sections)).is_ok());
}
fn exported(index: u8, duplicate: bool) -> Vec<u8> {
    let mut exports = vec![if duplicate { 2 } else { 1 }];
    name(&mut exports, "foo");
    exports.extend_from_slice(&[0, index]);
    if duplicate {
        name(&mut exports, "foo");
        exports.extend_from_slice(&[0, 0]);
    }
    object(&[(1, &[1, 0x60, 0, 0]), (3, &[1, 0]), (7, &exports), (10, &[1, 2, 0, 0x0b])])
}
#[test]
fn export_function_index_is_in_bounds() {
    assert!(parse("bad.o".into(), &exported(1, false)).is_err());
}
#[test]
fn export_function_index_does_not_wrap() {
    assert!(parse("bad.o".into(), &exported(127, false)).is_err());
}
/// Names may repeat, as in wasm-ld: LLVM copies `export_name` onto the
/// bitcast wrappers it makes, and export selection picks the body.
#[test]
fn duplicate_export_names_are_kept() {
    let bytes = exported(0, true);
    let parsed = parse("dup.o".into(), &bytes).unwrap();
    assert_eq!(parsed.exports, vec![("foo".into(), 0), ("foo".into(), 0)]);
}
#[test]
fn valid_function_export_is_preserved() {
    let bytes = exported(0, false);
    let parsed = parse("valid.o".into(), &bytes).unwrap();
    assert_eq!(parsed.exports, vec![("foo".into(), 0)]);
}

fn producer_object(fields: &[(&str, &[&str])]) -> Vec<u8> {
    let mut payload = Vec::new();
    name(&mut payload, "producers");
    payload.push(fields.len() as u8);
    for (field, tools) in fields {
        name(&mut payload, field);
        payload.push(tools.len() as u8);
        for tool in *tools {
            name(&mut payload, tool);
            name(&mut payload, "1");
        }
    }
    let mut bytes = object(&[]);
    section(&mut bytes, 0, &payload);
    bytes
}
#[test]
fn producer_fields_and_names_follow_the_object_contract() {
    for fields in [
        vec![("bogus", &["tool"][..])],
        vec![("language", &["C", "C"][..])],
        vec![("language", &["C"][..]), ("language", &["Rust"][..])],
    ] {
        assert!(parse("bad.o".into(), &producer_object(&fields)).is_err());
    }
    let fields = [("language", &["C", "Rust"][..]), ("processed-by", &["C"][..]), ("sdk", &["SDK"][..])];
    let bytes = producer_object(&fields);
    let parsed = parse("valid.o".into(), &bytes).unwrap();
    assert_eq!(parsed.producers.len(), 4);
}
#[test]
fn future_linking_subsections_are_opaque_but_not_repeatable() {
    let mut bytes = b"\0asm\x01\0\0\0".to_vec();
    let mut linking = Vec::new();
    name(&mut linking, "linking");
    linking.extend_from_slice(&[2, 9, 3, 1, 2, 3]);
    section(&mut bytes, 0, &linking);
    assert!(parse("future.o".into(), &bytes).is_ok());
    linking.extend_from_slice(&[9, 0]);
    let mut repeated = b"\0asm\x01\0\0\0".to_vec();
    section(&mut repeated, 0, &linking);
    assert!(parse("duplicate.o".into(), &repeated).is_err());
}

/// LLVM's reader, and so wasm-ld, refuses "out of order section type: 0".
#[test]
fn metadata_sections_follow_the_data_section_in_order() {
    let custom = |label: &str| {
        let mut body = Vec::new();
        name(&mut body, label);
        match label {
            "linking" => body.push(2),
            "reloc.x" => body.extend([1, 0]),
            "name" | "x" => {}
            _ => body.push(0),
        }
        body
    };
    let read = |labels: &[&str]| {
        let mut bytes = b"\0asm\x01\0\0\0".to_vec();
        section(&mut bytes, 1, b"\0");
        for &label in labels {
            match label {
                "data" => section(&mut bytes, 11, b"\0"),
                _ => section(&mut bytes, 0, &custom(label)),
            }
        }
        parse("order.o".into(), &bytes).map(|_| ())
    };
    let ordered = ["x", "data", "x", "linking", "reloc.x", "name", "producers", "x", "target_features", "reloc.x"];
    read(&ordered).unwrap();
    for labels in [
        &["linking", "data"][..],
        &["producers", "linking"],
        &["target_features", "linking"],
        &["name", "linking"],
        &["linking", "producers", "name"],
        &["linking", "target_features", "producers"],
        &["x", "reloc.x", "linking"],
        &["linking", "producers", "producers"],
    ] {
        let error = format!("{:#}", read(labels).unwrap_err());
        assert!(error.contains("out of order"), "{labels:?}: {error}");
    }
}

/// Relocations whose section index names metadata were dropped, leaving the
/// section they were for unrelocated. wasm-ld finds "invalid relocation offset".
#[test]
fn relocations_of_metadata_sections_are_refused() {
    let object = |target: u8, count: u8| {
        let mut bytes = b"\0asm\x01\0\0\0".to_vec();
        for (label, body) in [
            (".debug_x", vec![0; 8]),
            ("linking", vec![2, 8, 4, 1, 3, 2, 0]),
            ("reloc.x", [&[target, count][..], if count == 0 { &[] } else { &[9, 4, 0, 0] }].concat()),
        ] {
            let mut payload = Vec::new();
            name(&mut payload, label);
            payload.extend(body);
            section(&mut bytes, 0, &payload);
        }
        parse("relocs.o".into(), &bytes).map(|_| ())
    };
    object(0, 1).unwrap();
    object(1, 0).unwrap();
    let error = format!("{:#}", object(1, 1).unwrap_err());
    assert!(error.contains("relocations against a metadata section"), "{error}");
}

/// A missing global, tag or table has no null value to give a weak
/// reference; LLVM's reader refuses one ("undefined weak global symbol").
#[test]
fn undefined_globals_are_not_weak() {
    let object = |kind: u8, flags: u8| {
        let mut imports = vec![1];
        name(&mut imports, "env");
        name(&mut imports, "s");
        imports.extend(match kind {
            2 => &[3, 0x7f, 0][..],
            4 => &[4, 0, 0],
            _ => &[1, 0x6f, 0, 1],
        });
        let mut linking = Vec::new();
        name(&mut linking, "linking");
        linking.extend([2, 8, 4, 1, kind, flags, 0]);
        let mut bytes = b"\0asm\x01\0\0\0".to_vec();
        for (id, body) in [(1, &[1, 0x60, 0, 0][..]), (2, &imports), (0, &linking)] {
            section(&mut bytes, id, body);
        }
        parse("weak.o".into(), &bytes).map(|_| ())
    };
    for kind in [2, 4, 5] {
        object(kind, 0x10).unwrap();
        let error = format!("{:#}", object(kind, 0x11).unwrap_err());
        assert!(error.contains("undefined weak"), "{kind}: {error}");
    }
}
