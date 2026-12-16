use bald_input_archive::lto::{EncodedName, LiteralName, Port, format, parts};
use bald_input_archive::{display_name, encoded_module_name, lto_module_name};

#[test]
fn port_identifiers_retain_exact_member_names_offsets_and_internal_identity() {
    for (input, elf, macho, display) in [
        ("lib.a(at 88:b.o)", "lib.a(b.o at 88)", "lib.a(b.o)88", "lib.a(b.o)"),
        (
            "x.a(at 456:path/long name.o)",
            "x.a(path/long name.o at 456)",
            "x.a(path/long name.o)456",
            "x.a(path/long name.o)",
        ),
        ("x.o", "x.o", "x.o", "x.o"),
    ] {
        assert_eq!(encoded_module_name(EncodedName(input), false), elf);
        assert_eq!(encoded_module_name(EncodedName(input), true), macho);
        assert_eq!(display_name(input), display);
    }
    assert_ne!(
        encoded_module_name(EncodedName("a.a(at 8:a.o)"), false),
        encoded_module_name(EncodedName("a.a(at 80:a.o)"), false)
    );
}

#[test]
fn friendly_duplicate_member_names_keep_link_owned_offset_identity() {
    let storage = bald_input_storage::LinkStorage::new();
    let first = storage.retain("lib.a(same.o)".to_owned()).as_str();
    let second = storage.retain("lib.a(same.o)".to_owned()).as_str();
    storage.note_lto_archive_member(first, 5, 88);
    storage.note_lto_archive_member(second, 5, 2800);
    assert_eq!(display_name(first), "lib.a(same.o)");
    assert_eq!(lto_module_name(first, false), "lib.a(same.o at 88)");
    assert_eq!(lto_module_name(second, false), "lib.a(same.o at 2800)");
    assert_eq!(lto_module_name(second, true), "lib.a(same.o)2800");
    let copied = first.to_owned();
    assert_eq!(lto_module_name(&copied, false), copied);
}

#[test]
fn literal_offset_text_cannot_override_the_member_header() {
    let storage = bald_input_storage::LinkStorage::new();
    let name = storage.retain("lib.a(at 7:x.o)".to_string()).as_str();
    assert_eq!(parts(LiteralName(name), 5), None);
    assert_eq!(lto_module_name(name, false), name);
    assert_eq!(parts(LiteralName("(at 7:x.o)"), 0), None);
    storage.note_lto_archive_member(name, 5, 88);
    let (path, member, at) = parts(LiteralName(name), 5).unwrap();
    assert_eq!((path, member, at.get()), ("lib.a", "at 7:x.o", 88));
    assert_eq!(format(path, member, at, Port::Macho), "lib.a(at 7:x.o)88");
    assert_eq!(lto_module_name(name, false), "lib.a(at 7:x.o at 88)");
    assert_eq!(lto_module_name(name, true), "lib.a(at 7:x.o)88");
}
