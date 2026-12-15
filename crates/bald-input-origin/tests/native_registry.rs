use bald_input_origin::Origin;
use bald_input_origin::native::{get, register};
use std::sync::Arc;

#[test]
fn same_display_names_and_replacement_character_decoys_are_distinct() {
    let first = String::from("input-\\xff.o");
    let second = first.clone();
    let decoy = String::from("input-\u{fffd}.o");
    let a = register(&first, b"input-\xff.o".to_vec(), 0);
    let b = register(&second, b"input-\xc3.o".to_vec(), 0);
    assert_eq!(get(&first).unwrap().bytes, b"input-\xff.o");
    assert_eq!(get(&second).unwrap().bytes, b"input-\xc3.o");
    assert!(get(&decoy).is_none());
    assert!(Origin::default().native(&first).is_none());
    assert_eq!(Origin::default().with_native(true).native(&first).unwrap().bytes, b"input-\xff.o");
    drop(a);
    assert!(get(&first).is_none());
    assert!(get(&second).is_some());
    drop(b);
    assert!(get(&second).is_none());
}

#[test]
fn snapshots_survive_cleanup_and_old_guards_do_not_erase_replacements() {
    let name = String::from("archive(member)");
    let first = register(&name, b"lib\xff.a(member.o)".to_vec(), 6);
    let snapshot = get(&name).unwrap();
    let second = register(&name, b"lib\xc3.a(member.o)".to_vec(), 6);
    let current = get(&name).unwrap();
    assert!(!Arc::ptr_eq(&snapshot, &current));
    drop(first);
    assert!(Arc::ptr_eq(&get(&name).unwrap(), &current));
    drop(second);
    assert!(get(&name).is_none());
    assert_eq!(snapshot.parts(), (b"lib\xff.a".as_slice(), Some(b"member.o".as_slice())));
    assert_eq!(current.parts(), (b"lib\xc3.a".as_slice(), Some(b"member.o".as_slice())));
}

#[test]
fn native_load_order_keeps_extraction_identity() {
    use bald_input_origin::Origin;
    let regular = Origin::default().try_with_load_order(7, false).unwrap();
    assert_eq!((regular.load_order(), regular.extraction_order()), (7, 0));
    let member = Origin::default().try_with_load_order(8, true).unwrap();
    assert_eq!((member.load_order(), member.extraction_order()), (8, 8));
    let whole = Origin::default().with_archive_name_len(4).try_with_load_order(3, false).unwrap();
    assert_eq!((whole.load_order(), whole.extraction_order()), (3, 0));
}

#[test]
fn malformed_native_boundaries_preserve_the_whole_name() {
    let name = String::from("archive");
    for len in [1, 7, usize::MAX] {
        let _registration = register(&name, b"archive".to_vec(), len);
        assert_eq!(get(&name).unwrap().parts(), (b"archive".as_slice(), None));
    }
}

#[test]
fn thin_lto_uses_three_independent_coordinates() {
    use bald_input_origin::native::{register_lto_member, register_thin_member};
    let name = String::from("�.a(x.o)");
    let _thin = register_thin_member(&name, b"\xff.a(x.o)".to_vec(), 3, b"/tmp/x.o".to_vec());
    let _lto = register_lto_member(&name, "�.a".len(), 2800);
    let native = get(&name).unwrap();
    assert_eq!(native.parts(), (b"\xff.a".as_slice(), Some(b"x.o".as_slice())));
    assert_eq!(
        native.lto_parts(&name),
        Some(bald_input_origin::native::LtoMember { archive: "�.a", member: "x.o", physical_offset: 2800 })
    );
    assert_eq!(native.lto_parts("x"), None);
}

#[test]
fn load_order_and_extraction_bit_never_alias() {
    let origin = Origin::default();
    assert_eq!(size_of::<Origin>(), 12);
    for extracted in [false, true] {
        for order in [0, 0x7fff_ffff] {
            let packed = origin.try_with_load_order(order, extracted).unwrap();
            assert_eq!(packed.load_order(), order as u32);
            assert_eq!(packed.extraction_order(), if extracted { order as u32 } else { 0 });
        }
        assert!(origin.try_with_load_order(0x8000_0000, extracted).is_none());
        assert!(origin.try_with_load_order(usize::MAX, extracted).is_none());
    }
}
