use bald_input_expansion_group::RawGroup;
use bald_input_expansion_units::{archive, expand_object};
use bald_input_load::{InputContext, mmap_input_meta};
use bald_input_storage::LinkStorage;
use bald_input_types::RawInput;
use std::path::Path;

// ELF64 ET_REL with a null section and an empty section name table.
fn object() -> Vec<u8> {
    let mut data = vec![0; 194];
    data[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    for (i, byte) in [
        (16, 1),
        (18, 62),
        (20, 1),
        (40, 64),
        (52, 64),
        (58, 64),
        (60, 2),
        (62, 1),
        (132, 3),
        (152, 192),
        (160, 1),
        (176, 1),
    ] {
        data[i] = byte;
    }
    data
}

fn check(unit: &RawInput<'_>, len: usize, rank: u32, native: bool) {
    let RawInput::Object(file) = unit else { panic!("expected eager object") };
    assert_eq!(file.origin.archive_name_len() as usize, len);
    assert_eq!(file.origin.rank(), rank);
    assert_eq!(file.origin.native(file.name).is_some(), native);
    assert_eq!(file.origin.load_order(), 0);
    assert!(!file.origin.extracted());
}

#[test]
fn supplied_origin() {
    bald_test_support_par::par(|par| {
        let bytes = object();
        let mut ar = b"!<arch>\n".to_vec();
        for name in ["first.o/", "second.o/"] {
            ar.extend(format!("{name:<16}{:<12}{:<6}{:<6}{:<8}{:<10}\x60\n", 0, 0, 0, 644, bytes.len()).bytes());
            ar.extend(&bytes);
        }
        let storage = LinkStorage::new();
        let ctx = InputContext::new(&storage, Default::default(), false, false, None);
        let (_, time) = mmap_input_meta(par, &ctx, Path::new("Cargo.toml")).unwrap();
        let path = "decoy.a(file.o)";
        assert!(expand_object(par, &ctx, path, &bytes[..8], time, 3, false).is_err());
        for native in [false, true] {
            if native {
                storage.note_native_name(path, b"native\xff.o".to_vec(), 0);
            }
            let RawGroup::One(unit, _) = expand_object(par, &ctx, path, &bytes, time, u32::MAX, false).unwrap() else {
                panic!("expected direct input")
            };
            check(&unit, 0, u32::MAX, native);
        }

        let path = "é(x).a";
        let RawGroup::Many(units, _) = archive::expand(
            par,
            &ctx,
            path,
            &ar,
            false,
            (true, false, false, false),
            (71, false),
            (Path::new(path), 0),
        )
        .unwrap() else {
            panic!("expected whole archive")
        };
        assert_eq!(units.len(), 2);
        for unit in &units {
            check(unit, path.len(), 71, false);
        }
    });
}
