use bald_pe_msvc_inputs::archive::{Kind, promote};
use bald_pe_msvc_inputs::manifest::{CLASS, Manifest, index_names};

fn native() -> Vec<u8> {
    // A direct COFF definition with no code, used only for symbol discovery.
    let mut bytes = vec![0; 42];
    bytes[..2].copy_from_slice(&0x8664u16.to_le_bytes());
    bytes[8..12].copy_from_slice(&20u32.to_le_bytes());
    bytes[12] = 1;
    bytes[20..23].copy_from_slice(b"foo");
    bytes[32..34].copy_from_slice(&(-1i16).to_le_bytes());
    bytes[36] = 2;
    bytes[38] = 4;
    bytes
}

#[test]
fn lazy_native_objects_supply_their_own_names_and_do_not_consume_an_ir_group() {
    let mut manifest = Manifest::new(0x8664, false, true, false);
    manifest.automatic(true, true);
    let mut ir = [0u8; 32];
    ir[2..5].copy_from_slice(&[255, 255, 1]);
    ir[6..8].copy_from_slice(&0x8664u16.to_le_bytes());
    ir[12..28].copy_from_slice(&CLASS);
    let mut names = b"\0one\0two\xff\0\0".as_slice();
    manifest.lazy(0, &ir, &mut names).unwrap();
    manifest.lazy(1, &native(), &mut names).unwrap();
    manifest.lazy(2, &ir, &mut names).unwrap();
    assert!(names.is_empty());
    let records = manifest.finish();
    assert!(records.windows(5).any(|s| s == b"Dfoo\0"));
    assert!(records.ends_with(b"Done\0Dtwo\xff\0!"));
}

#[test]
fn index_and_selection_reject_incomplete_or_unknown_objects() {
    for mut names in [b"".as_slice(), b"first\0", b"second"] {
        assert!(index_names(&mut names, |_| Ok(())).is_err());
    }
    let mut kinds = [Kind::Native];
    let object = native();
    let selected = promote(&[0; 8], &[&object], &mut kinds).unwrap();
    assert_eq!(selected.objects, [0]);
    assert!(promote(&[0; 8], &[b""], &mut kinds).is_err());
    assert!(promote(&[0; 8], &[], &mut []).is_err());
}
