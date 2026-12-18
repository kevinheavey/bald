use bald_coff_archive::{Archive, Member};
use bald_pe_msvc_inputs::manifest::{CLASS, Manifest};
use bald_pe_msvc_inputs::thin::{Catalog, is_thin, unindexed_ir, whole};
use std::path::Path;

fn fixture() -> Vec<u8> {
    fn add_header(bytes: &mut Vec<u8>, name: &str, size: usize) {
        bytes.extend(format!("{name:<16}{0:<12}{0:<6}{0:<6}{0:<8}{size:<10}`\n", 0).as_bytes());
    }
    let mut data = bald_ar::THIN_MAGIC.to_vec();
    let names = b"first\0other\0";
    let payload = 12 + names.len();
    let offset = u32::try_from(8 + 60 + payload).unwrap();
    add_header(&mut data, "/", payload);
    for n in [2, offset, offset + 60] {
        data.extend(n.to_be_bytes());
    }
    data.extend(names);
    for member in ["first.obj/", "gone.obj/", "extra.obj/"] {
        add_header(&mut data, member, 32);
    }
    data
}

fn ir() -> [u8; 32] {
    let mut bytes = [0; 32];
    bytes[2..5].copy_from_slice(&[255, 255, 1]);
    bytes[6..8].copy_from_slice(&0x8664u16.to_le_bytes());
    bytes[12..28].copy_from_slice(&CLASS);
    bytes
}

#[test]
fn only_unindexed_inputs_are_opened_for_symbol_discovery() {
    let data = fixture();
    let path = Path::new("libs/library.a");
    let external = Path::new("libs/extra.obj");
    let bytes = ir();
    assert!(is_thin(&data));
    assert!(
        unindexed_ir(path, &data, |p| {
            assert_eq!(p, external);
            true
        })
        .unwrap()
    );
    let mut thin = Catalog::default();
    let extra = thin
        .register(3, path, &data, |p| {
            assert_eq!(p, external);
            Ok(&bytes)
        })
        .unwrap();
    assert_eq!(extra, [(external.to_path_buf(), bytes.as_slice())]);
    let mut manifest = Manifest::new(0x8664, false, false, false);
    assert!(manifest.input(3, &data, false).is_err());
    manifest.automatic(true, false);
    manifest.input(3, &data, false).unwrap();
    let records = manifest.finish();
    let mut expected = Vec::new();
    for (name, offset) in Archive::parse_serial(&data).unwrap().index {
        expected.extend(*b"P\0");
        expected.extend(3u32.to_le_bytes());
        expected.extend(u32::try_from(offset).unwrap().to_le_bytes());
        expected.extend(0u32.to_le_bytes());
        expected.push(b'D');
        expected.extend(name);
        expected.push(0);
    }
    expected.push(b'!');
    assert_eq!(records[8..], expected);
}

#[test]
fn validate_member_header_offsets_and_force_only_selected_native_members() {
    let data = fixture();
    let path = Path::new("dir/sample.lib");
    let first = usize::try_from(Archive::parse_serial(&data).unwrap().index[0].1).unwrap();
    let mut thin = Catalog::default();
    let mut native = [0; 20];
    native[..2].copy_from_slice(&0x8664u16.to_le_bytes());
    let bytes = ir();
    assert!(thin.register(7, path, &data, |_| Ok(&native)).unwrap().is_empty());
    for invalid in [(8, first), (7, 0), (7, first + 1), (7, first + 120)] {
        assert!(thin.select(invalid, path, |_| unreachable!()).is_err());
    }
    assert!(thin.forced(7, &data, [first].into_iter().collect()).is_err());
    let (resolved, _) = thin
        .select((7, first), path, |p| {
            assert_eq!(p, Path::new("dir/first.obj"));
            Ok(&native)
        })
        .unwrap();
    assert_eq!(resolved, Path::new("dir/first.obj"));
    assert!(thin.select((7, first), path, |_| unreachable!()).is_err());
    thin.select((7, first + 60), path, |_| Ok(&bytes)).unwrap();
    assert!(thin.forced(7, &data, [first + 60].into_iter().collect()).unwrap().is_none());
    let forced = thin.forced(7, &data, [first, first + 60].into_iter().collect()).unwrap().unwrap();
    let archive = Archive::parse_serial(&forced).unwrap();
    assert_eq!(archive.index.len(), 1);
    assert_eq!(archive.index[0].0, b"first");
    assert!(!is_thin(&forced));
    let full = whole(path, &data, |_| Ok(&native)).unwrap();
    let members = Archive::parse_serial(&full).unwrap().members;
    assert_eq!(members.iter().filter(|(_, m)| matches!(m, Member::Coff(_))).count(), 3);
    let error = whole(path, &data, |_| anyhow::bail!("unavailable")).unwrap_err();
    assert!(error.to_string().contains("first.obj"));
}
