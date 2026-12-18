use bald_coff_archive::{Archive, Member};
use bald_coff_types::IMAGE_FILE_MACHINE_AMD64 as X64;
use bald_pe_msvc_inputs::archive::{Kind, classify};
use bald_pe_msvc_inputs::manifest::{CLASS, Manifest, gl};

fn header() -> Vec<u8> {
    let mut bytes = vec![0, 0, 255, 255, 1, 0];
    bytes.extend_from_slice(&X64.to_le_bytes());
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend_from_slice(&CLASS);
    bytes.extend_from_slice(&[1, 0, 0, 0, 42]);
    bytes
}

#[test]
fn anonymous_header_needs_the_gl_class_machine_and_size() {
    let mut bytes = header();
    let mut machine = None;
    assert!(gl(&bytes, &mut machine).unwrap());
    assert_eq!(machine, Some(X64));
    assert!(gl(&bytes[..28], &mut machine).is_err());
    assert!(gl(&bytes[..32], &mut machine).is_err());
    bytes[6..8].copy_from_slice(&0x14cu16.to_le_bytes());
    assert!(gl(&bytes, &mut machine).is_err());
    bytes[12] ^= 1;
    assert!(!gl(&bytes, &mut machine).unwrap());
}

#[test]
fn c2_manifest_uses_member_payload_offsets_and_archive_selection_mode() {
    let input = bald_pe_implib_archive::write(b"test.obj", &[header()], &[(b"f".to_vec(), 0)]).unwrap();
    for whole in [true, false] {
        let mut graph = Manifest::new(X64, false, true, false);
        assert!(graph.root(b"bad\0name").is_err());
        graph.root(b"entry").unwrap();
        graph.input(3, &input, whole).unwrap();
        let bytes = graph.finish();
        assert_eq!(&bytes[..16], b"BC25\x64\x86\0\x01Rentry\0G");
        assert_eq!(bytes[16], u8::from(whole));
        let word = |at| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize;
        assert_eq!(word(17), 3);
        let start = word(21);
        assert_eq!(&input[start..start + word(25)], header());
        assert_eq!(&bytes[29..], b"Df\0!");
    }
}

#[test]
fn mixed_archive_remaps_native_offsets_and_drops_gl_definitions() {
    let members = [header(), vec![1; 20], header(), vec![2; 20]];
    let index = [(b"gl".to_vec(), 0), (b"a".to_vec(), 1), (b"b".to_vec(), 3)];
    let input = bald_pe_implib_archive::write(b"test.obj", &members, &index).unwrap();
    let Kind::Mixed(native) = classify(&input, &mut None).unwrap() else { panic!("expected a mixed archive") };
    let archive = Archive::parse_serial(&native).unwrap();
    assert_eq!(archive.index.len(), 2);
    for ((name, offset), (expected, slot)) in archive.index.iter().zip(&index[1..]) {
        assert_eq!(name, expected);
        assert!(
            archive.members.iter().any(|(at, member)| {
                at == offset && matches!(member, Member::Coff(bytes) if *bytes == members[*slot])
            })
        );
    }
}
