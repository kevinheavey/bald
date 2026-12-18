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

#[test]
fn conversion_replaces_standalone_inputs_and_keeps_only_named_archive_members() {
    use bald_pe_msvc_inputs::archive::promote;
    let first = header();
    let mut second = first.clone();
    second[32] = 43;
    let archive = bald_pe_implib_archive::write_named(
        b"default.obj",
        &[first.clone(), second.clone()],
        &[(0, "unused.obj".into()), (1, "selected.obj".into())],
        &[(b"first".to_vec(), 0), (b"second".to_vec(), 1)],
    )
    .unwrap();
    let parsed = Archive::parse_serial(&archive).unwrap();
    let at = parsed
        .members
        .iter()
        .find_map(|(_, member)| match member {
            Member::Coff(bytes) if *bytes == second => Some(bytes.as_ptr() as usize - archive.as_ptr() as usize),
            Member::Coff(_) | Member::Thin(_) | Member::Import(_) | Member::Meta => None,
        })
        .unwrap() as u32;
    let inputs = [first.as_slice(), archive.as_slice()];
    let mut kinds = [Kind::Omit, Kind::Omit];
    let records = [u32::MAX - 3, 0, 0, 33, u32::MAX - 3, 1, at, 33].map(u32::to_le_bytes);
    let mut selection = promote(records.as_flattened(), &inputs, &mut kinds).unwrap();
    bald_test_support_par::par(|par| {
        selection
            .convert(par, &inputs, |modules| {
                let &[(i, bytes)] = modules else { panic!("expected a single module") };
                assert_eq!(bytes[32], [42, 43][i]);
                Ok(vec![vec![bytes[32]; 20]])
            })
            .unwrap();
    });
    assert_eq!(selection.converted, [(0, vec![42; 20])]);
    let selected = Archive::parse_serial(&selection.members[0].1).unwrap();
    assert_eq!(selected.index.len(), 1);
    assert_eq!(selected.index[0].0, b"second");
    assert!(selected.names.iter().any(|name| name == "selected.obj"));
    for bad in [[0, 0, 32], [1, at + 1, 32], [2, 0, 33], [1, u32::MAX, u32::MAX]] {
        let row = [u32::MAX - 3, bad[0], bad[1], bad[2]].map(u32::to_le_bytes);
        assert!(promote(row.as_flattened(), &inputs, &mut kinds).is_err());
    }
}

#[test]
fn conversion_collects_inputs_and_errors_in_selection_order() {
    use bald_pe_msvc_inputs::archive::Selection;
    let data = header();
    let inputs = [data.as_slice(); 39];
    let order: [usize; 39] = std::array::from_fn(|i| 38 - i);
    let pending = || Selection { conversions: order.map(|i| (i, 0..data.len())).to_vec(), ..Selection::default() };
    bald_test_support_par::par(|par| {
        let mut selection = pending();
        let batches = std::sync::atomic::AtomicUsize::new(0);
        selection
            .convert(par, &inputs, |modules| {
                assert!((1..=bald_c2_inputs::CONVERSION_BATCH).contains(&modules.len()));
                batches.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                Ok(modules.iter().map(|&(i, _)| vec![i as u8]).collect())
            })
            .unwrap();
        assert_eq!(batches.into_inner(), 8);
        assert!(pending().convert(par, &inputs, |_| Ok(Vec::new())).is_err());
        assert_eq!(selection.converted, order.map(|i| (i, vec![i as u8])));
        let error = pending()
            .convert(par, &inputs, |modules| {
                modules
                    .iter()
                    .map(|&(i, _)| {
                        anyhow::ensure!(![37, 20, 0].contains(&i), "failed on {i}");
                        Ok(vec![i as u8])
                    })
                    .collect()
            })
            .unwrap_err();
        assert_eq!(error.to_string(), "failed on 37");
    });
}
