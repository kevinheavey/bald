use bald_pe_relink_artifact::pdb_names_image;

#[test]
fn a_pdb_names_only_the_image_with_its_guid_and_age() {
    fn put(bytes: &mut [u8], at: usize, value: &[u8]) {
        bytes[at..at + value.len()].copy_from_slice(value);
    }
    let words = |values: &[u32]| values.iter().flat_map(|value| value.to_le_bytes()).collect::<Vec<u8>>();
    let guid: [u8; 16] = std::array::from_fn(|i| i as u8 + 1);
    // One section at 0x200, whose debug directory names a CodeView record.
    let mut image = vec![0; 0x400];
    put(&mut image, 0x3c, &words(&[0x40]));
    put(&mut image, 0x40, b"PE\0\0\x64\x86\x01\0");
    put(&mut image, 0x54, &[240, 0]);
    put(&mut image, 0x58, &[0x0b, 0x02]);
    put(&mut image, 0x58 + 112 + 6 * 8, &words(&[0x1000, 28]));
    put(&mut image, 0x58 + 240 + 8, &words(&[0x200, 0x1000, 0x200, 0x200]));
    put(&mut image, 0x20c, &words(&[2]));
    put(&mut image, 0x218, &words(&[0x240]));
    put(&mut image, 0x240, b"RSDS");
    put(&mut image, 0x244, &guid);
    put(&mut image, 0x254, &words(&[7]));
    // Blocks: header, free map, directory map, directory, info stream.
    let mut pdb = vec![0; 5 * 4096];
    put(&mut pdb, 0, b"Microsoft C/C++ MSF 7.00\r\n\x1aDS\0\0\0");
    put(&mut pdb, 32, &words(&[4096, 1, 5, 16, 0, 2]));
    put(&mut pdb, 2 * 4096, &words(&[3]));
    put(&mut pdb, 3 * 4096, &words(&[2, 0, 28, 4]));
    put(&mut pdb, 4 * 4096 + 8, &words(&[7]));
    put(&mut pdb, 4 * 4096 + 12, &guid);
    let directory = tempfile::tempdir().unwrap();
    let paths = ["app.exe", "app.pdb"].map(|name| directory.path().join(name));
    let names = |image: &[u8], pdb: &[u8]| {
        std::fs::write(&paths[0], image).unwrap();
        std::fs::write(&paths[1], pdb).unwrap();
        pdb_names_image(&paths[0], &paths[1])
    };
    assert!(names(&image, &pdb));
    for at in [4 * 4096 + 8, 4 * 4096 + 27] {
        let mut other = pdb.clone();
        other[at] ^= 1;
        assert!(!names(&image, &other));
    }
    assert!(!names(&image, &pdb[..4 * 4096]));
    assert!(!names(&image[..0x250], &pdb));
    assert!(!names(&[], &[]));
}
