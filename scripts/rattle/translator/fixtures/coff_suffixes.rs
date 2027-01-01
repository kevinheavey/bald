//! Many names with matching reverse sort keys. Also observe the exact
//! handling of raw tables with empty fields or no final terminator.
use bald_coff_tail_merge::merge_strings;
use bald_par::Par;

fn large(par: &Par) {
    let mut names = Vec::new();
    for i in 0..8192usize {
        let mut name = vec![(i / 255 + 1) as u8, (i % 255 + 1) as u8];
        for j in 0..(8 + i % 49) {
            name.push([255, 128, b'X', b'Y', b'Z'][j % 5]);
        }
        names.push(name.clone());
        names.push(name[2..].to_vec());
        names.push(name[1..].to_vec());
        names.push(name);
    }
    let mut expected = vec![];
    let mut expected_offsets = vec![];
    for round in 0..3 {
        let mut input = vec![0; 4];
        for name in &names {
            input.extend_from_slice(name);
            input.push(0);
        }
        let len = input.len() as u32;
        input[..4].copy_from_slice(&len.to_le_bytes());
        let (packed, offsets) = merge_strings(par, &input);
        assert_eq!(offsets.len(), names.len());
        assert!(packed.len() < input.len() / 2);
        assert_eq!(&packed[..4], &[0, 0, 0, 0]);
        for (name, &offset) in names.iter().zip(&offsets) {
            let start = offset as usize;
            assert!(start >= 4);
            assert_eq!(&packed[start..start + name.len()], name.as_slice());
            assert_eq!(packed[start + name.len()], 0);
        }
        if round == 0 {
            for group in offsets.chunks_exact(4) {
                assert_eq!(group[0], group[3]);
            }
            // Emit every byte and offset once. Verify the other two
            // permutations against these same bytes and positions.
            println!("{packed:?} {offsets:?}");
            expected = packed;
        } else {
            assert_eq!(expected, packed);
            assert_eq!(expected_offsets, offsets);
        }
        expected_offsets = offsets;
        if round == 0 {
            names.reverse();
            expected_offsets.reverse();
        } else {
            names.rotate_left(127);
            expected_offsets.rotate_left(127);
        }
    }
}

fn main() {
    Par::enter(|par| {
        large(par);
        for &table in &[
            b"\x00\x00\x00\x00".as_slice(),
            b"\x04\x00\x00\x00",
            b"\xff\xff\xff\xff",
            b"size\0",
            b"size\0\0\0",
            b"size\0x\0",
            b"sizeabc",
            b"sizeabcd\0bc",
            b"sizea\0\0ab\0\0ba\0",
            b"size\xff\x80\xc0\0\x80\xc0\0\xc0",
            b"size\0\x01a\0a\0\0\x02a\0",
        ] {
            let (packed, offsets) = merge_strings(par, table);
            // In the original, filtered empty entries do not advance
            // the source offset. Observe it even on a malformed table.
            if table == b"size\0x\0" {
                assert_eq!(packed, [0; 6]);
                assert_eq!(offsets, [4]);
            }
            if table == b"sizeabc" {
                assert_eq!(packed, b"\0\0\0\0abc\0");
                assert_eq!(offsets, [4]);
            }
            println!("{table:?} {packed:?} {offsets:?}");
        }
    });
}
