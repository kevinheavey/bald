use bald_elf_replace_elf::Writes;

#[cfg(kani)]
fn check_copies<const N: usize>(ops: [(usize, usize, usize); 2]) -> [u8; 4] {
    let old: [u8; 4] = kani::any();
    let mut writes = Writes::default();
    let mut out = [0; N];
    let retained = old.len().min(N);
    out[..retained].copy_from_slice(&old[..retained]);
    let mut expected = out;
    for (src, dst, size) in ops {
        writes.copy(
            bald_elf_replace_elf::OriginalOffset(src as u64),
            bald_elf_replace_elf::OutputOffset(dst as u64),
            size as u64,
        );
        expected[dst..dst + size].copy_from_slice(&old[src..src + size]);
    }
    let mut dirty = Vec::new();
    writes.prepare_copies(&old, N as u64).unwrap().store_in(&mut out, &mut dirty).unwrap();
    assert_eq!(dirty.len(), ops.len());
    for (i, (_, dst, size)) in ops.into_iter().enumerate() {
        assert_eq!(dirty[i], dst..dst + size);
    }
    for i in 0..N {
        assert_eq!(out[i], expected[i]);
    }
    old
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn structural_copies_exchange_ranges() {
    let old = check_copies::<4>([(0, 2, 2), (2, 0, 2)]);
    kani::cover!(old[0] != old[2], "two ranges exchange distinct bytes");
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn structural_copies_read_truncated_sources() {
    let old = check_copies::<3>([(2, 0, 2), (1, 2, 1)]);
    kani::cover!(old[1] != old[3], "truncation removes a needed source");
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn structural_copies_grow_the_file() {
    let old = check_copies::<5>([(1, 0, 2), (0, 2, 3)]);
    kani::cover!(old[2] != 0, "old bytes reach a grown destination");
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn structural_copies_restore_overwritten_identity() {
    let old = check_copies::<4>([(0, 1, 2), (2, 2, 1)]);
    kani::cover!(old[1] != old[2], "later identity restores an overwritten byte");
}

#[test]
fn three_ordered_copies_match_an_immutable_image() {
    let old = [0xa0, 0xb1, 0xc2, 0xd3];
    for len in 3..=5 {
        let mut moves = Vec::new();
        for size in 0..=len.min(old.len()) {
            for src in 0..=old.len() - size {
                for dst in 0..=len - size {
                    moves.push((src, dst, size));
                }
            }
        }
        for &a in &moves {
            for &b in &moves {
                for &c in &moves {
                    let mut writes = Writes::default();
                    let mut actual = old.to_vec();
                    actual.resize(len, 0);
                    let mut expected = actual.clone();
                    for (src, dst, size) in [a, b, c] {
                        writes.copy(
                            bald_elf_replace_elf::OriginalOffset(src as u64),
                            bald_elf_replace_elf::OutputOffset(dst as u64),
                            size as u64,
                        );
                        expected[dst..dst + size].copy_from_slice(&old[src..src + size]);
                    }
                    let mut dirty = Vec::new();
                    writes.prepare_copies(&old, len as u64).unwrap().store_in(&mut actual, &mut dirty).unwrap();
                    assert_eq!(actual, expected, "len={len} moves={:?}", [a, b, c]);
                    for (i, byte) in actual.iter().enumerate() {
                        if *byte != old.get(i).copied().unwrap_or(0) {
                            assert!(dirty.iter().any(|range| range.contains(&i)));
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn forward_copy_past_the_old_chunk_boundary_then_byte_write() {
    let chunk = 4 << 20;
    let mut file: Vec<u8> = (0..chunk + 127).map(|i| (i % 251) as u8).collect();
    let mut writes = Writes::default();
    writes.copy(
        bald_elf_replace_elf::OriginalOffset(0),
        bald_elf_replace_elf::OutputOffset(7),
        (file.len() - 7) as u64,
    );
    writes.put(chunk as u64, b"ELF".to_vec());
    let mut expected = file.clone();
    expected[7..].copy_from_slice(&file[..file.len() - 7]);
    expected[chunk..chunk + 3].copy_from_slice(b"ELF");
    let mut dirty = Vec::new();
    writes.prepare_copies(&file, file.len() as u64).unwrap().store_in(&mut file, &mut dirty).unwrap();
    bald_test_support_par::par(|par| writes.store_in(par, &mut file)).unwrap();
    assert_eq!(dirty.len(), 1);
    assert_eq!(dirty[0], 7..file.len());
    assert!(file == expected);
}

#[test]
fn invalid_copies_and_mismatched_output_are_rejected() {
    let original = *b"abcd";
    for (src, dst, size) in [(4, 0, 1), (2, 3, 2), (u64::MAX, 1, 2), (1, u64::MAX, 2)] {
        let mut writes = Writes::default();
        writes.copy(bald_elf_replace_elf::OriginalOffset(1), bald_elf_replace_elf::OutputOffset(0), 1);
        writes.copy(bald_elf_replace_elf::OriginalOffset(src), bald_elf_replace_elf::OutputOffset(dst), size);
        assert!(writes.prepare_copies(&original, 4).is_err());
    }
    let mut writes = Writes::default();
    writes.copy(bald_elf_replace_elf::OriginalOffset(1), bald_elf_replace_elf::OutputOffset(0), 1);
    let mut out = *b"abc";
    let mut dirty = Vec::new();
    assert!(writes.prepare_copies(&original, 4).unwrap().store_in(&mut out, &mut dirty).is_err());
    assert_eq!(&out, b"abc");
    assert!(dirty.is_empty());
}
