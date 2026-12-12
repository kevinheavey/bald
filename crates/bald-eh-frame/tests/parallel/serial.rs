mod fragment_tests {
    use super::*;
    fn cie(in_off: u32, len: u32, key: u32) -> Rec {
        Rec { in_off, len, payload: super::CieIndex(key), pc_enc: 0, kind: RecKind::Cie }
    }
    fn fde(in_off: u32, len: u32, cie_index: u32, pc_enc: u8) -> Rec {
        Rec { in_off, len, payload: super::CieIndex(cie_index), pc_enc, kind: RecKind::Fde }
    }
    fn key(bytes: &'static [u8]) -> CieKey<'static> {
        CieKey { bytes, opaque: None, relocs: Vec::new() }
    }
    fn parsed() -> Vec<(Vec<Rec>, Vec<CieKey<'static>>)> {
        vec![
            (vec![cie(0, 20, 0), fde(20, 24, 0, 0x1b), fde(44, 32, 0, 0x1b)], vec![key(b"cie-a")]),
            // A duplicate CIE, then a new one owning the last FDE.
            (
                vec![cie(0, 20, 0), fde(20, 24, 0, 0x1b), cie(44, 28, 1), fde(72, 16, 1, 0x03)],
                vec![key(b"cie-a"), key(b"cie-b")],
            ),
        ]
    }
    #[test]
    fn many_sections_deduplicate_across_chunks() {
        const KEYS: [&[u8]; 5] = [b"cie-a", b"cie-b", b"cie-c", b"cie-d", b"cie-e"];
        let build = || -> Vec<(Vec<Rec>, Vec<CieKey<'static>>)> {
            (0..2000usize)
                .map(|section| {
                    let (mut recs, mut keys, mut at) = (Vec::new(), Vec::new(), 0u32);
                    for cie_index in 0..1 + section % 3 {
                        recs.push(cie(at, 20, keys.len() as u32));
                        // Later sections introduce later keys.
                        keys.push(key(KEYS[(section / 400 + cie_index) % KEYS.len()]));
                        at += 20;
                        for _ in 0..section % 4 {
                            recs.push(fde(at, 24, cie_index as u32, 0x1b));
                            at += 24;
                        }
                    }
                    (recs, keys)
                })
                .collect()
        };
        let sections: Vec<_> = (0..2000).map(|file| InputSectionId::from_usize_unchecked(file, 1)).collect();
        let serial = collect_serial(&sections, build()).unwrap();
        let parallel = bald_test_support_par::par(|par| collect_parallel(par, &sections, build())).unwrap();
        let flat = |eh: &EhFrames| -> Vec<(usize, u32, u64, Option<usize>)> {
            eh.frags
                .iter()
                .map(|frag| {
                    let cie = match frag.kind {
                        FragKind::Cie { .. } => None,
                        FragKind::Fde { cie, .. } => Some(cie.index()),
                    };
                    (frag.section.file().index(), frag.in_off, frag.out_off, cie)
                })
                .collect()
        };
        assert_eq!(flat(&serial), flat(&parallel));
        assert_eq!((serial.size, serial.fde_count), (parallel.size, parallel.fde_count));
    }
    #[test]
    fn removed_cies_keep_dense_live_ownership_in_both_collectors() {
        let build = || {
            let mut records = vec![cie(0, 20, 0), cie(40, 20, 1), fde(60, 24, 1, 0x1b)];
            let mut keys = vec![key(b"dead"), key(b"live")];
            retain_live_cies(&mut records, &mut keys);
            vec![(records, keys)]
        };
        let sections = [InputSectionId::from_usize_unchecked(0, 1)];
        let parallel = bald_test_support_par::par(|par| collect_parallel(par, &sections, build())).unwrap();
        for output in [collect_serial(&sections, build()).unwrap(), parallel] {
            assert_eq!(output.frags.len(), 2);
            assert_eq!(output.frags[0].in_off, 40);
            assert_eq!(output.frags[1].in_off, 60);
            assert!(matches!(output.frags[1].kind, FragKind::Fde { cie, .. } if cie.index() == 0));
            assert_eq!(output.fde_count, 1);
        }
    }
    #[test]
    fn serial_and_parallel_fragment_lists_agree() {
        let sections = [InputSectionId::from_usize_unchecked(0, 3), InputSectionId::from_usize_unchecked(1, 5)];
        let serial = collect_serial(&sections, parsed()).unwrap();
        let parallel = bald_test_support_par::par(|par| collect_parallel(par, &sections, parsed())).unwrap();
        // File, input offset, length, output offset and owning CIE/encoding.
        type Flat = (usize, u32, u32, u64, Option<(usize, u8)>);
        let flat = |eh: &EhFrames| -> Vec<Flat> {
            eh.frags
                .iter()
                .map(|frag| {
                    let fde = match frag.kind {
                        FragKind::Cie { .. } => None,
                        FragKind::Fde { cie, pc_enc } => Some((cie.index(), pc_enc)),
                    };
                    (frag.section.file().index(), frag.in_off, frag.len, frag.out_off, fde)
                })
                .collect()
        };
        assert_eq!(flat(&serial), flat(&parallel));
        assert_eq!((serial.size, serial.fde_count), (parallel.size, parallel.fde_count));
        // Six fragments: the second section's first CIE deduplicates away.
        assert_eq!(serial.frags.len(), 6);
        assert_eq!(serial.fde_count, 4);
    }
}
