use bald_output_prepare::{MapRequest, MappedOutput, map_output, subtract_covered};

#[test]
fn covered_writes_leave_all_other_bytes_to_clear() {
    let clear = vec![(4, 10), (20, 40), (9, 12)];
    let covered = vec![(2, 6), (8, 9), (10, 22), (24, 28), (27, 31), (39, 45)];
    let remaining = subtract_covered(clear.clone(), covered.clone());
    for byte in 0..50 {
        let inside = |ranges: &[(u64, u64)]| ranges.iter().any(|&(a, b)| a <= byte && byte < b);
        assert_eq!(inside(&remaining), inside(&clear) && !inside(&covered));
    }
    assert!(remaining.windows(2).all(|w| w[0].1 <= w[1].0));
}

#[test]
fn reused_output_clears_large_unaligned_gaps_and_preserves_neighbors() {
    for workers in [1, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        bald_test_support_par::install(&pool, |_| {
            let file = tempfile::NamedTempFile::new().unwrap();
            let mut expected = vec![91; 20 << 20];
            std::fs::write(file.path(), &expected).unwrap();
            let clear = vec![(4097, (17 << 20) + 7)];
            let retained = vec![((15 << 20) - 32, 16 << 20), ((12 << 20) + 123, 15 << 20)];
            let ranges = subtract_covered(clear, retained);
            for (start, end) in [(4097, (12 << 20) + 123), (16 << 20, (17 << 20) + 7)] {
                expected[start..end].fill(0);
            }
            let MappedOutput { map, .. } = bald_test_support_par::par(|par| {
                map_output(
                    par,
                    MapRequest {
                        compare_reused: false,
                        path: file.path(),
                        file: Some(file.as_file()),
                        prepared_map: None,
                        total_size: expected.len() as u64,
                        symtab_off: expected.len() as u64,
                        section_bytes: expected.len() as u64,
                        sparse_output: false,
                        reused: true,
                        streaming_write: false,
                        upfront: &ranges,
                        upfront_code: (&[], bald_elf_types::Arch::X86_64, false),
                        stored: &[],
                        tail: None,
                    },
                )
            })
            .unwrap();
            let map = map.finish().unwrap();
            assert_eq!(&*map, expected);
            drop(map);
            assert_eq!(std::fs::read(file.path()).unwrap(), expected);
        });
    }
}
