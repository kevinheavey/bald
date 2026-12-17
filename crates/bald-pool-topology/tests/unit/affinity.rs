fn mask(cpus: &[usize]) -> CpuMask {
    let mut mask = CpuMask::empty();
    for &cpu in cpus {
        mask.insert(cpu);
    }
    mask
}

#[test]
fn counts_bits_through_the_last_mask_word() {
    let capacity = CpuSet::count();
    let word = std::ffi::c_ulong::BITS as usize;
    assert_eq!(CpuMask::empty().count(), 0);
    assert_eq!(mask(&[0, word - 1, word, capacity - 1]).count(), 4);
    assert_eq!(parse_cpu_list(&format!("0-{}", capacity - 1)).unwrap().count(), capacity);
}

#[test]
fn crossing_sibling_pairs_in_full_affinity_mask() {
    let word = std::ffi::c_ulong::BITS as usize;
    let cpus = [word - 2, word - 1, word, word + 1];
    for high in [[word, word + 1], [word + 1, word]] {
        let pairs = [[word - 2, high[0]], [word - 1, high[1]]];
        for bits in 0u8..16 {
            let mut allowed = CpuMask::empty();
            for (i, cpu) in cpus.into_iter().enumerate() {
                if bits & (1 << i) != 0 {
                    allowed.insert(cpu);
                }
            }
            let mut heads: Vec<_> =
                pairs.iter().filter_map(|pair| pair.iter().copied().find(|&cpu| allowed.contains(cpu))).collect();
            heads.sort_unstable();
            for cap in [1, 2, usize::MAX] {
                let selected = distinct_core_mask(&allowed, cap, |cpu| {
                    pairs.iter().find(|pair| pair.contains(&cpu)).map(|pair| mask(pair))
                })
                .unwrap();
                let expected = &heads[..cap.min(heads.len())];
                for cpu in 0..nix::sched::CpuSet::count() {
                    assert_eq!(selected.contains(cpu), expected.contains(&cpu));
                }
            }
        }
    }
}

#[test]
fn affinity_shape_preserves_wide_and_partly_paired_masks() {
    let snapshot = TopologySnapshot::new(96, 2, None, PerformancePlacement::NotAttempted);
    assert_eq!(snapshot.capped(count(32)).logical_cpus(), 32);
    for (cpus, expected) in [("0-95", (96, 48)), ("0-31", (32, 16)), ("0-23,32,34,36,38,40,42,44,46", (32, 20))] {
        let current = parse_cpu_list(cpus).unwrap();
        let shape = mask_topology(&current, |cpu| parse_cpu_list(&format!("{}-{}", cpu & !1, (cpu & !1) + 1)));
        assert_eq!(shape, Some(expected));
    }
}
