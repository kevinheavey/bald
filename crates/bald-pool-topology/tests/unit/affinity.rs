fn mask(cpus: &[usize]) -> CpuMask {
    let mut mask = CpuMask::empty();
    for &cpu in cpus {
        mask.insert(cpu);
    }
    mask
}

#[test]
fn crossing_sibling_pairs_in_full_affinity_mask() {
    let word = libc::c_ulong::BITS as usize;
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
                for cpu in 0..libc::CPU_SETSIZE as usize {
                    assert_eq!(selected.contains(cpu), expected.contains(&cpu));
                }
            }
        }
    }
}
