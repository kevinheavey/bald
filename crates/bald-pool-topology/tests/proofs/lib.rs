#[cfg(target_os = "linux")]
#[kani::proof]
#[kani::unwind(7)]
fn allowed_representatives() {
    use super::CpuMask;
    let mask: u8 = kani::any();
    let classes: [u8; 6] = kani::any();
    let mut allowed = CpuMask::empty();
    for i in 0..6 {
        if mask & (1 << i) != 0 {
            allowed.insert(i);
        }
    }
    let limit = usize::from(kani::any::<u8>());
    kani::assume(limit >= 1 && limit <= 6);
    let selected = super::distinct_core_mask(&allowed, limit, |cpu| {
        let mut set = CpuMask::empty();
        for j in 0..6 {
            if classes[j] == classes[cpu] {
                set.insert(j);
            }
        }
        Some(set)
    })
    .unwrap();
    let mut n = 0;
    for i in 0..6 {
        let earlier = (0..i).any(|j| mask & (1 << j) != 0 && classes[i] == classes[j]);
        let include = mask & (1 << i) != 0 && !earlier && n < limit;
        assert_eq!(selected.contains(i), include);
        n += usize::from(include);
    }
    kani::cover!(n == 2 && classes[0] == classes[1] && mask & 3 == 2, "sibling outside affinity");
}
#[cfg(target_os = "linux")]
#[kani::proof]
#[kani::unwind(7)]
fn invalid_sibling_groups() {
    let mut allowed = super::CpuMask::empty();
    allowed.insert(0);
    allowed.insert(1);
    let overlaps: bool = kani::any();
    let selected = super::distinct_core_mask(&allowed, 2, |cpu| {
        let mut set = super::CpuMask::empty();
        if cpu == 0 || overlaps {
            set.insert(0);
        }
        if cpu == 1 && overlaps {
            set.insert(1);
        }
        Some(set)
    });
    assert!(selected.is_none());
    kani::cover!(overlaps, "inconsistent second group");
}
