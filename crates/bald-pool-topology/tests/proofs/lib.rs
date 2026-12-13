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

#[cfg(target_os = "linux")]
#[allow(dead_code, reason = "named by kani::stub")]
fn across_word() -> std::ops::Range<usize> {
    let word = libc::c_ulong::BITS as usize;
    word - 2..word + 2
}

// Both sibling pairs straddle a real libc word. All bits outside the
// four-CPU window start clear. Check every possible output bit, even there.
#[cfg(target_os = "linux")]
#[kani::proof]
#[kani::stub(super::mask_cpus, across_word)]
#[kani::unwind(5)]
fn capped_representatives_across_words() {
    let word = libc::c_ulong::BITS as usize;
    let swap: bool = kani::any();
    let bits = kani::any::<u8>() & 15;
    let cap = kani::any::<usize>();
    kani::assume(cap > 0);
    let mut allowed = super::CpuMask::empty();
    for i in 0..4 {
        if bits & (1 << i) != 0 {
            allowed.insert(word - 2 + i);
        }
    }
    let selected = super::distinct_core_mask(&allowed, cap, |cpu| {
        let mut set = super::CpuMask::empty();
        let offset = cpu - (word - 2);
        set.insert(cpu);
        set.insert(word - 2 + (offset ^ if swap { 3 } else { 2 }));
        Some(set)
    });
    assert!(selected.is_some());
    let selected = selected.unwrap();

    // In a flat list, each high CPU is eligible exactly when its low
    // sibling is absent. A cap of one keeps the first eligible CPU.
    let a = if swap { 8 } else { 4 };
    let b = if swap { 4 } else { 8 };
    let mut eligible = bits;
    if bits & 1 != 0 {
        eligible &= !a;
    }
    if bits & 2 != 0 {
        eligible &= !b;
    }
    let expected = if cap == 1 { eligible & eligible.wrapping_neg() } else { eligible };
    let probe = kani::any::<usize>();
    kani::assume(probe < libc::CPU_SETSIZE as usize);
    let want = match probe.checked_sub(word - 2) {
        Some(i) if i < 4 => expected & (1 << i) != 0,
        _ => false,
    };
    // SAFETY: The query is bounded by the size of the kernel CPU mask.
    let got = unsafe { libc::CPU_ISSET(probe, &selected.0) };
    assert!(got == want);
    kani::cover!(bits == 15 && cap == 2 && probe == word && !got, "seen sibling across words");
    kani::cover!(bits == 12 && cap == 1 && probe == word && got, "first representative above boundary");
    kani::cover!(bits == 12 && cap == 1 && probe == word + 1 && !got, "second representative capped");
    kani::cover!(swap && bits == 10 && cap > 2 && probe == word + 1 && got, "one representative in each word");
    kani::cover!(bits == 0 && !got, "empty affinity stays empty");
}
