#[kani::proof]
#[kani::unwind(4)]
fn runs_agree_with_scalar_pages() {
    let start: u32 = kani::any();
    let count = 3;
    let (mut next, mut scalar) = (start, start);
    let mut expected = Vec::with_capacity(count as usize);
    let small = super::allocate_small(&mut scalar, count, &mut expected, |x| x & 511);
    let mut used = 0;
    let runs = super::for_runs(&mut next, count, super::NonZeroU32::new(512).unwrap(), |run| {
        assert!(!run.is_empty());
        for page in run {
            assert_eq!(page, expected[used]);
            assert!(!matches!(page % 512, 1 | 2));
            used += 1;
        }
    });
    assert_eq!(runs.is_some(), small.is_some());
    assert_eq!(next, scalar);
    if runs.is_some() {
        assert_eq!(used, count as usize);
    }
    kani::cover!(start % 512 == 511, "run straddles free maps");
    kani::cover!(small.is_none(), "cursor overflow");
}

#[kani::proof]
#[kani::unwind(5)]
fn format_is_first_with_enough_usable_pages() {
    let sizes: [u32; 4] = kani::any();
    let streams = sizes.map(|x| x as usize);
    let result = super::select_format(&streams).ok();
    let mut expected = None;
    // Count available slots from the file limit down, independently of
    // the writer's formula for the number of intervening map pairs.
    for (b, mult) in [(4096u64, 1u64), (8192, 2), (16384, 3), (32768, 4)] {
        let mut data = 0;
        for x in sizes {
            data += (u64::from(x) + b - 1) / b;
        }
        let dir = (20 + 4 * data + b - 1) / b;
        let pages = u64::from(u32::MAX) * mult / b;
        let pairs = (pages - 2) / b;
        let usable = pages - 4 - 2 * pairs;
        if !sizes.contains(&u32::MAX) && dir <= b / 4 && data + dir <= usable {
            expected = Some(b as usize);
            break;
        }
    }
    assert_eq!(result, expected);
    kani::cover!(result == Some(8192), "first format too small");
    kani::cover!(result.is_none() && !sizes.contains(&u32::MAX), "all formats too small");
}

// Four-byte blocks let two map intervals fit in a 28-byte fixture.
#[kani::proof]
#[kani::unwind(5)]
fn free_maps_clear_exactly_allocated_bits() {
    let mut bytes: [u8; 28] = kani::any();
    let count = kani::any_where(|&x: &usize| x <= 64);
    let probe = kani::any_where(|&x: &usize| x < 28);
    let before = bytes[probe];
    super::mark_pages_used(&mut bytes, count, 4);
    let slot = probe / 4;
    let first = (slot / 4) * 32 + (probe % 4) * 8;
    let used = if matches!(slot % 4, 1 | 2) { count.saturating_sub(first).min(8) } else { 0 };
    assert_eq!(bytes[probe], before & ((255u16 << used) as u8));
    kani::cover!(count == 33 && slot == 6, "second map interval partial byte");
}

// Project the emitted sequence onto one arbitrary ordinal. A whole
// consecutive run has a closed-form projection even when it spans 17 pages.
struct Probe {
    rank: u32,
    len: u32,
    value: Option<u32>,
}

impl super::BlockList for Probe {
    fn reserve(count: u32) -> Self {
        Self { rank: kani::any_where(|i: &u32| *i < count), len: 0, value: None }
    }
    fn page(&mut self, page: u32) {
        if self.len == self.rank {
            self.value = Some(page);
        }
        self.len += 1;
    }
    fn run(&mut self, pages: std::ops::Range<u32>) {
        assert!(pages.start < pages.end);
        let end = self.len + (pages.end - pages.start);
        if (self.len..end).contains(&self.rank) {
            self.value = Some(pages.start + (self.rank - self.len));
        }
        self.len = end;
    }
}

// At most one map pair can intersect these requests. Count the reserved
// pages at or after start that precede the requested usable ordinal.
fn dispatch(count: u32) {
    let start: u32 = kani::any();
    let size = super::BLOCK_SIZES[kani::any_where(|i: &usize| *i < 7)] as u32;
    let mask = size as u64 - 1;
    let base = u64::from(start);
    let pair = (base.saturating_sub(2) + mask) & !mask;
    let page = |i: u32| {
        let mut p = base + u64::from(i);
        for gap in [pair + 1, pair + 2] {
            if base <= gap && gap <= p {
                p += 1;
            }
        }
        p
    };
    let expected = page(count - 1) + 1;
    let mut next = start;
    let result = super::allocate_to::<Probe>(&mut next, count, super::NonZeroU32::new(size).unwrap());
    assert_eq!(result.is_ok(), expected <= u64::from(u32::MAX));
    assert_eq!(u64::from(next), expected.min(u64::from(u32::MAX)));
    kani::cover!(result.is_err(), "cursor overflow");
    kani::cover!(result.is_ok() && next == u32::MAX, "last usable cursor");
    if let Ok(pages) = &result {
        assert_eq!(pages.len, count);
        let i = pages.rank;
        let p = u64::from(pages.value.unwrap());
        assert_eq!(p, page(i));
        assert!(!matches!(p & mask, 1 | 2));
        kani::cover!(base < pair && p == pair + 3, "cross map pair");
        kani::cover!(base == pair + 2, "start on second map");
    }
    std::mem::forget(result);
}

#[kani::proof]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(18)]
fn sixteen_pages_follow_free_ordinals() {
    dispatch(16);
}

#[kani::proof]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(4)]
fn seventeen_pages_follow_free_ordinals() {
    dispatch(17);
}
