use super::{Binned, BranchReach, Call, FileWalk, Origin, OutputSection, OutputSectionId, SHIFT, section};
use std::ops::{Deref, DerefMut};

// Exercise the production constructor with bounded backing arrays. A
// vector exposes only its logical prefix. The output initially holds an
// impossible branch index, checked both on write and after publication.
#[derive(Clone, Copy)]
pub(super) struct Vec<T> {
    rows: [T; 4],
    len: usize,
    capacity: usize,
}
impl<T: Copy> Vec<T> {
    fn filled(value: T, len: usize) -> Self {
        assert!(len <= 4);
        Self { rows: [value; 4], len, capacity: len }
    }
    fn push(&mut self, value: T) {
        assert!(self.len < self.capacity);
        self.rows[self.len] = value;
        self.len += 1;
    }
}
impl<T: Copy + Default> Vec<T> {
    fn with_capacity(capacity: usize) -> Self {
        let mut result = Self::filled(T::default(), capacity);
        result.len = 0;
        result
    }
}
impl Default for Binned {
    fn default() -> Self {
        Self { index: u32::MAX, target: 0, site: 0 }
    }
}
impl Vec<Binned> {
    fn spare_capacity_mut(&mut self) -> &mut [Binned] {
        &mut self.rows[self.len..self.capacity]
    }
    unsafe fn set_len(&mut self, len: usize) {
        assert!(len <= self.capacity);
        self.len = len;
    }
}
impl<T> Deref for Vec<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.rows[..self.len]
    }
}
impl<T> DerefMut for Vec<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        &mut self.rows[..self.len]
    }
}
impl<'a, T> IntoIterator for &'a Vec<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
impl<T> IntoIterator for Vec<T> {
    type Item = T;
    type IntoIter = std::iter::Take<std::array::IntoIter<T, 4>>;
    fn into_iter(self) -> Self::IntoIter {
        self.rows.into_iter().take(self.len)
    }
}
impl FromIterator<Vec<usize>> for Vec<Vec<usize>> {
    fn from_iter<I: IntoIterator<Item = Vec<usize>>>(values: I) -> Self {
        let mut result = Self::filled(Vec::filled(0, 0), 4);
        result.len = 0;
        for value in values {
            result.push(value);
        }
        result
    }
}
macro_rules! vec {
    ($value:expr; $size:expr) => {
        Vec::filled($value, $size)
    };
}

mod bald_par {
    pub struct Par;
    impl Par {
        pub fn iter<'a, T>(&self, values: &'a [T]) -> std::slice::Iter<'a, T> {
            values.iter()
        }
    }
}
mod rayon {
    pub fn current_num_threads() -> usize {
        2
    }
}
fn call_chunks(bases: &[usize], size: usize) -> [std::ops::Range<usize>; 2] {
    assert!(size == 1 << 16 && bases.len() == 3);
    // Force two independent worker ranges even at this scale.
    [0..1, 1..2]
}
mod bald_parallel_write {
    use super::Binned;
    use std::cell::RefCell;

    pub struct SharedInit<'a>(RefCell<&'a mut [Binned]>);
    impl<'a> SharedInit<'a> {
        pub fn new(slots: &'a mut [Binned]) -> Self {
            Self(RefCell::new(slots))
        }
        pub unsafe fn write(&self, at: usize, value: Binned) {
            let mut slots = self.0.borrow_mut();
            // Disjointness makes each worker's order irrelevant to others.
            assert!(slots[at].index == u32::MAX && value.index != u32::MAX);
            slots[at] = value;
        }
    }
}

include!("build.rs");

// All production pushes in this fixture have reserved space. Prove
// this at the store instead of exploring allocator growth paths.
#[allow(dead_code, reason = "called through kani::stub")]
fn reserved_push<T, A: std::alloc::Allocator>(rows: &mut std::vec::Vec<T, A>, row: T) {
    assert!(rows.push_within_capacity(row).is_ok());
}

#[kani::proof]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::unwind(3)]
fn filtered_sites_fill_exact_bin_ranges() {
    let kept: [bool; 4] = [kani::any(), kani::any(), kani::any(), kani::any()];
    let output: [bool; 4] = [kani::any(), kani::any(), kani::any(), kani::any()];
    let sections = [section(0x40_0000, 4096), section(0x80_0000, 4096)];
    let id = |second| OutputSectionId::from_u32(u32::from(second));
    let site = |i: usize| sections[usize::from(output[i])].addr + (i as u64 * 4);
    let file = |start: usize| {
        let mut walk = FileWalk {
            count: 0,
            far: std::vec::Vec::with_capacity(2),
            out_of_range: false,
            short: false,
            exact: true,
            outputs: std::vec::Vec::with_capacity(2),
        };
        let mut calls =
            Vec::filled(Call { out_sec: id(false), site: 0, target: 0, index: u32::MAX, origin: Origin::UNKNOWN }, 2);
        for i in start..start + 2 {
            let call = Call {
                out_sec: id(output[i]),
                site: site(i),
                target: site(i) + 1024 * u64::from(kept[i]),
                index: u32::MAX,
                origin: Origin::UNKNOWN,
            };
            walk.observe(call, BranchReach::for_target(1 << 26, false), 1024, true);
        }
        assert!(walk.count == 2);
        calls.len = walk.far.len();
        calls.copy_from_slice(&walk.far);
        calls
    };
    let files = [file(0), file(2)];
    // Reverse the sections. A section index and its rank cannot agree.
    let plan = Bins::new(&bald_par::Par, &files, &[0, 2], &[id(true), id(false)], &sections);
    assert!(plan.ranks[0] == 1 && plan.ranks[1] == 0);
    assert!(plan.runs[0] == (0, 1) && plan.runs[1] == (1, 1));
    assert!(plan.bounds.len() == 3);
    let mut cursor = 0;
    for bin in 0..2 {
        assert!(plan.bounds[bin] == cursor);
        // Keep the loop bound at two for all nested production iterators.
        let mut check = |i: usize| {
            if kept[i] && output[i] == (bin == 0) {
                let row = plan.order[cursor];
                assert!(row.index as usize == i && row.site == site(i) && row.target == site(i) + 1024);
                cursor += 1;
            }
        };
        check(0);
        check(1);
        check(2);
        check(3);
    }
    assert!(plan.bounds[2] == cursor && plan.order.len() == cursor);
    kani::cover!(cursor == 0, "nothing retained");
    kani::cover!(cursor == 4 && plan.bounds[1] == 4, "two chunks share one bin");
    kani::cover!(cursor == 3 && !kept[0] && plan.bounds[1] == 1, "filtered first call and both outputs");
}

#[kani::proof]
#[kani::unwind(4)]
fn between_returns_every_overlapping_bin() {
    // An already binned output with boundaries at 1 MiB and 2 MiB.
    let sites: [u64; 3] = kani::any();
    kani::assume(sites[0] <= sites[1] && sites[1] <= sites[2] && sites[2] < 3 << 20);
    let (lower, upper): (u64, u64) = kani::any();
    kani::assume(lower < upper && upper <= 3 << 20);
    let before = |limit| usize::from(sites[0] < limit) + usize::from(sites[1] < limit) + usize::from(sites[2] < limit);
    let row = |i: usize| Binned { site: sites[i], target: 0, index: i as u32 };
    let bins = super::Bins {
        runs: std::vec![(0, 3)],
        ranks: std::vec![0],
        bounds: std::vec![0, before(1 << 20), before(2 << 20), 3],
        order: std::vec![row(0), row(1), row(2)],
    };
    let actual = bins.between(OutputSectionId::from_u32(0), lower, upper);
    let mut count = 0;
    for (i, &site) in sites.iter().enumerate() {
        let start = site / (1 << 20) * (1 << 20);
        if start < upper && lower < start + (1 << 20) {
            assert!(count < actual.len() && actual[count].index as usize == i);
            count += 1;
        }
    }
    assert!(count == actual.len());
    kani::cover!(
        count == 2 && sites[0] == sites[1] && sites[2] == upper && upper == (1 << 20),
        "duplicates before excluded boundary"
    );
    kani::cover!(count == 0 && lower == (1 << 20) && upper == (2 << 20), "empty middle bin");
    kani::cover!(count == 3 && sites[0] < lower && upper <= sites[2], "extra calls at both edges");
}
