// At the original handoff a partial body page could already be resident.
// Supply that page directly. A write confined to one physical page must
// finish or refuse on its first attempt. Re-entering page_mut would hide
// the historical zero-progress failure behind an unwinding violation.
use std::borrow::Cow;
const PAGE: u64 = 4;
struct Resident;
impl Resident {
    fn contains_key(&self, &index: &u64) -> bool {
        assert!(index == 0);
        true
    }
    fn insert(&mut self, _: u64, _: (Option<Vec<u8>>, Cow<'_, [u8]>)) {
        unreachable!()
    }
}
fn read_exact_at(_: (), _: &mut [u8], _: u64) -> Result<(), ()> {
    unreachable!()
}

struct Overlay<'i> {
    limit: u64,
    file_len: u64,
    file: (),
    compare_unmapped: bool,
    mapped: Option<&'i [u8]>,
    pages: Resident,
    cached: &'i mut [u8],
    visited: bool,
}
impl Overlay<'_> {
    fn page_mut(&mut self, index: u64) -> Option<&mut [u8]> {
        assert!(index == 0);
        assert!(!self.visited);
        self.visited = true;
        Some(self.cached)
    }
}

include!("archive.rs");

#[kani::proof]
#[kani::unwind(3)]
fn one_page_write_must_finish_or_refuse() {
    let old = kani::any_where(|x: &usize| (1..=4).contains(x));
    let at = kani::any_where(|x: &usize| *x <= old);
    let len = kani::any_where(|x: &usize| *x <= 4 - at);
    let before: [u8; 4] = kani::any();
    let bytes: [u8; 4] = kani::any();
    let mut page = before;
    let mut image = Overlay {
        limit: old as u64,
        file_len: 4,
        file: (),
        compare_unmapped: false,
        mapped: Some(&before),
        pages: Resident,
        cached: &mut page[..old],
        visited: false,
    };
    image.allow_linkedit_writes();
    assert!(image.limit == u64::MAX);
    let accepted = image.write(at as u64, &bytes[..len]).is_some();
    assert!(accepted == (at + len <= old));
    assert!(image.visited == (len != 0));
    let i = kani::any_where(|x: &usize| *x < 4);
    let written = accepted && at <= i && i < at + len;
    assert!(page[i] == if written { bytes[i - at] } else { before[i] });
    kani::cover!(at == old && !accepted, "no space left");
    kani::cover!(at < old && !accepted && i == at && bytes[0] != before[i], "no prefix committed");
    kani::cover!(old < 4 && len > 0 && at + len == old, "exact fit");
    kani::cover!(len == 0 && accepted, "empty");
    kani::cover!(len == 4 && accepted, "whole resident page");
}
