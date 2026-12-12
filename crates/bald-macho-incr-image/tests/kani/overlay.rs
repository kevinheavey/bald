use super::Page;
use std::borrow::Cow;

// Two mapped four-byte pages. A dense two-slot map implements the entry
// API: the production code decides which pages to load, skip or modify.
const PAGE: u64 = 4;
struct Pages<'i>([Option<Page<'i>>; 2]);
enum Entry<'a, 'i> {
    Occupied(Occupied<'a, 'i>),
    Vacant(Vacant<'a, 'i>),
}
struct Occupied<'a, 'i>(&'a mut Page<'i>);
struct Vacant<'a, 'i>(&'a mut Option<Page<'i>>);
impl<'a, 'i> Occupied<'a, 'i> {
    fn into_mut(self) -> &'a mut Page<'i> {
        self.0
    }
}
impl<'a, 'i> Vacant<'a, 'i> {
    fn insert(self, page: Page<'i>) -> &'a mut Page<'i> {
        self.0.insert(page)
    }
}
impl<'i> Pages<'i> {
    fn contains_key(&self, &index: &u64) -> bool {
        self.0[index as usize].is_some()
    }
    fn insert(&mut self, index: u64, page: Page<'i>) {
        self.0[index as usize] = Some(page);
    }
    fn entry(&mut self, index: u64) -> Entry<'_, 'i> {
        match &mut self.0[index as usize] {
            Some(page) => Entry::Occupied(Occupied(page)),
            slot => Entry::Vacant(Vacant(slot)),
        }
    }
}

struct Overlay<'f, 'i, const LINKEDIT: bool> {
    file: &'f (),
    limit: u64,
    file_len: u64,
    mapped: Option<&'f [u8]>,
    compare_unmapped: bool,
    pages: Pages<'i>,
}

fn read_exact_at(_: &(), _: &mut [u8], _: u64) -> Result<(), ()> {
    panic!("mapped image must not read a file")
}

// The read buffer receives two pages at most. Record the production
// extensions in a checked array instead of modeling Vec reallocation.
// Pages still store actual Cow slices and the page loader uses std vec!.
struct Vec<T> {
    data: [T; 8],
    len: usize,
}
impl Vec<u8> {
    fn with_capacity(capacity: usize) -> Self {
        assert!(capacity == 8);
        Self { data: [0; 8], len: 0 }
    }
    fn extend_from_slice(&mut self, input: &[u8]) {
        let end = self.len + input.len();
        self.data[self.len..end].copy_from_slice(input);
        self.len = end;
    }
}
impl std::ops::Deref for Vec<u8> {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        &self.data[..self.len]
    }
}

include!("../../src/access.rs");

#[kani::proof]
#[kani::unwind(3)]
fn dirty_pages_observe_overlapping_writes_and_reject_overruns() {
    let original: [u8; 8] = kani::any();
    let mut image = Overlay::<false> {
        file: &(),
        limit: 8,
        file_len: 8,
        mapped: Some(&original),
        compare_unmapped: false,
        pages: Pages([None, None]),
    };
    let first = [!original[2], !original[3], !original[4]];
    let restore: bool = kani::any();
    let second: [u8; 3] = if restore { [original[3], original[4], original[5]] } else { kani::any() };
    let mut expected = original;
    let probe = kani::any_where(|i: &usize| *i < 8);
    image.write_inner(2, &first, None).unwrap();
    expected[2..5].copy_from_slice(&first);
    // Observe the entire image after any prefix of the same writes.
    let stage = kani::any_where(|s: &u8| (1..=3).contains(s));
    if stage >= 2 {
        image.write_inner(3, &second, None).unwrap();
        expected[3..6].copy_from_slice(&second);
    }
    let overrun: [u8; 3] = kani::any();
    if stage == 3 {
        assert!(image.write_inner(6, &overrun, None).is_none());
    }
    let visible = image.read(0, 8).unwrap();
    assert!(visible.len() == 8 && visible[probe] == expected[probe]);
    kani::cover!(stage == 1 && probe == 4, "first write reaches the second page");
    kani::cover!(stage == 2 && restore && probe == 3, "restore the last byte of a dirty page");
    kani::cover!(stage == 2 && restore && probe == 4, "restore the first byte of another dirty page");
    kani::cover!(stage == 2 && !restore && second[0] != first[1] && second[1] != first[2], "replace overlapping bytes");
    kani::cover!(stage == 3 && probe == 7 && overrun[1] != expected[probe], "overrun could leave a partial write");
    std::mem::forget(image);
}
