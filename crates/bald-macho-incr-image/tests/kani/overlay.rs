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

type LinkeditOverlay<'f, 'i> = Overlay<'f, 'i, true>;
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

// Model a cached final page by its actual resident extent. This is
// defensive: into_linkedit now rejects an unaligned limit. Run the
// production chunk scheduler and partial-page copy with a widened bound.
#[kani::proof]
#[kani::unwind(3)]
fn cached_short_page_accepts_only_complete_chunks() {
    let old = kani::any_where(|n: &u64| (5..=7).contains(n));
    let limit = kani::any_where(|n: &u64| (old..=8).contains(n));
    let original: [u8; 8] = kani::any();
    let mut image = original;
    let at: u64 = kani::any();
    let bytes: [u8; 8] = kani::any();
    let len = kani::any_where(|n: &usize| *n <= bytes.len());
    let accepted = write_chunks::<4>(at, len, limit, |offset, index, within, done, count| {
        assert_eq!(offset, at + done as u64);
        assert!(count > 0);
        let page = match index {
            0 => &mut image[..4],
            1 => &mut image[4..old as usize],
            _ => unreachable!(),
        };
        copy_partial(page, within, &bytes[done..done + count])
    })
    .is_some();

    // Out-of-limit writes fail before touching any page. Within the new
    // limit, a short second page refuses its entire chunk but cannot undo
    // a complete first chunk. An empty write asks for no resident bytes.
    let end = u128::from(at) + len as u128;
    let admitted = end <= u128::from(limit);
    let fits = admitted && (len == 0 || end <= u128::from(old));
    assert_eq!(accepted, fits);
    let committed_end = if fits {
        end
    } else if admitted {
        4
    } else {
        0
    };
    let probe = kani::any_where(|n: &u64| *n < old);
    let changed = at <= probe && u128::from(probe) < committed_end;
    let expected = if changed { bytes[(probe - at) as usize] } else { original[probe as usize] };
    let actual = image[probe as usize];
    assert_eq!(actual, expected);
    kani::cover!(accepted && at < 4 && end == u128::from(old) && old < limit, "cross into the final cached byte");
    kani::cover!(admitted && !accepted && at == old, "zero remaining capacity");
    kani::cover!(admitted && !accepted && at < 4 && actual != original[probe as usize], "first page stays written");
    kani::cover!(
        admitted && !accepted && at < 4 && probe == 4 && bytes[(4 - at) as usize] != actual,
        "no partial copy"
    );
    kani::cover!(!admitted && at < 4 && len > 0, "limit rejection before the first chunk");
}

// Load the final body page, edit one byte and request the production
// transition. A promoted page must have the complete old extent and
// retain the edit as well as every other mapped byte.
#[kani::proof]
#[kani::unwind(3)]
fn widening_the_overlay_keeps_only_whole_resident_pages() {
    let old = kani::any_where(|n: &u64| (1..=8).contains(n));
    let index = usize::from(old > 4);
    let start = index * 4;
    let original: [u8; 8] = kani::any();
    let mut body = Overlay::<false> {
        file: &(),
        limit: old,
        file_len: 8,
        mapped: Some(&original),
        compare_unmapped: false,
        pages: Pages([None, None]),
    };
    let page = body.page_mut(index as u64).unwrap();
    assert!(page.len() == old as usize - start);
    let edit = kani::any_where(|n: &usize| *n < page.len());
    page[edit] = !original[start + edit];
    let promoted = body.into_linkedit();
    assert!(promoted.is_some() == (old == 4 || old == 8));
    let Some(image) = promoted else {
        kani::cover!(old == 1, "single resident byte");
        kani::cover!(old == 7 && edit == 2, "one byte short on second page");
        return;
    };
    assert!(image.limit == u64::MAX && image.file_len == 8);
    assert!(image.pages.0[1 - index].is_none());
    let current = image.pages.0[index].as_ref().unwrap().1.as_ref();
    let probe = kani::any_where(|n: &usize| *n < 4);
    let byte = original[start + probe];
    assert!(current.len() == 4 && current[probe] == if probe == edit { !byte } else { byte });
    kani::cover!(old == 4 && probe == edit, "first page edit");
    kani::cover!(old == 4 && probe != edit, "first page neighbor");
    kani::cover!(old == 8 && probe == edit, "last page edit");
    kani::cover!(old == 8 && probe != edit, "last page neighbor");
    std::mem::forget(image);
}
