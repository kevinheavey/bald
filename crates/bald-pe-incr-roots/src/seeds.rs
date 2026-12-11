use crate::{Bytes, Roots, key};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_cache_codec::Cursor;

pub(super) const BOUNDARY_WIDTH: usize = 24;
pub(super) const SIZE_WIDTH: usize = 20;

pub(super) fn zeros<const WIDTH: usize>(rows: &[[u8; 40]], accept: impl Fn(u8) -> bool) -> Box<[u8]> {
    let mut out = Vec::new();
    for row in rows.iter().filter(|r| accept(r[16])) {
        out.extend_from_slice(&row[..16]);
        out.resize(out.len() + WIDTH - 16, 0);
    }
    out.into_boxed_slice()
}
pub(super) fn find<const WIDTH: usize>(bytes: &[u8], wanted: u128) -> Option<&[u8]> {
    let (rows, _) = bytes.as_chunks::<WIDTH>();
    let mut left = 0;
    let mut right = rows.len();
    while left < right {
        let mid = left + (right - left) / 2;
        let row = &rows[mid];
        match key(row).cmp(&wanted) {
            std::cmp::Ordering::Equal => return Some(row),
            std::cmp::Ordering::Less => left = mid + 1,
            std::cmp::Ordering::Greater => right = mid,
        }
    }
    None
}
#[inline(always)]
pub(super) fn parse<'a, const WIDTH: usize>(
    c: &mut Cursor<'a>,
    roots: &[u8],
    expected: usize,
    accept: impl Fn(u8) -> bool,
) -> Option<&'a [u8]> {
    if expected == 0 {
        return Some(&[]);
    }
    let count = c.count(WIDTH)?;
    if count != expected {
        return None;
    }
    let bytes = c.take(count.checked_mul(WIDTH)?)?;
    parse_present::<WIDTH>(roots, bytes, accept)
}
#[inline(never)]
fn parse_present<'a, const WIDTH: usize>(
    roots: &[u8],
    bytes: &'a [u8],
    accept: impl Fn(u8) -> bool,
) -> Option<&'a [u8]> {
    let rows = roots.as_chunks::<40>().0;
    let mut previous = None;
    for row in bytes.as_chunks::<WIDTH>().0 {
        let wanted = key(row);
        if previous.is_some_and(|old| old >= wanted) {
            return None;
        }
        let start = rows.partition_point(|r| key(r) < wanted);
        if !rows[start..].iter().take_while(|r| key(*r) == wanted).any(|r| accept(r[16])) {
            return None;
        }
        previous = Some(wanted);
    }
    Some(bytes)
}
impl Roots<'_> {
    /// Move cold-record defaults into the immutable prefix before publication.
    pub fn seal(&mut self) {
        let mut boundaries = self.initial_boundaries.slice().to_vec();
        for row in boundaries.as_chunks_mut::<BOUNDARY_WIDTH>().0 {
            if let Some((symbol, offset)) = self.boundaries.get(&key(row)) {
                Le::put_at::<u32>(row, 16, *symbol);
                Le::put_at::<u32>(row, 20, *offset);
            }
        }
        self.initial_boundaries = Bytes::Owned(boundaries.into_boxed_slice());
        self.boundaries.clear();
        let mut sizes = self.initial_sizes.slice().to_vec();
        for row in sizes.as_chunks_mut::<SIZE_WIDTH>().0 {
            if let Some(size) = self.private_sizes.get(&key(row)) {
                Le::put_at::<u32>(row, 16, *size);
            }
        }
        self.initial_sizes = Bytes::Owned(sizes.into_boxed_slice());
        self.private_sizes.clear();
    }
}
