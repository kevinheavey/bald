//! Share suffixes of dynamic symbol names in small linker-script DSOs.
//! Linux maps the stripped vDSO rounded up to a page. Keeping a second
//! copy of the short names can cost an entire page.

use bald_layout_types::DynStringOffset;

// Bound the scratch space and mark shared strings with a single word.
// Large tables keep the linear builder.
const LIMIT: usize = u64::BITS as usize;

/// Symbol names occupy the tail of the table, in offset order. Compact
/// them before inserting other symbols and appending loader strings.
/// Names in the version records and loader paths stay independent.
pub fn compact_symbol_names(bytes: &mut Vec<u8>, offsets: &mut [DynStringOffset]) {
    let n = offsets.len();
    if !(2..=LIMIT).contains(&n) {
        return;
    }
    let mut ids = std::array::from_fn::<_, LIMIT, _>(|i| i as u8);
    let order = &mut ids[..n];
    let table = (&bytes[..], &offsets[..]);
    // Each run starts with a longest name. Comparing from the end places
    // a suffix beside a name containing it. The first occurrence wins ties.
    order.sort_unstable_by(|&a, &b| name(table, b).iter().rev().cmp(name(table, a).iter().rev()).then(a.cmp(&b)));
    compact_ordered(bytes, offsets, order);
}

/// The bytes from this name up to the next, with the NUL.
#[inline(always)]
fn name<'a>((bytes, offsets): (&'a [u8], &[DynStringOffset]), id: u8) -> &'a [u8] {
    let i = id as usize;
    &bytes[offsets[i].index()..end(offsets, i, bytes.len())]
}

#[inline(always)]
fn end(offsets: &[DynStringOffset], i: usize, len: usize) -> usize {
    match offsets.get(i + 1) {
        Some(next) => next.index(),
        None => len,
    }
}

/// `order` has every name once. A name may share the end of the last one before it that shares none.
#[inline(always)]
fn compact_ordered(bytes: &mut Vec<u8>, offsets: &mut [DynStringOffset], order: &[u8]) {
    let mut owner = [0_u8; LIMIT];
    let mut skip = [0_u32; LIMIT];
    let shared = share((bytes, offsets), order, &mut owner, &mut skip);
    if shared == 0 {
        return;
    }
    let write = move_survivors(bytes, offsets, shared);
    bytes.truncate(write);
    point(offsets, shared, &owner, &skip);
}

/// The names that are ends of others, and for each of them which and where.
#[inline(always)]
fn share(table: (&[u8], &[DynStringOffset]), order: &[u8], owner: &mut [u8; LIMIT], skip: &mut [u32; LIMIT]) -> u64 {
    let mut shared = 0_u64;
    let mut last = order[0];
    for &i in &order[1..] {
        let text = name(table, i);
        let full = name(table, last);
        if full.ends_with(text) {
            owner[i as usize] = last;
            skip[i as usize] = (full.len() - text.len()) as u32;
            shared |= 1 << i;
        } else {
            last = i;
        }
    }
    shared
}

/// Moves the surviving names towards the front in their original order. The result is the end of the last one.
#[inline(always)]
fn move_survivors(bytes: &mut [u8], offsets: &mut [DynStringOffset], shared: u64) -> usize {
    let mut write = offsets[0].index();
    for i in 0..offsets.len() {
        if shared & (1 << i) == 0 {
            let start = offsets[i].index();
            let end = end(offsets, i, bytes.len());
            if start != write {
                bytes.copy_within(start..end, write);
            }
            offsets[i] = DynStringOffset::from_usize_unchecked(write);
            write += end - start;
        }
    }
    write
}

/// Points each shared name into the one that it is the end of.
#[inline(always)]
fn point(offsets: &mut [DynStringOffset], mut shared: u64, owner: &[u8; LIMIT], skip: &[u32; LIMIT]) {
    while shared != 0 {
        let i = shared.trailing_zeros() as usize;
        let start = offsets[owner[i] as usize].index();
        offsets[i] = DynStringOffset::from_usize_unchecked(start + skip[i] as usize);
        shared &= shared - 1;
    }
}
