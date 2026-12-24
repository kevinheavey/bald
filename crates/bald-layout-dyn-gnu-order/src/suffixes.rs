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
    let name = |id: u8| {
        let i = id as usize;
        let end = offsets.get(i + 1).map_or(bytes.len(), |o| o.index());
        &bytes[offsets[i].index()..end]
    };
    // Each run starts with a longest name. Comparing from the end places
    // a suffix beside a name containing it. The first occurrence wins ties.
    order.sort_unstable_by(|&a, &b| name(b).iter().rev().cmp(name(a).iter().rev()).then(a.cmp(&b)));
    let mut owner = [0_u8; LIMIT];
    let mut skip = [0_u32; LIMIT];
    let mut shared = 0_u64;
    let mut last = order[0];
    for &i in &order[1..] {
        let text = name(i);
        let full = name(last);
        if full.ends_with(text) {
            owner[i as usize] = last;
            skip[i as usize] = (full.len() - text.len()) as u32;
            shared |= 1 << i;
        } else {
            last = i;
        }
    }
    if shared == 0 {
        return;
    }
    // Move the surviving names towards the front in their original order.
    let mut write = offsets[0].index();
    for i in 0..n {
        if shared & (1 << i) == 0 {
            let start = offsets[i].index();
            let end = offsets.get(i + 1).map_or(bytes.len(), |o| o.index());
            if start != write {
                bytes.copy_within(start..end, write);
            }
            offsets[i] = DynStringOffset::from_usize_unchecked(write);
            write += end - start;
        }
    }
    bytes.truncate(write);
    while shared != 0 {
        let i = shared.trailing_zeros() as usize;
        let start = offsets[owner[i] as usize].index();
        offsets[i] = DynStringOffset::from_usize_unchecked(start + skip[i] as usize);
        shared &= shared - 1;
    }
}
