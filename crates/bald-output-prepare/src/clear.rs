/// Both inputs are ordered by start. Clear ranges are also disjoint.
pub(super) fn subtract_sorted(
    clear: impl IntoIterator<Item = (u64, u64)>,
    covered: &[(u64, u64)],
    mut emit: impl FnMut((u64, u64)),
) {
    let mut index = 0;
    for (mut start, end) in clear {
        while index < covered.len() && covered[index].1 <= start {
            index += 1;
        }
        let mut next = index;
        while next < covered.len() && covered[next].0 < end {
            let (from, to) = covered[next];
            if from > start {
                emit((start, from.min(end)));
            }
            start = start.max(to);
            if start >= end {
                break;
            }
            next += 1;
        }
        if start < end {
            emit((start, end));
        }
    }
}

#[cfg(kani)]
mod proofs;
