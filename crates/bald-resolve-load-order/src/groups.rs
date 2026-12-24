//! The order in which files offer their section groups.

/// The files of a link.
pub trait Ranks {
    /// When a file with groups was loaded, or `None` if it keeps its place.
    fn rank(&self, file: usize) -> Option<u32>;
}

/// The files in the order in which the first copy of a group wins, or `None`
/// for the order of the command. Files with a rank share their places, the
/// first of these going to the lowest rank.
pub fn read_order<R: Ranks>(files: &R, count: usize) -> Option<Vec<usize>> {
    if forward(files, count) {
        return None;
    }
    let slots = ranked(files, count);
    let members = by_rank(files, &slots);
    let mut order = Vec::with_capacity(count);
    let mut next = 0;
    for file in 0..count {
        if next < slots.len() && slots[next] == file {
            order.push(members[next]);
            next += 1;
        } else {
            order.push(file);
        }
    }
    Some(order)
}

/// Whether the ranks already rise.
fn forward<R: Ranks>(files: &R, count: usize) -> bool {
    let mut previous = 0;
    for file in 0..count {
        if let Some(rank) = files.rank(file) {
            if rank <= previous {
                return false;
            }
            previous = rank;
        }
    }
    true
}

fn ranked<R: Ranks>(files: &R, count: usize) -> Vec<usize> {
    let mut slots = Vec::new();
    for file in 0..count {
        if files.rank(file).is_some() {
            slots.push(file);
        }
    }
    slots
}

fn by_rank<R: Ranks>(files: &R, slots: &[usize]) -> Vec<usize> {
    let mut members = slots.to_vec();
    members.sort_by_key(|&file| files.rank(file).unwrap_or(0));
    members
}

#[cfg(test)]
mod tests {
    use super::{Ranks, read_order};

    struct Files(Vec<Option<u32>>);
    impl Ranks for Files {
        fn rank(&self, file: usize) -> Option<u32> {
            self.0[file]
        }
    }

    /// The order before it was split into these functions.
    fn before(ranks: &[Option<u32>]) -> Option<Vec<usize>> {
        let mut previous = 0;
        if ranks.iter().flatten().all(|&rank| {
            let forward = rank > previous;
            previous = rank;
            forward
        }) {
            return None;
        }
        let slots: Vec<usize> = (0..ranks.len()).filter(|&file| ranks[file].is_some()).collect();
        let mut members = slots.clone();
        members.sort_by_key(|&file| ranks[file]);
        let mut order: Vec<usize> = (0..ranks.len()).collect();
        for (slot, member) in slots.into_iter().zip(members) {
            order[slot] = member;
        }
        Some(order)
    }

    #[test]
    fn files_with_a_rank_share_their_places() {
        assert_eq!(read_order(&Files(vec![None, Some(3), None, Some(5)]), 4), None);
        assert_eq!(read_order(&Files(vec![Some(5), None, Some(3), Some(4)]), 4), Some(vec![2, 1, 3, 0]));
        // All links of five files, each without a rank or with one of 0 to 4.
        for link in 0..6usize.pow(5) {
            let ranks: Vec<_> = (0..5).map(|file| (link / 6usize.pow(file) % 6).checked_sub(1)).collect();
            let ranks: Vec<_> = ranks.into_iter().map(|rank| rank.map(|rank| rank as u32)).collect();
            let mut given: Vec<_> = ranks.iter().flatten().collect();
            given.sort_unstable();
            given.dedup();
            // The sort is unstable, so files with one rank can come in any order. Two files never share one.
            if given.len() == ranks.iter().flatten().count() {
                assert_eq!(read_order(&Files(ranks.clone()), 5), before(&ranks), "{ranks:?}");
            }
        }
    }
}
