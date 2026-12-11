//! Extraction from indexed archives with a unique provider per strong name.
pub mod ordered;
use bald_gc_edges::walk::{Stack, walk};

/// Direct owners are loaded eagerly. In positional mode a demand can select
/// a member in the same archive or a later one. A backward reference still
/// resolves when an independent demand selected the earlier member in time.
/// None indicates an unreadable edge; false indicates a missed provider.
pub fn select<S: Stack<usize>>(
    direct: usize,
    selected: &mut [bool],
    positions: Option<&[usize]>,
    providers: impl Fn(usize, &mut dyn FnMut(usize)) -> Option<()>,
) -> Option<bool> {
    let mark = |i: usize| !std::mem::replace(&mut selected[i], true);
    let Some(pos) = positions else {
        walk::<_, S>(0..direct, mark, providers)?;
        return Some(true);
    };
    walk::<_, S>(0..direct, mark, |i, visit| {
        providers(i, &mut |j| {
            if pos[i] <= pos[j] {
                visit(j);
            }
        })
    })?;
    for (i, &live) in selected.iter().enumerate() {
        if live {
            let mut resolved = true;
            providers(i, &mut |j| resolved &= selected[j])?;
            if !resolved {
                return Some(false);
            }
        }
    }
    Some(true)
}

#[cfg(kani)]
mod proofs {
    use super::select;
    use bald_gc_edges::walk::bounded::Three;

    #[kani::proof]
    #[kani::unwind(5)]
    fn positional_members_match_fresh_command_line_scan() {
        let edges: [u8; 3] = kani::any();
        // A direct object and up to two distinct archives. Equal member
        // positions mean the two members are in the same archive.
        let positions =
            [kani::any::<u8>() as usize % 3, kani::any::<u8>() as usize % 3, kani::any::<u8>() as usize % 3];
        kani::assume(positions[0] != positions[1] && positions[0] != positions[2]);
        let mut expected = [false; 3];
        let mut demands = 0;
        for at in 0..3 {
            if positions[0] == at {
                expected[0] = true;
                demands |= edges[0];
            }
            for _ in 0..2 {
                for j in 1..3 {
                    if positions[j] == at && demands & (1 << j) != 0 {
                        expected[j] = true;
                        demands |= edges[j];
                    }
                }
            }
        }
        let mut selected = [false; 3];
        let resolved = select::<Three>(1, &mut selected, Some(&positions), |i, visit| {
            for j in 0..3 {
                if edges[i] & (1 << j) != 0 {
                    visit(j);
                }
            }
            Some(())
        })
        .unwrap();
        assert_eq!(selected, expected);
        assert_eq!(resolved, (0..3).all(|j| demands & (1 << j) == 0 || expected[j]));
        kani::cover!(
            !resolved && selected[2] && positions[1] < positions[2],
            "a backward demand misses a passed archive"
        );
        kani::cover!(
            resolved && selected[1] && selected[2] && positions[1] < positions[2] && edges[2] & 2 != 0,
            "independently selected earlier member satisfies a backward demand"
        );
    }
}

/// An index into the compacted population of selected inputs.
#[derive(Clone, Copy)]
pub struct SelectedOwner(std::num::NonZeroUsize);

impl SelectedOwner {
    pub fn positions(mask: &[bool]) -> impl Iterator<Item = Option<Self>> {
        mask.iter().scan(0, |count, &live| {
            *count += usize::from(live);
            Some(std::num::NonZeroUsize::new(if live { *count } else { 0 }).map(Self))
        })
    }

    pub fn index(self) -> usize {
        self.0.get() - 1
    }
}
