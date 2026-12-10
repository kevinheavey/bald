//! Visit exactly the sections reachable from the current roots. Mark on
//! insertion so duplicate references never increase the size of the worklist.
pub trait Stack<N>: Default {
    fn push(&mut self, node: N);
    fn pop(&mut self) -> Option<N>;
}

impl<N> Stack<N> for Vec<N> {
    fn push(&mut self, node: N) {
        self.push(node);
    }
    fn pop(&mut self) -> Option<N> {
        self.pop()
    }
}

pub fn walk<N: Copy, S: Stack<N>>(
    roots: impl IntoIterator<Item = N>,
    mut mark: impl FnMut(N) -> bool,
    edges: impl FnMut(N, &mut dyn FnMut(N)) -> Option<()>,
) -> Option<()> {
    let mut pending = S::default();
    for root in roots {
        if mark(root) {
            pending.push(root);
        }
    }
    drain(pending, mark, edges)
}

/// Expand the roots already marked and queued.
#[inline(always)]
pub fn drain<N: Copy, S: Stack<N>>(
    mut pending: S,
    mut mark: impl FnMut(N) -> bool,
    mut edges: impl FnMut(N, &mut dyn FnMut(N)) -> Option<()>,
) -> Option<()> {
    while let Some(section) = pending.pop() {
        edges(section, &mut |target| {
            if mark(target) {
                pending.push(target);
            }
        })?;
    }
    Some(())
}

#[cfg(kani)]
pub mod bounded {
    use super::Stack;
    // This instance has exactly three nodes. Indexing the bounded stack
    // also checks that at most three pending sections can coexist.
    #[derive(Default)]
    pub struct Three {
        nodes: [usize; 3],
        len: usize,
    }

    impl Stack<usize> for Three {
        fn push(&mut self, node: usize) {
            self.nodes[self.len] = node;
            self.len += 1;
        }

        fn pop(&mut self) -> Option<usize> {
            self.len = self.len.checked_sub(1)?;
            Some(self.nodes[self.len])
        }
    }
}

#[cfg(kani)]
mod proofs {
    use super::{bounded::Three, walk};

    #[kani::proof]
    #[kani::unwind(5)]
    fn reachable_sections_are_exactly_the_least_closed_set() {
        let edges: [u8; 3] = kani::any();
        let roots = kani::any::<u8>() & 7;
        let mut marked = 0u8;
        let mut visits = 0u8;
        walk::<_, Three>(
            (0..3).filter(|i| roots & (1 << i) != 0),
            |i: usize| {
                let previous = marked;
                marked |= 1 << i;
                marked != previous
            },
            |i, ask| {
                assert_eq!(visits & (1 << i), 0);
                visits |= 1 << i;
                for j in 0..3 {
                    if edges[i] & (1 << j) != 0 {
                        ask(j);
                    }
                }
                Some(())
            },
        )
        .unwrap();
        assert_eq!(marked, visits);
        // On three vertices every reachable vertex has a simple path of
        // length at most two. Enumerate those paths independently.
        let mut expected = roots;
        for (i, &row) in edges.iter().enumerate() {
            if roots & (1 << i) != 0 {
                expected |= row & 7;
                for (j, &next) in edges.iter().enumerate() {
                    if row & (1 << j) != 0 {
                        expected |= next & 7;
                    }
                }
            }
        }
        assert_eq!(marked, expected);
        kani::cover!(
            roots == 1 && marked == 1 && edges[1] & 4 != 0 && edges[2] & 2 != 0,
            "an unrooted mutual cycle stays dead"
        );
        kani::cover!(roots == 1 && edges[0] & 4 == 0 && marked == 7, "a two-edge path keeps its last section");
    }
}
