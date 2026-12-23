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
    mark: impl FnMut(N) -> bool,
    edges: impl FnMut(N, &mut dyn FnMut(N)) -> Option<()>,
) -> Option<()> {
    let mut work = Work { pending: S::default(), mark };
    for root in roots {
        work.reach(root);
    }
    finish(work, edges)
}

/// Expand the roots already marked and queued.
#[inline(always)]
pub fn drain<N: Copy, S: Stack<N>>(
    pending: S,
    mark: impl FnMut(N) -> bool,
    edges: impl FnMut(N, &mut dyn FnMut(N)) -> Option<()>,
) -> Option<()> {
    finish(Work { pending, mark }, edges)
}

#[inline(always)]
fn finish<N: Copy, S: Stack<N>>(
    mut work: Work<S, impl FnMut(N) -> bool>,
    mut edges: impl FnMut(N, &mut dyn FnMut(N)) -> Option<()>,
) -> Option<()> {
    expand(&mut work, &mut |section, work: &mut Work<S, _>| edges(section, &mut |target| work.reach(target)))
}

/// What is marked, and which marked sections still have edges to follow.
struct Work<S, M> {
    pending: S,
    mark: M,
}

impl<S, M> Work<S, M> {
    /// Queue `target` if this is the first time that it is reached.
    #[inline(always)]
    fn reach<N: Copy>(&mut self, target: N)
    where
        S: Stack<N>,
        M: FnMut(N) -> bool,
    {
        if (self.mark)(target) {
            self.pending.push(target);
        }
    }
}

/// Passes each target of a section to [`Work::reach`], or fails if they cannot be read.
trait Edges<N, W> {
    fn follow(&mut self, section: N, work: &mut W) -> Option<()>;
}

impl<N, W, F: FnMut(N, &mut W) -> Option<()>> Edges<N, W> for F {
    #[inline(always)]
    fn follow(&mut self, section: N, work: &mut W) -> Option<()> {
        self(section, work)
    }
}

/// Follow the edges of every pending section.
#[inline(always)]
fn expand<N, S: Stack<N>, M>(work: &mut Work<S, M>, edges: &mut impl Edges<N, Work<S, M>>) -> Option<()> {
    while let Some(section) = work.pending.pop() {
        edges.follow(section, work)?;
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
