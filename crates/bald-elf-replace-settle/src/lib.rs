//! What each of many objects keeps, where what one keeps asks another to
//! keep more.
//!
//! An edit to widely used code changes hundreds of objects at once, and a
//! section one of them keeps for another reaches further in turn. Working
//! every object out again for each such step took most of a patch's time:
//! here only the objects asked for more are worked out again, together, and
//! each section is read for what it asks once.
use bald_par::ParIteratorExt;
use rayon::iter::ParallelIterator;

mod rounds;

/// Asks object `.0` to keep its section `.1`.
pub type Ask<'a> = &'a mut dyn FnMut(usize, usize);

/// What object `.0` keeps from the roots `.1`, on the `Par` it is given.
pub type Keep<'a, T> = dyn Fn(&bald_par::Par, usize, &[usize]) -> Result<T, String> + Sync + 'a;

pub struct Kept<'a, T> {
    pub keep: &'a Keep<'a, T>,
    /// How many sections object `k` has, and whether it keeps one.
    pub sections: &'a dyn Fn(usize) -> usize,
    pub has: &'a dyn Fn(&T, usize) -> bool,
    /// What a section object `k` keeps asks of the other objects.
    pub uses: &'a dyn Fn(usize, usize, Ask<'_>),
    /// What all that object `k` keeps asks, of itself too.
    pub whole: &'a dyn Fn(usize, &T, Ask<'_>),
}

/// What each object keeps from `roots` and from what the others ask of it.
pub fn settle<T: Send>(par: &bald_par::Par, roots: Vec<Vec<usize>>, kept: &Kept<'_, T>) -> Result<Vec<T>, String> {
    let read = (0..roots.len()).map(|k| vec![false; (kept.sections)(k)]).collect();
    let states = roots.iter().map(|_| None).collect();
    let states = rounds::settle(roots, read, states, &Parallel { par, kept })?;
    Ok(states.into_iter().flatten().collect())
}

struct Parallel<'a, T> {
    par: &'a bald_par::Par,
    kept: &'a Kept<'a, T>,
}

impl<T: Send> rounds::Objects<T> for Parallel<'_, T> {
    fn keep(&self, again: &[usize], roots: &[Vec<usize>], states: &mut [Option<T>]) -> Result<(), String> {
        let found: Vec<Result<T, String>> =
            self.par.iter(again).map_par(|par, &k| (self.kept.keep)(par, k, &roots[k])).collect();
        for (&k, found) in again.iter().zip(found) {
            states[k] = Some(found?);
        }
        Ok(())
    }

    fn has(&self, state: &T, section: usize) -> bool {
        (self.kept.has)(state, section)
    }

    fn uses(&self, k: usize, section: usize, states: &[Option<T>], asked: &mut rounds::Asked) {
        (self.kept.uses)(k, section, &mut |j, at| asked.ask(self, states, j, at));
    }

    fn whole(&self, k: usize, state: &T, states: &[Option<T>], asked: &mut rounds::Asked) {
        (self.kept.whole)(k, state, &mut |j, at| asked.ask(self, states, j, at));
    }
}
