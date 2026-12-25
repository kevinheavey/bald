//! The rounds of `settle`: which objects to work out again, and what they ask.

/// The objects that are worked out. `T` is what one keeps.
pub(super) trait Objects<T> {
    /// Put what each object of `again` keeps from its `roots` into `states`.
    fn keep(&self, again: &[usize], roots: &[Vec<usize>], states: &mut [Option<T>]) -> Result<(), String>;
    fn has(&self, state: &T, section: usize) -> bool;
    /// Hand each thing that a section of object `k` asks to `asked.ask`.
    fn uses(&self, k: usize, section: usize, states: &[Option<T>], asked: &mut Asked);
    /// The same for what all of `state`, which object `k` keeps, asks.
    fn whole(&self, k: usize, state: &T, states: &[Option<T>], asked: &mut Asked);
}

/// What the objects were asked to keep.
pub(super) struct Asked {
    roots: Vec<Vec<usize>>,
    /// Whether a section is among the `roots`.
    rooted: Vec<Vec<bool>>,
    /// The objects with a new root, and whether an object is one.
    next: Vec<usize>,
    queued: Vec<bool>,
}

impl Asked {
    fn new(roots: Vec<Vec<usize>>, read: &[Vec<bool>]) -> Self {
        let mut rooted = Vec::with_capacity(roots.len());
        let mut next = Vec::with_capacity(roots.len());
        let mut k = 0;
        while k < roots.len() {
            let mut marks = vec![false; read[k].len()];
            let mut at = 0;
            while at < roots[k].len() {
                marks[roots[k][at]] = true;
                at += 1;
            }
            rooted.push(marks);
            next.push(k);
            k += 1;
        }
        Self { queued: vec![false; roots.len()], roots, rooted, next }
    }

    /// Object `j` is to keep its section `at`.
    pub fn ask<T>(&mut self, objects: &impl Objects<T>, states: &[Option<T>], j: usize, at: usize) {
        let kept = match &states[j] {
            Some(state) => objects.has(state, at),
            None => false,
        };
        if kept || self.rooted[j][at] {
            return;
        }
        self.rooted[j][at] = true;
        self.roots[j].push(at);
        if !self.queued[j] {
            self.queued[j] = true;
            self.next.push(j);
        }
    }

    /// Read what object `k` keeps for what it asks: each section once.
    fn read<T>(&mut self, objects: &impl Objects<T>, states: &[Option<T>], k: usize, read: &mut [bool]) {
        let Some(state) = &states[k] else { return };
        let mut section = 0;
        while section < read.len() {
            if !read[section] && objects.has(state, section) {
                read[section] = true;
                objects.uses(k, section, states, self);
            }
            section += 1;
        }
        objects.whole(k, state, states, self);
    }

    /// The objects to work out again now.
    fn take(&mut self) -> Vec<usize> {
        let mut at = 0;
        while at < self.next.len() {
            self.queued[self.next[at]] = false;
            at += 1;
        }
        std::mem::take(&mut self.next)
    }
}

/// `read` has a mark for each section of each object, none of them set. `states` has a place for each object.
pub(super) fn settle<T>(
    roots: Vec<Vec<usize>>,
    read: Vec<Vec<bool>>,
    states: Vec<Option<T>>,
    objects: &impl Objects<T>,
) -> Result<Vec<Option<T>>, String> {
    let asked = Asked::new(roots, &read);
    rounds(asked, read, states, objects)
}

/// Work objects out until none is asked for more.
fn rounds<T>(
    mut asked: Asked,
    mut read: Vec<Vec<bool>>,
    mut states: Vec<Option<T>>,
    objects: &impl Objects<T>,
) -> Result<Vec<Option<T>>, String> {
    loop {
        let again = asked.take();
        if again.is_empty() {
            return Ok(states);
        }
        objects.keep(&again, &asked.roots, &mut states)?;
        let mut at = 0;
        while at < again.len() {
            let k = again[at];
            asked.read(objects, &states, k, &mut read[k]);
            at += 1;
        }
    }
}
