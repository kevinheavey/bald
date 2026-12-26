use crate::{InitializedGlobals, ShardGlobalId};
use std::mem::MaybeUninit;

/// Room for a value of each name of a shard, written when the name is first used.
pub struct FirstUses<'a, T> {
    cells: &'a mut [MaybeUninit<T>],
    ready: InitializedGlobals,
}

impl<'a, T> FirstUses<'a, T> {
    pub fn new(cells: &'a mut [MaybeUninit<T>]) -> Self {
        let ready = InitializedGlobals::new(cells.len());
        Self { cells, ready }
    }

    /// The value of a name. The first time, `first` makes it.
    #[inline(always)]
    pub fn get(&mut self, id: ShardGlobalId, first: impl FnOnce() -> T) -> &mut T {
        get(self.cells, &mut self.ready, id, first)
    }

    /// All values, once every name was used.
    pub fn finish(self) -> &'a mut [T] {
        let used = self.ready.count();
        debug_assert_eq!(used, self.cells.len());
        // SAFETY: each use of a new name wrote a cell and was counted, so all are written.
        unsafe { self.cells[..used].assume_init_mut() }
    }
}

/// [`FirstUses::get`], where the bits of `ready` say which cells it wrote.
#[inline(always)]
fn get<'a, T>(
    cells: &'a mut [MaybeUninit<T>],
    ready: &mut InitializedGlobals,
    id: ShardGlobalId,
    first: impl FnOnce() -> T,
) -> &'a mut T {
    let cell = &mut cells[id.index()];
    if ready.missing(id) {
        let value = cell.write(first());
        ready.mark(id);
        value
    } else {
        // SAFETY: only this function writes the cells, and a set bit says that
        // it wrote this one on an earlier use.
        unsafe { cell.assume_init_mut() }
    }
}
