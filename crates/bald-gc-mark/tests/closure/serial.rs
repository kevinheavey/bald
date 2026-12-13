// A four-node frontier fits one batch. Execute the actual scope and spawn
// closures immediately, including the production walk's batch swapping.
use bald_par::Par;
pub(super) struct Worker<'a>(pub(super) &'a Par);
pub(super) struct Scope<'a> {
    worker: &'a Par,
    spawned: std::cell::Cell<bool>,
}

impl<'a> Worker<'a> {
    pub(super) fn scope(self, f: impl FnOnce(&Par, &Scope<'a>)) {
        f(self.0, &Scope { worker: self.0, spawned: std::cell::Cell::new(false) });
    }
}

impl Scope<'_> {
    pub(super) fn spawn(&self, f: impl FnOnce(&Par, &Self)) {
        assert!(!self.spawned.replace(true), "four nodes must fit in a single batch");
        f(self.worker, self);
    }
}

#[allow(dead_code, reason = "called through kani::stub")]
fn outside_blocking_section() -> bool {
    false
}

// Use the same filter, mark and target extraction as the parallel
// collector. The fixture tries both orders of the two groups.
impl Worker<'_> {
    pub(super) fn iter<'a>(self, groups: &'a [ArmedFdeGroup]) -> Groups<'a> {
        Groups(groups)
    }
}

pub(super) struct Groups<'a>(&'a [ArmedFdeGroup]);
pub(super) struct Found(Vec<InputSectionId>);

impl<'a> Groups<'a> {
    pub(super) fn flat_map_iter<I>(self, visit: impl Fn(&'a ArmedFdeGroup) -> I) -> Found
    where
        I: Iterator<Item = InputSectionId>,
    {
        let mut found = Vec::new();
        for group in self.0 {
            for id in visit(group) {
                found.push(id);
            }
        }
        Found(found)
    }
}

impl Found {
    pub(super) fn collect(self) -> Vec<InputSectionId> {
        self.0
    }
}

// LinkStorage owns an empty archive lookup table. Its hash seed is incidental
// to the GC drain, which never looks up or inserts an archive member.
struct FixtureKeys<T>(std::marker::PhantomData<T>);

#[allow(dead_code, reason = "used by the Kani entropy stub")]
impl<T: 'static> FixtureKeys<T> {
    fn read<F, R>(_: &'static std::thread::LocalKey<T>, read: F) -> R
    where
        F: FnOnce(&T) -> R,
    {
        let seed = std::cell::Cell::new((0u64, 0u64));
        let key = (&seed as &dyn std::any::Any).downcast_ref::<T>().expect("unexpected thread-local key type");
        read(key)
    }
}

// No frontier can exceed the four nodes. Check every push, including
// pushes to reused buffers of a potentially smaller capacity.
#[allow(dead_code, reason = "called through kani::stub")]
fn frontier<T>() -> Vec<T> {
    Vec::with_capacity(4)
}

#[allow(dead_code, reason = "called through kani::stub")]
fn enqueue<T, A: std::alloc::Allocator>(pending: &mut Vec<T, A>, value: T) {
    assert!(pending.push_within_capacity(value).is_ok());
}

// Keep the allocation size concrete even when the seed count is symbolic.
// The walk still sees the exact input length and order.
#[allow(dead_code, reason = "called through kani::stub")]
fn copy_batch<T: Clone>(chunk: &[T]) -> Vec<T> {
    let mut batch = Vec::with_capacity(4);
    for section in chunk {
        assert!(batch.push_within_capacity(section.clone()).is_ok());
    }
    batch
}
