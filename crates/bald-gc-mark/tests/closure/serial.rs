// A four-node frontier fits one batch. Execute the actual scope and spawn
// closures immediately, including the production walk's batch swapping.
use bald_par::Par;
pub(super) struct Worker<'a>(pub(super) &'a Par);
pub(super) struct Scope<'a> {
    worker: &'a Par,
    nested: bool,
}

impl<'a> Worker<'a> {
    pub(super) fn scope(self, f: impl FnOnce(&Par, &Scope<'a>)) {
        f(self.0, &Scope { worker: self.0, nested: false });
    }
}

impl Scope<'_> {
    pub(super) fn spawn(&self, f: impl FnOnce(&Par, &Self)) {
        assert!(!self.nested, "a four-node batch must never spawn a second batch");
        f(self.worker, &Self { worker: self.worker, nested: true });
    }
}

#[allow(dead_code, reason = "called through kani::stub")]
fn outside_blocking_section() -> bool {
    false
}

#[allow(dead_code, reason = "called through kani::stub")]
trait SingleGroup: rayon::iter::ParallelIterator {
    fn unexpected_parallel_collect<C>(self) -> C {
        unreachable!("one armed group must run the serial activation loop");
    }
}
impl<I: rayon::iter::ParallelIterator> SingleGroup for I {}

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
