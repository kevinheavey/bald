// Keep randomized standard-library hash keys deterministic inside Kani.
pub struct FixtureKeys<T>(std::marker::PhantomData<T>);

#[allow(dead_code, reason = "called through Kani stubbing")]
impl<T: 'static> FixtureKeys<T> {
    pub fn read<F: FnOnce(&T) -> R, R>(_: &'static std::thread::LocalKey<T>, read: F) -> R {
        let seed = std::cell::Cell::new((0u64, 0u64));
        read((&seed as &dyn std::any::Any).downcast_ref::<T>().unwrap())
    }
}
