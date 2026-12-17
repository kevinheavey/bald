//! Thread-local CPU placement for tests and benchmarks.
use nix::sched::{CpuSet, sched_getaffinity, sched_setaffinity};
use nix::unistd::Pid;

fn current() -> Pid {
    Pid::from_raw(0)
}

fn cpus(mask: &CpuSet) -> impl Iterator<Item = usize> + '_ {
    (0..CpuSet::count()).filter(|&cpu| mask.is_set(cpu).unwrap())
}

pub fn allowed() -> Option<Vec<usize>> {
    let mask = sched_getaffinity(current()).ok()?;
    Some(cpus(&mask).collect())
}

/// Pin this worker for its lifetime.
pub fn pin(cpu: usize) {
    let mut mask = CpuSet::new();
    mask.set(cpu).unwrap();
    sched_setaffinity(current(), &mask).unwrap();
}

/// Pin the calling thread to one allowed CPU until the guard drops.
#[must_use]
pub fn pin_one() -> impl Drop {
    struct Restore(CpuSet, std::marker::PhantomData<*mut ()>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let _ = sched_setaffinity(current(), &self.0);
        }
    }

    let mask = sched_getaffinity(current()).unwrap();
    pin(cpus(&mask).next().expect("an allowed CPU"));
    Restore(mask, std::marker::PhantomData)
}

#[test]
fn nested_pins_restore_the_callers_allowed_cpus() {
    let original = allowed().unwrap();
    let outer = pin_one();
    assert_eq!(allowed().unwrap(), &original[..1]);
    drop(pin_one());
    assert_eq!(allowed().unwrap(), &original[..1]);
    drop(outer);
    assert_eq!(allowed().unwrap(), original);
}
