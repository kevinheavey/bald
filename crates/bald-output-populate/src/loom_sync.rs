//! `bald_par`'s lock API over Loom's primitives, for the controller under
//! `--cfg loom`. A wake must reacquire the same mutex and recheck the
//! production predicate.

pub(crate) use loom::sync::atomic::{AtomicBool, AtomicUsize};

pub(crate) struct Mutex<T>(loom::sync::Mutex<T>);

impl<T> Mutex<T> {
    pub(crate) fn new(value: T) -> Self {
        Self(loom::sync::Mutex::new(value))
    }

    pub(crate) fn with<R>(&self, f: impl FnOnce(&mut T) -> R + Send) -> R {
        f(&mut self.0.lock().unwrap())
    }
}

pub(crate) struct Condvar(loom::sync::Condvar);

impl Condvar {
    pub(crate) fn new() -> Self {
        Self(loom::sync::Condvar::new())
    }

    pub(crate) fn notify_all(&self) {
        self.0.notify_all();
    }

    pub(crate) fn wait_while<T, R>(
        &self,
        mutex: &Mutex<T>,
        mut condition: impl FnMut(&mut T) -> bool + Send,
        f: impl FnOnce(&mut T) -> R + Send,
    ) -> R {
        let mut guard = mutex.0.lock().unwrap();
        while condition(&mut guard) {
            guard = self.0.wait(guard).unwrap();
        }
        f(&mut guard)
    }
}
