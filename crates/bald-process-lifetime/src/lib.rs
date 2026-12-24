use std::mem::ManuallyDrop;

#[cfg(target_os = "linux")]
pub mod child;
#[cfg(target_os = "linux")]
pub mod fault;
#[cfg(unix)]
pub mod room;
#[cfg(unix)]
pub mod unix;

/// Owns a value whose destructor must not run before process exit: tearing
/// down pools or link graphs after the visible work is wasted time.
#[repr(transparent)]
pub struct ProcessLifetime<T> {
    value: ManuallyDrop<T>,
}

impl<T> ProcessLifetime<T> {
    #[inline]
    pub const fn new(value: T) -> Self {
        Self { value: ManuallyDrop::new(value) }
    }

    #[inline]
    pub fn value(&self) -> &T {
        &self.value
    }
}

/// Owns a link's resource whose teardown only a one-shot process may leave
/// to exit: there it is a [`ProcessLifetime`], and in any other link (an
/// embedder, or several links in one process) it is dropped at the end of
/// its scope, so nothing a link built outlives it.
pub struct LinkLifetime<T> {
    value: Storage<T>,
}

enum Storage<T> {
    Scoped(T),
    OneShot(ProcessLifetime<T>),
}

impl<T> LinkLifetime<T> {
    /// `one_shot`: the link's storage is the process's single link
    /// (`StorageOwner::is_one_shot`).
    #[inline]
    pub const fn new(value: T, one_shot: bool) -> Self {
        Self { value: if one_shot { Storage::OneShot(ProcessLifetime::new(value)) } else { Storage::Scoped(value) } }
    }

    #[inline]
    pub fn value(&self) -> &T {
        match &self.value {
            Storage::Scoped(value) => value,
            Storage::OneShot(value) => value.value(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{LinkLifetime, ProcessLifetime};
    use std::sync::atomic::{AtomicBool, Ordering};

    struct SetsOnDrop<'a>(&'a AtomicBool);

    impl Drop for SetsOnDrop<'_> {
        fn drop(&mut self) {
            assert!(!self.0.swap(true, Ordering::Relaxed), "ran the destructor twice");
        }
    }

    #[test]
    fn only_a_one_shot_link_leaves_its_resources_to_exit() {
        let (kept, dropped) = (AtomicBool::new(false), AtomicBool::new(false));
        {
            let one_shot = LinkLifetime::new(SetsOnDrop(&kept), true);
            let scoped = LinkLifetime::new(SetsOnDrop(&dropped), false);
            assert!(std::ptr::eq(one_shot.value().0, &kept));
            assert!(std::ptr::eq(scoped.value().0, &dropped));
        }
        assert!(!kept.load(Ordering::Relaxed));
        assert!(dropped.load(Ordering::Relaxed));
    }

    #[test]
    fn dropping_the_owner_does_not_run_the_inner_destructor() {
        let dropped = AtomicBool::new(false);
        {
            let _owner = ProcessLifetime::new(SetsOnDrop(&dropped));
        }
        assert!(!dropped.load(Ordering::Relaxed));
    }
}
