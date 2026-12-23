//! Dropping a value on another thread: unmapping a large file view costs
//! tens of milliseconds for every page read, which need not delay a commit.

/// A value being dropped on another thread, joined when this is dropped.
#[derive(Default)]
pub struct BackgroundDrop(Option<bald_execution::threads::Join<'static, ()>>);

impl BackgroundDrop {
    pub fn start<T: Send + 'static>(value: T) -> Self {
        // On macOS, release a file view before the commit records its file identity.
        if cfg!(target_os = "macos") || bald_execution::embedded() {
            drop(value);
            return Self(None);
        }
        Self(Some(bald_execution::threads::spawn(move || drop(value))))
    }
}

impl Drop for BackgroundDrop {
    fn drop(&mut self) {
        if let Some(thread) = self.0.take() {
            // The thread only drops; the value is gone either way.
            let _ = thread.join();
        }
    }
}
