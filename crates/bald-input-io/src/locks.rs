#![expect(
    clippy::disallowed_types,
    reason = "Phase A: unconverted: a public trait over std::sync::Mutex; this batch no longer uses it, Phase B removes it"
)]
use std::sync::{Mutex, MutexGuard};
/// Recover poisoned guards so the original thread's panic can surface.
pub trait LockIgnoringPoison<T> {
    fn lock_ignoring_poison(&self) -> MutexGuard<'_, T>;
}
impl<T> LockIgnoringPoison<T> for Mutex<T> {
    fn lock_ignoring_poison(&self) -> MutexGuard<'_, T> {
        self.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
    }
}
