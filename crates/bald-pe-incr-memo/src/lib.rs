//! What a re-placing patch worked out about an object, by object index and
//! bytes: section keys (placement asks three times per changed object, of
//! tens of thousands of sections in Debug ones) and selection dependencies.

#[derive(Default)]
pub struct Memo<T>(std::sync::Mutex<rustc_hash::FxHashMap<(usize, usize, usize), T>>);

impl<T: Clone> Memo<T> {
    /// Object `oi`'s value, whose bytes are `data`: `work` works it out
    /// the first time.
    pub fn get<U: Into<T>>(&self, oi: usize, data: &[u8], work: impl FnOnce() -> U) -> T {
        let key = (oi, data.as_ptr() as usize, data.len());
        let lock = || self.0.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(value) = lock().get(&key) {
            return value.clone();
        }
        let value = work().into();
        lock().entry(key).or_insert(value).clone()
    }
}
