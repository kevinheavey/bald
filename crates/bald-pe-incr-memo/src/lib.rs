//! What a re-placing patch worked out about an object, by object index and
//! bytes: section keys (placement asks three times per changed object, of
//! tens of thousands of sections in Debug ones) and selection dependencies.

#[derive(Default)]
pub struct Memo<T>(bald_par::Mutex<rustc_hash::FxHashMap<(usize, usize, usize), T>>);

impl<T: Clone + Send> Memo<T> {
    /// Object `oi`'s value, whose bytes are `data`: `work` works it out
    /// the first time.
    pub fn get<U: Into<T>>(&self, oi: usize, data: &[u8], work: impl FnOnce() -> U) -> T {
        let key = (oi, data.as_ptr() as usize, data.len());
        self.0.with(|memo| memo.get(&key).cloned()).unwrap_or_else(|| {
            let value = work().into();
            self.0.with(|memo| memo.entry(key).or_insert(value).clone())
        })
    }
}
