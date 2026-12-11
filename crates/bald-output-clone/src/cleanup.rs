/// Retain output storage alongside state recording on the existing Darwin
/// executor. A missing executor remains
/// sequential. Both operations finish before returning.
pub fn with_retention<R: Send>(
    par: &bald_par::Par,
    pool: Option<&rayon::ThreadPool>,
    retain: impl FnOnce() + Send,
    record: impl FnOnce() -> R + Send,
) -> R {
    let _ = (par, pool);
    #[cfg(target_os = "macos")]
    if let Some(pool) = pool {
        return par.install_in(pool, |par| par.join(|_| retain(), |_| record()).1);
    }
    retain();
    record()
}
