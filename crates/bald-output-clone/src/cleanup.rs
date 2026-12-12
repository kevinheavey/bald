/// Retain output storage alongside state recording on the existing Darwin
/// executor. A missing executor remains
/// sequential. Both operations finish before returning, each on the `Par`
/// it runs on.
pub fn with_retention<R: Send>(
    par: &bald_par::Par,
    pool: Option<&rayon::ThreadPool>,
    retain: impl FnOnce(&bald_par::Par) + Send,
    record: impl FnOnce(&bald_par::Par) -> R + Send,
) -> R {
    let _ = pool;
    #[cfg(target_os = "macos")]
    if let Some(pool) = pool {
        return par.install_in(pool, |par| par.join(|par| retain(par), |par| record(par)).1);
    }
    retain(par);
    record(par)
}
