//! Retained snapshots may reuse a digest already computed for a build ID.
use std::path::Path;
pub fn retain_recorded(par: &bald_par::Par, context: &bald_input_load::InputContext<'_>, output: &Path, cache: &Path) {
    let seal = bald_input_cache_state::published_seal(context.cache_read(), output);
    #[cfg(target_os = "linux")]
    if !bald_input_cache_io::output_digest::forked()
        && let Some(expected) = bald_input_cache_state::settled_output(context.cache_read())
        && let Some(digest) = bald_input_cache_state::output_digests(context.cache_read())
            .and_then(|d| d.retained(expected.identity().size))
        && let Some(pool) = context.retention_executor()
    {
        let refresh = |par: &bald_par::Par| {
            let (expected, kept) = (expected.with_digest(Some(digest)), super::path_beside(cache));
            if !bald_retained_build_id::refresh(par, output, &kept, expected) {
                bald_retained_build_id::invalidate(&kept);
                super::keep::<false>(par, output, &kept, seal, &[], None);
                bald_retained_build_id::remember(output, &kept, expected);
            }
        };
        par.install_in(pool, |par| refresh(par));
        return;
    }
    #[cfg(not(target_os = "linux"))]
    let _ = (par, context);
    super::keep::<false>(par, output, &super::path_beside(cache), seal, &[], None);
}
