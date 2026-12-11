//! Retained snapshots may reuse a digest already computed for a build ID.
use std::path::Path;
pub fn retain_recorded(context: &bald_input_load::InputContext<'_>, output: &Path, cache: &Path) {
    let seal = bald_input_cache_state::published_seal(context.cache_read(), output);
    #[cfg(target_os = "linux")]
    if !bald_input_cache_io::output_digest::forked()
        && let Some(expected) = bald_input_cache_state::settled_output(context.cache_read())
        && let Some(digest) = bald_input_cache_state::output_digests(context.cache_read())
            .and_then(|d| d.retained(expected.identity().size))
        && let Some(pool) = context.retention_executor()
    {
        let refresh = || {
            let (expected, kept) = (expected.with_digest(Some(digest)), super::path_beside(cache));
            if !bald_par::temp_root(|par| bald_retained_build_id::refresh(par, output, &kept, expected)) {
                bald_retained_build_id::invalidate(&kept);
                super::keep::<false>(output, &kept, seal, &[]);
                bald_retained_build_id::remember(output, &kept, expected);
            }
        };
        bald_par::temp_root(|par| par.install_in(pool, |_| refresh()));
        return;
    }
    #[cfg(not(target_os = "linux"))]
    let _ = context;
    super::keep::<false>(output, &super::path_beside(cache), seal, &[]);
}
