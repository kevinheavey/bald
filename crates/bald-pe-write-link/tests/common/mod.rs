use bald_coff::CoffObject;
use bald_coff_archive::ShortImport;
use bald_pe_write_link::{ImageDestination, link_timed};
use bald_pe_write_plan::{LinkOutput, PeOptions};

/// Link an in-memory image with a fresh timer and parallel context for each invocation.
pub(crate) fn link<'a>(
    objects: &'a [CoffObject<'a>],
    imports: &[ShortImport],
    options: &'a PeOptions,
) -> anyhow::Result<LinkOutput<'a>> {
    let mut timer = bald_timing::Timer::new(false, false, std::time::Instant::now(), None, None);
    bald_test_support_par::par(|par| {
        link_timed(par, objects, (imports, None), options, &mut timer, ImageDestination::Buffered, None)
    })
}
