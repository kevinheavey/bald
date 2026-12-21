//! A structural link refreshes planning and retains verified relocation work.
use std::io::Write as _;
pub fn write(
    par: &bald_par::Par,
    request: bald_output::WriteRequest<'_, '_>,
    stats: bool,
) -> bald_error_core::Result<Option<bald_output_unmap::PendingUnmap>> {
    write_retaining(par, request, stats, None)
}

pub fn write_retaining(
    par: &bald_par::Par,
    request: bald_output::WriteRequest<'_, '_>,
    stats: bool,
    image: Option<&bald_par::Once<bald_output_unmap::FinishedImage>>,
) -> bald_error_core::Result<Option<bald_output_unmap::PendingUnmap>> {
    let reuse = bald_elf_reuse::Reuse::open(request.cache.read(), request.files);
    let debug_twins = &request.layout.sections.debug_twins;
    let result = bald_output::write_retaining(par, request, reuse.as_ref(), image)?;
    if stats {
        let _ = match debug_twins.get() {
            Some(twins) => writeln!(std::io::stderr(), "bald: debug COMDAT twin map: {} entries", twins.len()),
            None => writeln!(std::io::stderr(), "bald: debug COMDAT twin map: not needed"),
        };
    }
    if let Some(reuse) = reuse {
        reuse.session.save();
        if stats {
            reuse.session.report();
        }
    }
    Ok(result)
}
