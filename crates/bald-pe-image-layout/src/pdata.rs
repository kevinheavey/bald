use bald_coff::CoffObject;
use bald_pe_write_prepare::Prepared;
use bald_pe_write_types::OutputSectionId;
use std::fmt::Write as _;

/// The error for an exception table of `size` bytes in `out` that is not whole
/// records. It names each object with a section, of those `counts` takes, that
/// is not whole records either or, failing that, whose alignment pads the table.
#[cold]
pub fn partial_records(
    objects: &[CoffObject<'_>],
    prepared: &Prepared<'_>,
    out: OutputSectionId,
    (size, record_size): (u64, u64),
    counts: impl Fn(&CoffObject<'_>, usize) -> bool,
) -> anyhow::Error {
    let (mut partial, mut padding) = (String::new(), String::new());
    for (object, placements) in objects.iter().zip(&prepared.placements) {
        let headers = (placements.iter().enumerate())
            .filter(|(section, at)| !at.dropped() && !at.folded && at.out == out && counts(object, *section))
            .map(|(section, _)| &object.sections[section]);
        let (mut bytes, mut alignment) = (0, 1);
        for header in headers {
            let size = u64::from(header.contribution_size());
            if !size.is_multiple_of(record_size) {
                bytes += size;
            }
            alignment = alignment.max(header.contribution_alignment(false));
        }
        if bytes != 0 {
            let _ = write!(partial, "\n>>> {bytes} bytes in {}", object.name);
        }
        if !record_size.is_multiple_of(alignment) {
            let _ = write!(padding, "\n>>> aligned to {alignment} bytes in {}", object.name);
        }
    }
    let places = if partial.is_empty() { padding } else { partial };
    anyhow::Error::msg(format!("unexpected .pdata size: {size} is not a multiple of {record_size}{places}"))
}
