use anyhow::Result;
use bald_input_load::InputContext;
use bald_input_types::RawInput;
use bald_link_lto_plugin::fat::Pending;
use bald_lto_extraction_history::{History, Provenance, reads::OutputOrigins};
use bald_resolve_extract_types::Roots;

/// An uncompiled link may still have compacted its inputs and need to restore
/// fat archive members. Publish the resulting report coordinates as usual.
pub fn without_codegen<'link>(
    input_context: &InputContext<'link>,
    files: &mut Vec<RawInput<'link>>,
    positions: Option<Vec<usize>>,
    pending: &[Pending<'link>],
    history: Option<Box<History<'link>>>,
    (roots, final_image): (Roots<'_>, bool),
) -> Result<Option<Box<Provenance<'link>>>> {
    if pending.is_empty() && history.is_none() {
        return Ok(None);
    }
    let end = files.len();
    let positions = positions.unwrap_or_else(|| (0..end).collect());
    let mut restored = Vec::new();
    bald_par::temp_root(|par| {
        bald_link_lto_generated::pending_fat::restore(
            par,
            input_context.storage(),
            files,
            pending,
            (&positions, |input, read| restored.push((input, read))),
            (end, 0, usize::MAX, false),
            roots,
            (&[], &Default::default(), None, final_image),
        )
    })?;
    Ok(history.map(|history| {
        let end = files.len();
        let origins = OutputOrigins::new(positions, pending.iter().map(|p| p.position), restored, end..end, 0);
        Box::new(Provenance::new(origins, None, Some(history)))
    }))
}
