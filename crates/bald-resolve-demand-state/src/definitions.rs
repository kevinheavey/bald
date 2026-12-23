/// The regular definitions at `boundary`, which may lie past the inputs; on a
/// plugin's `rescan`, without those that archive members make.
pub fn group_definitions<'link, T: bald_resolve_extract_types::ExtractionInput<'link>>(
    files: &[T],
    live: &[bool],
    boundary: usize,
    rescan: bool,
) -> rustc_hash::FxHashSet<&'link [u8]> {
    let mut original = std::borrow::Cow::Borrowed(live);
    if rescan {
        for (live, file) in original.to_mut().iter_mut().zip(files) {
            *live &= !matches!(
                file.extraction_view(),
                bald_resolve_extract_types::ExtractionView::Summary { lazy: true, .. }
            );
        }
    }
    bald_resolve_extract_types::demand::regular_definitions(files, &original, boundary.min(files.len()))
}
