//! Read-ahead advice for an incremental Mach-O patch's state and output.

/// Have the system read the tables a patch of `output` reads from it: its
/// link-edit data and unwind information. A patched output is a new file
/// whose unchanged pages were never read, or a large build pushed out of the
/// cache since: read one table at a time, under the build's writes, they
/// took the placer ~100-300 ms of waiting.
pub fn read_tables_ahead(output: &std::path::Path) {
    let Ok(file) = std::fs::File::open(output) else {
        return;
    };
    let Some(image) = bald_macho_incr_image::image::OutputImage::read(&file) else {
        return;
    };
    let tables = (image.sections.iter())
        .filter(|section| matches!(section.sectname.as_str(), "__unwind_info" | "__eh_frame"))
        .map(|section| (u64::from(section.offset), section.size));
    let linkedit = image.segment("__LINKEDIT").map(|segment| (segment.fileoff, segment.filesize));
    let ranges: Vec<_> = tables.chain(linkedit).filter(|&(at, len)| at != 0 && len != 0).collect();
    bald_macho_incr_image::image::read_ahead(&file, &ranges);
}

/// [`read_ahead`](bald_macho_incr_image::image::read_ahead) of the whole state (`state_len` bytes) and of
/// [`read_tables_ahead`] for `output`, from another thread. On macOS the
/// advice waits about as long as queueing the reads takes (9 ms for typst's
/// 56 MB state), so the caller's checksum starts meanwhile. Hints only:
/// without the thread, none.
pub fn read_ahead_apart(state: &std::fs::File, state_len: u64, output: &std::path::Path) {
    let (state, output) = (state.try_clone(), output.to_owned());
    let _ = std::thread::Builder::new().name("bald-read-ahead".into()).spawn(move || {
        if let Ok(state) = state {
            bald_macho_incr_image::image::read_ahead(&state, &[(0, state_len)]);
        }
        read_tables_ahead(&output);
    });
}
