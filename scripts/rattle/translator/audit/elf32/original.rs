// Keep the public transcoder, its memory owner, summary decisions and
// error categories on the original side of the comparison.
fn widen_object(
    par: &bald_par::Par,
    file: &[u8],
    summary: bool,
    relocatable: bool,
) -> core::result::Result<Vec<u8>, Reply> {
    use bald_error_core::{ErrorKind, marker_kind};
    let storage = LinkStorage::new();
    storage.set_relocatable_output(relocatable);
    let result = if summary {
        bald_input_elf32::transcode_summary(par, &storage, "member.o", file)
    } else {
        bald_input_elf32::transcode(par, &storage, "member.o", file)
    };
    result.map(|bytes| bytes.to_vec()).map_err(|error| {
        let kind = error.chain().find_map(marker_kind);
        let code = match kind {
            None => 7,
            Some(ErrorKind::UnsupportedFeature) => 8,
            _ => panic!("unexpected ELF diagnostic category"),
        };
        image_problem(code, error.to_string())
    })
}
