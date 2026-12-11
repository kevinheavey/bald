use bald_args_macho::MachoArgs;

pub(super) fn forbidden(byte: u8) -> bool {
    byte.is_ascii_punctuation() && !matches!(byte, b'.' | b'$' | b'_')
}

/// ld64 checks section renames first, with destinations preceding sources
/// within each mapping. Keep this traversal out of the linker's layout loops.
pub(super) fn invalid_names(args: &MachoArgs) -> impl Iterator<Item = &str> {
    let sections = args
        .section_renames
        .iter()
        .flat_map(|[from_seg, from_sect, to_seg, to_sect]| [to_seg, to_sect, from_seg, from_sect]);
    let segments = args.segment_renames.iter().flat_map(|(from, to)| [to, from]);
    sections.chain(segments).map(String::as_str).filter(|name| name.bytes().any(forbidden))
}
