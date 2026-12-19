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

#[cfg(test)]
mod tests {
    use super::invalid_names;
    use bald_args_macho::MachoArgs;

    #[test]
    fn invalid_renames_follow_section_then_segment_and_destination_then_source_order() {
        for mask in 0..64 {
            check_diagnostic_order(std::array::from_fn(|i| mask & (1 << i) != 0));
        }
    }

    fn check_diagnostic_order(invalid: [bool; 6]) {
        let names = ["!0", "!1", "!2", "!3", "!4", "!5"];
        let name = |i: usize| if invalid[i] { names[i] } else { ".$_" };
        let mut args = MachoArgs::default();
        args.section_renames.push([name(0).into(), name(1).into(), name(2).into(), name(3).into()]);
        args.segment_renames.push((name(4).into(), name(5).into()));
        let mut actual = invalid_names(&args);
        for i in [2, 3, 0, 1, 5, 4] {
            if invalid[i] {
                assert_eq!(actual.next(), Some(names[i]));
            }
        }
        assert_eq!(actual.next(), None);
    }
}
