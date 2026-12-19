use bald_elf_string_table::c_str;

#[test]
fn dso_strings_preserve_offsets_empty_names_and_unterminated_tails() {
    for table in [&b"\0name\0\xfftail\0"[..], &b"unterminated"[..], &b""[..]] {
        for offset in (0..=table.len() as u64).chain([u64::MAX]) {
            let expected = usize::try_from(offset)
                .ok()
                .and_then(|offset| table.get(offset..))
                .filter(|rest| !rest.is_empty())
                .map(|rest| &rest[..rest.iter().position(|&byte| byte == 0).unwrap_or(rest.len())]);
            assert_eq!(c_str(table, offset), expected);
        }
    }
}
