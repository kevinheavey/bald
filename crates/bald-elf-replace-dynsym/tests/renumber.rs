use bald_elf_replace_dynsym::{GONE, renumbered};

#[test]
fn a_relocation_follows_its_symbol_or_fails_with_it() {
    let index = [0, 1, 4, GONE, 2];
    assert_eq!(renumbered(&index, 1), Ok(1));
    assert_eq!(renumbered(&index, 2), Ok(4));
    assert!(renumbered(&index, 3).is_err());
    assert!(renumbered(&index, 9).is_err());
}
