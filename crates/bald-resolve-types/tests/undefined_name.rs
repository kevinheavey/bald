use bald_elf_types::STT_NOTYPE;
use bald_resolve_types::{Definition, Global, LostCopy, RANK_UNDEF, UniqueState};

#[test]
fn undefined_globals_borrow_the_complete_byte_string() {
    let long = vec![0x80; 65537];
    let names = [b"".as_slice(), b"\xffentry", b"\xffentry@v1", long.as_slice()];
    let globals: Vec<_> = names.iter().map(|name| Global::undefined(name)).collect();
    for (global, name) in globals.into_iter().zip(names) {
        assert_eq!(global.name(), name);
        assert!(std::ptr::eq(global.name(), name));
        assert!(matches!(global.def, Definition::WeakUndef));
        assert!(global.strong_ref().is_none());
        assert_eq!(global.rank, RANK_UNDEF);
        assert_eq!(global.undef_type, STT_NOTYPE);
        assert_eq!(global.visibility, 0);
        assert_eq!(global.tls, 0);
        assert!(matches!(global.lost_copy, LostCopy::None));
        assert!(!global.version_alias);
        assert!(!global.variant_cc);
        assert!(global.unique == UniqueState::NONE);
    }
}
