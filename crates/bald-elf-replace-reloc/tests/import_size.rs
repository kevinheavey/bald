use bald_elf_replace_reloc::{Context, Target, apply};
use bald_elf_types::{R_X86_64_SIZE32, R_X86_64_SIZE64};

// A full link leaves an import's size to a dynamic SIZE relocation; the
// patch has none to give, so it must not write the bare addend.
#[test]
fn import_sizes_are_left_to_a_full_link() {
    let context = Context { thread_pointer: None, pie: true, shared: false, relax: true, lld: false };
    let import = Target { address: 0x1234, import: Some(3), ..Target::default() };
    let own = Target { address: 0x1234, size: 24, ..Target::default() };
    for kind in [R_X86_64_SIZE32, R_X86_64_SIZE64] {
        let mut field = [0xa5u8; 8];
        assert!(apply(&mut field, 0x4000, false, (kind, 0, 8), &import, &context).is_err());
        assert_eq!(field, [0xa5; 8]);
        let mut field = [0u8; 8];
        assert_eq!(apply(&mut field, 0x4000, false, (kind, 0, 8), &own, &context), Ok(None));
        assert_eq!(field[0], 32);
    }
}
