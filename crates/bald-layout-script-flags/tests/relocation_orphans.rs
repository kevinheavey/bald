use bald_elf_types::{SHT_PROGBITS, SHT_RELA};
use bald_layout_script_flags::placement::find;

const CODE: u32 = 1 << 4;

#[test]
fn relocation_orphan_follows_later_code_after_an_earlier_readonly_output() {
    let readonly_contents = 0b1111;
    let statement = |entry| Some((readonly_contents | if entry == 1 { CODE } else { 0 }, Some(SHT_PROGBITS)));
    let place = |sh_type| find(&[0, 1], &statement, readonly_contents, sh_type, false);
    assert_eq!(place(SHT_RELA), Some(1));
    assert_eq!(place(SHT_PROGBITS), Some(0));
}
