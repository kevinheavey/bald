//! Optional-header aggregates for unusual COFF section flags, against
//! lld-link 23.1.1.

mod support;

use bald_pe_write_plan::OutSec;
use support::{section, section_sizes};

/// `(SizeOfCode, SizeOfInitializedData)` of an lld-link image of `sections`
/// (the first one is `.text`).
fn code_and_initialized_sizes(sections: &[OutSec]) -> (u32, u32) {
    let [code, initialized, _] = section_sizes(false, sections, 0x400 + 0x200 * sections.len());
    (code, initialized)
}

/// LLD's `getSizeOfInitializedData` sums the raw size of every section
/// flagged `IMAGE_SCN_CNT_INITIALIZED_DATA`, code or not, and nothing else;
/// `SizeOfCode` is `.text`'s raw size.
#[test]
fn a34_coffin_03_lld_initialized_data_size_follows_the_section_flag() {
    let text_init = section(b".text", 0x6050_0060, 0x1000, 1, 0x400, true);
    assert_eq!(code_and_initialized_sizes(&[text_init]), (0x200, 0x200));
    let text = || section(b".text", 0x6050_0020, 0x1000, 1, 0x400, true);
    let other_code = section(b".foo", 0x6050_0060, 0x2000, 1, 0x600, true);
    assert_eq!(code_and_initialized_sizes(&[text(), other_code]), (0x200, 0x200));
    let flagless = section(b".foo", 0, 0x2000, 8, 0x600, true);
    assert_eq!(code_and_initialized_sizes(&[text(), flagless]), (0x200, 0));
}
