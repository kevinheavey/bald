mod support;

use support::{section, section_sizes};

fn uninitialized_size(gnu_ld: bool) -> u32 {
    let sections = [
        section(b".text", 0x6000_0020, 0x1000, 1, 0x400, true),
        section(b".zz", 0xC000_0080, 0x2000, 0x10, 0, false),
        section(b".bss", 0xC000_0080, 0x3000, 0x300, 0, false),
    ];
    let [_, _, uninitialized] = section_sizes(gnu_ld, &sections, 0x600);
    uninitialized
}

/// LLD's `writeHeader` never sets `SizeOfUninitializedData`; GNU ld counts
/// uninitialized sections.
#[test]
fn lld_leaves_size_of_uninitialized_data_zero() {
    assert_eq!(uninitialized_size(false), 0);
    assert_eq!(uninitialized_size(true), 0x600, "GNU ld sums the file-aligned virtual sizes");
}
