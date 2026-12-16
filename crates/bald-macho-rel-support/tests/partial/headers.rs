#[test]
fn table_free_headers_preserve_attributes_and_unrelated_kinds() {
    let mut section = OutSect {
        segname: "__DATA".into(),
        sectname: "__pointers".into(),
        flags: 0,
        align_pow2: 2,
        size: 0,
        addr: 0,
        offset: 0,
        zerofill: false,
        bytes: Vec::new(),
        relocs: Vec::new(),
    };
    for kind in 0..=255 {
        // The four indirect section kinds in mach-o/loader.h.
        let expected = if matches!(kind, 6..=8 | 0x14) { 0 } else { kind };
        for attrs in [0, 0x8400_0300, 0xffff_ff00] {
            section.flags = attrs | kind;
            assert_eq!(section.table_free().flags(), attrs | expected);
        }
    }
}
