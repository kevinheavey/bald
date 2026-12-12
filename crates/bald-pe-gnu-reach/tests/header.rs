use bald_pe_gnu_reach::section_target;
use bald_pe_write_plan::RelocTarget;

#[test]
fn image_base_is_absolute_only_for_section_fields() {
    for rtype in [1, 2, 3, 6, 7, 10, 11] {
        let target = RelocTarget::image(0, None);
        let result = section_target(target, rtype, 0x400000);
        let section = matches!(rtype, 10 | 11);
        assert_eq!(result.absolute(), section);
        assert_eq!(result.rva, if section { 0x400000 } else { 0 });
    }
    let target = RelocTarget::absolute_value(42);
    assert_eq!(section_target(target, 11, 0x400000).rva, 42);
}
