use bald_pe_gnu_reach::bind_unresolved;
use bald_pe_write_plan::RelocTarget;
use bald_pe_write_types::OutputSectionId;
#[test]
fn binding_missing_does_not_reinterpret_an_actual_u64_maximum() {
    let out = OutputSectionId::from_usize_unchecked(0);
    let mut real = RelocTarget::absolute_value(u64::MAX);
    assert!(!bind_unresolved(&mut real, (0x2000, out)));
    assert_eq!(real.rva, u64::MAX);
    real = RelocTarget::placeholder(u64::MAX);
    assert!(bind_unresolved(&mut real, (0x2000, out)));
    assert_eq!(real.rva, 0x2000);
    assert_eq!(real.out(), Some(out));
    assert!(!real.absolute() && !real.unresolved());
}
