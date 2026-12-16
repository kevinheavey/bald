use bald_elf_replace_reloc::{Context, Target, apply};
use bald_elf_types::{R_X86_64_SIZE32, R_X86_64_SIZE64};

#[test]
fn size32_checks_the_drivers_range_before_writing() {
    let target = Target { size: 8, ..Target::default() };
    for lld in [false, true] {
        let context = Context { pie: false, shared: false, relax: true, lld, thread_pointer: None };
        for value in
            [i64::from(i32::MIN) - 1, i64::from(i32::MIN), -1, 0, 0x7fffffff, 0x80000000, 0xffffffff, 0x100000000]
        {
            let mut field = [0xab; 8];
            let apply_size =
                |field: &mut [u8], kind| apply(field, 0x4000, true, (kind, 0, value - 8), &target, &context);
            let result = apply_size(&mut field, R_X86_64_SIZE32);
            let fits = if lld { i32::try_from(value).is_ok() } else { u32::try_from(value).is_ok() };
            if fits {
                assert_eq!(result, Ok(None));
                assert_eq!(&field[..4], &value.to_le_bytes()[..4]);
                assert_eq!(&field[4..], &[0xab; 4]);
            } else {
                assert!(result.is_err());
                assert_eq!(field, [0xab; 8]);
            }
            assert_eq!(apply_size(&mut field, R_X86_64_SIZE64), Ok(None));
            assert_eq!(field, value.to_le_bytes());
        }
    }
}
