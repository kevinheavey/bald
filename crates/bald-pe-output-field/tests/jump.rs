use bald_pe_output_field::{Failure, thunk::jump};

#[test]
fn jumps_reach_the_body_in_either_direction() {
    assert_eq!(jump(false, 0x100, 0x108), Ok(([0xe9, 3, 0, 0, 0], 5)));
    assert_eq!(jump(false, 0x108, 0x100), Ok(([0xe9, 0xf3, 0xff, 0xff, 0xff], 5)));
    assert_eq!(jump(true, 0x100, 0x108), Ok(([2, 0, 0, 0x14, 0], 4)));
    assert_eq!(jump(true, 0x108, 0x100), Ok(([0xfe, 0xff, 0xff, 0x17, 0], 4)));
    assert_eq!(jump(true, 0x100, 0x10a), Err(Failure::Misaligned(10)));
    assert_eq!(jump(false, 0, 1 << 32), Err(Failure::Overflow((1 << 32) - 5)));
}
