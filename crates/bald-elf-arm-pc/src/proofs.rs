use super::PcField;
#[kani::proof]
fn implicit_addend_round_trip() {
    let word: u32 = kani::any();
    let x: i32 = kani::any();
    let (field, mask, limit) = match kani::any::<u8>() {
        0 => {
            kani::assume(x >= -4 && x <= 1016 && x % 4 == 0);
            (PcField::ThumbPc8, 0xff00, 1016)
        }
        1 => (PcField::ArmLdr, 0xff7ff000, 4095),
        2 => (PcField::ArmLdrs, 0xff7ff0f0, 255),
        3 => (PcField::ThumbAdr, 0x8f00fb0f, 4095),
        4 => (PcField::ThumbLdr, 0xf000ff7f, 4095),
        _ => {
            let shift: u32 = kani::any();
            kani::assume(shift <= 12);
            kani::assume(x.unsigned_abs() == u32::from(kani::any::<u8>()) << (shift * 2));
            (PcField::ArmAlu, 0xff3ff000, u32::MAX)
        }
    };
    kani::assume(x.unsigned_abs() <= limit);
    let new = field.write(word, x as u32);
    assert_eq!(new & mask, word & mask);
    assert_eq!(field.read(new), i64::from(x));
    kani::cover!(field == PcField::ArmAlu && x == i32::MIN, "high bit magnitude");
}
#[kani::proof]
#[kani::unwind(6)]
fn groups_partition_the_magnitude() {
    let value: u32 = kani::any();
    let mut taken = 0;
    for i in 0..4 {
        let before = super::group_residual(i, value);
        let after = super::group_residual(i + 1, value);
        let part = before ^ after;
        assert_eq!(part & after, 0);
        assert_eq!(part & taken, 0);
        // The high group fits in a single even-positioned byte. The next
        // two-bit lane above it would exceed the magnitude.
        if before != 0 {
            let shift = (31 - before.leading_zeros()).saturating_sub(6) & !1;
            assert_eq!(part, before & (255 << shift));
        }
        taken |= part;
    }
    assert_eq!(taken, value);
    kani::cover!(super::group_residual(3, value) != 0, "four groups required");
}
