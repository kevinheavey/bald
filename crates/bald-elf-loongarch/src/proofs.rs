#[kani::proof]
fn page_delta_and_signed_low_bits_reconstruct_target() {
    let (pc, target): (u64, u64) = kani::any();
    let field = super::hi20(target, pc);
    assert!(field < 1 << 20);
    let low = ((target as i64) << 52) >> 52;
    let base = pc & !4095;
    let delta = ((field << 12) as i32) as i64;
    let result = base.wrapping_add_signed(delta).wrapping_add_signed(low);
    assert_eq!(result as u32, target as u32);
    if i32::try_from(target.wrapping_sub(base).wrapping_add_signed(-low) as i64).is_ok() {
        assert_eq!(result, target);
    }
    kani::cover!(target & 4095 == 2048 && target < pc, "negative delta with low carry");
}
#[kani::proof]
#[kani::unwind(4)]
fn flags_require_consensus() {
    let flags: [u32; 3] = kani::any();
    let [a, b, c] = flags.map(|x| x & 7);
    let compatible = |x, y| x == 0 || y == 0 || x == y;
    let bits = flags[0] | flags[1] | flags[2];
    let valid = bits & !0x47 == 0 && compatible(a, b) && compatible(a, c) && compatible(b, c);
    for order in [flags, [flags[2], flags[1], flags[0]]] {
        let merged = super::merge_eflags(order);
        assert_eq!(merged.is_ok(), valid);
        if valid {
            assert_eq!(merged, Ok(bits));
        }
    }
    kani::cover!(valid && flags[0] == 0x40 && b != 0, "version and modifier from different inputs");
}
