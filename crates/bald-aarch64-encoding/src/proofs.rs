#[kani::proof]
fn adr_replacement_preserves_opcode_and_sign() {
    let (word, a, b): (u32, i64, i64) = kani::any();
    let patch = super::patch_adr(word, b);
    assert_eq!(super::patch_adr(super::patch_adr(word, a), b), patch);
    assert_eq!((word ^ patch) & 0x9f00_001f, 0);
    let low = b.rem_euclid(1 << 21);
    assert_eq!(super::adr_immediate(patch), if low >= 1 << 20 { low - (1 << 21) } else { low });
    kani::cover!(low == 1 << 20, "most negative immediate");
}

#[kani::proof]
#[kani::unwind(5)]
fn execute_only_thunk_reconstructs_address() {
    let (pc, target, pic): (u64, u64, bool) = kani::any();
    let words = super::thunk::xo_words(pc, target, pic);
    let mut value = 0u64;
    for i in 0..4 {
        let w = words[i];
        assert_eq!(w & 0xff80_001f, if i == 0 { 0xd2800010 } else { 0xf2800010 });
        let half = (w >> 21) & 3;
        assert_eq!(half as usize, i);
        value |= u64::from((w >> 5) & 65535) << (16 * half);
    }
    if pic {
        assert_eq!((words[4], words[5]), (0x10000011, 0x8b100230));
        value = value.wrapping_add(pc.wrapping_add(16));
    }
    let end = super::thunk::xo_size(pic) as usize / 4;
    assert_eq!(end, if pic { 7 } else { 5 });
    assert_eq!(words[end - 1], 0xd61f0200);
    assert_eq!(value, target);
    kani::cover!(pic && pc > u64::MAX - 16, "relative PC wraps");
}
