use bald_x86_got_relax::evex_gottpoff_add;

#[test]
fn apx_ndd_needs_a_full_valid_rip_relative_add() {
    // {nf} addq %rax, foo@GOTTPOFF(%rip), %rbx
    let bytes = [0x62, 0xf4, 0xe4, 0x1c, 0x01, 0x05, 0, 0, 0, 0];
    assert_eq!(evex_gottpoff_add(&bytes, 6, -4), Some([0x62, 0xf4, 0xe4, 0x1c, 0x81, 0xc0]));
    for off in [0, 5, 7, u64::MAX] {
        assert_eq!(evex_gottpoff_add(&bytes, off, -4), None);
    }
    assert_eq!(evex_gottpoff_add(&bytes, 6, 0), None);
    // Map, index/base extensions, width, NDD, reserved bits, xor and
    // register-direct forms may not be rewritten as this instruction.
    for (i, value) in [
        (0, 0x61),
        (1, 0xf5),
        (1, 0xd4),
        (1, 0xfc),
        (2, 0x64),
        (2, 0xe0),
        (2, 0xe5),
        (3, 0x0c),
        (3, 0x1d),
        (4, 0x33),
        (5, 0xc5),
    ] {
        let mut other = bytes;
        other[i] = value;
        assert_eq!(evex_gottpoff_add(&other, 6, -4), None, "{other:x?}");
    }
}
