#[kani::proof]
#[kani::unwind(4)]
fn only_matching_abis_can_merge() {
    let rv32: bool = kani::any();
    let arch = if rv32 { super::Arch::Riscv32 } else { super::Arch::Riscv64 };
    let flags: [u32; 3] = kani::any();
    let [a, b, c] = flags;
    let same = (a & 0x2e) == (b & 0x2e) && (b & 0x2e) == (c & 0x2e);
    let valid = same && (!rv32 || a & 32 == 0);
    let got = super::combine(arch, flags).ok();
    assert_eq!(got, valid.then_some((a & !17) | ((a | b | c) & 17)));
    assert_eq!(super::merge_riscv_eflags(arch, []).ok(), Some(0));
    kani::cover!(valid && a & 17 == 0 && b & 17 == 1 && c & 17 == 16, "both capabilities contributed later");
}
