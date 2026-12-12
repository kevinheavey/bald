use bald_elf_types::Arch;
use std::ops::ControlFlow;

#[test]
fn implicit_cross_emulations_follow_explicit_byte_order() {
    for (program, option, expected) in [
        ("aarch64-linux-gnu-ld", "-EB", Arch::Aarch64Be),
        ("armeb-linux-gnueabi-ld", "-EL", Arch::Arm),
        ("arm-linux-gnueabihf-ld", "-EB", Arch::ArmBe),
        ("powerpc64-linux-gnu-ld", "-EL", Arch::Ppc64),
        ("riscv64-linux-gnu-ld", "-EB", Arch::Riscv64Be),
    ] {
        let ControlFlow::Continue(args) = crate::support::driver(program, [option, "input.o"]).unwrap() else {
            panic!("unexpected information request");
        };
        assert_eq!(args.elf.optimization.emulation, Some(expected));
    }
}
