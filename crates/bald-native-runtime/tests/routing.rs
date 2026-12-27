use bald_elf_types::Arch;
use bald_input_format::ElfHints;

#[test]
fn serial_startup_is_limited_to_small_static_executables() {
    let eligible = |argv: &[&str], arch, single_object_bytes| {
        let args = bald_test_support_par::par(|par| bald_args::parse(par, argv.iter().copied()))
            .unwrap()
            .continue_value()
            .unwrap();
        bald_native_route::small_static_object(&args, None, ElfHints { arch, dense: false, single_object_bytes })
    };
    let x86 = Some(Arch::X86_64);
    let limit = 64 * 1024;
    let exe = ["-static", "start.o"];
    assert_eq!(eligible(&exe, x86, Some(limit)), cfg!(all(target_os = "linux", target_arch = "x86_64")));
    assert!(!eligible(&exe, x86, Some(limit + 1)));
    assert!(!eligible(&exe, x86, None));
    assert!(!eligible(&exe, Some(Arch::Riscv64), Some(1024)));
    assert!(!eligible(&["start.o"], x86, Some(1024)));
    assert!(!eligible(&["-static", "-r", "start.o"], x86, Some(1024)));
    assert!(!eligible(&["-static", "-shared", "start.o"], x86, Some(1024)));
}
