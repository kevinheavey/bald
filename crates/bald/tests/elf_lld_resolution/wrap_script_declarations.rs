#![cfg(target_os = "linux")]
//! LLD declares a script's symbols under their own spelling before `--wrap`
//! redirects names, then assigns them through the redirected names. So a
//! PROVIDE of an undefined name a regular object uses is unconditional even
//! after another assignment defined the redirected symbol, and a declared
//! `foo` is an absolute 0 that `__real_foo` reaches unless `__real_foo` is
//! assigned. bald decided each PROVIDE only through the redirected name and
//! added the absolute `foo` only when no object defined it, for any
//! assignment to `__wrap_foo`. Exit codes below are what LLD 23 links.
use bald_test_support_base::elf_core::{TestDir, run};

/// `x()`, plus 10 times `__real_x()` or 100 when `__real_x` is address 0.
const MAIN: &str = ".text\n.globl _start\n_start:\n  call x\n  mov %eax, %edi\n\
     mov $__real_x, %rcx\n  test %rcx, %rcx\n  jnz 1f\n  add $100, %edi\n  jmp 2f\n\
     1:\n  push %rdi\n  call *%rcx\n  pop %rdi\n  imul $10, %eax\n  add %eax, %edi\n\
     2:\n  mov $60, %eax\n  syscall\n.data\n.quad __wrap_x\n.section .note.GNU-stack,\"\",@progbits\n";

const TARGETS: &str = ".text\n.globl fx, fr, fw\nfx: mov $2, %eax\n  ret\nfr: mov $3, %eax\n  ret\n\
     fw: mov $4, %eax\n  ret\n.section .note.GNU-stack,\"\",@progbits\n";

#[test]
fn lld_declares_script_symbols_under_their_own_spelling_before_wrapping() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.add_source("main.s", MAIN);
    let targets = t.obj("targets.s", TARGETS, &[]);
    let x = t.obj("x.s", ".text\n.globl x\nx: mov $1, %eax\n  ret\n.section .note.GNU-stack,\"\",@progbits\n", &[]);
    let wrapper = t.obj(
        "wrapper.s",
        ".text\n.globl __wrap_x\n__wrap_x: mov $5, %eax\n  ret\n.section .note.GNU-stack,\"\",@progbits\n",
        &[],
    );
    let (targets, x, wrapper) = (targets.to_str().unwrap(), x.to_str().unwrap(), wrapper.to_str().unwrap());
    let cases: &[(&str, &[&str], i32)] = &[
        // The PROVIDE was declared first; the absolute `x` answers `__real_x`.
        ("x = fx; PROVIDE(__wrap_x = fw);", &[x], 104),
        ("x = fx;", &[x, wrapper], 102),
        // `__real_x` is used and undefined, so its PROVIDE replaces `x`.
        ("PROVIDE(__real_x = fr);", &[x, wrapper], 35),
        ("__wrap_x = fw; PROVIDE(__real_x = fr);", &[], 34),
        // `x` is used and undefined, so its PROVIDE replaces the wrapper.
        ("PROVIDE(x = fx);", &[wrapper], 102),
        // Declined: `x` has a definition, and the declared wrapper answers.
        ("PROVIDE(x = fx); PROVIDE(__wrap_x = fw);", &[x], 14),
    ];
    for &(script, inputs, code) in cases {
        let path = t.write("wrap.ld", script);
        let mut args = vec!["-flavor", "ld.lld", "-static", "--wrap=x", targets, "-T", path.to_str().unwrap()];
        args.extend_from_slice(inputs);
        let exe = t.link_ok(&args);
        assert_eq!(run(&exe).status.code(), Some(code), "{script} {inputs:?}");
    }
    // Assigning only `__wrap_x` declares no `x` for `__real_x` to reach.
    let path = t.write("wrap.ld", "__wrap_x = fw;");
    let (_, output) = t.link(&["-flavor", "ld.lld", "-static", "--wrap=x", targets, "-T", path.to_str().unwrap()]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success() && stderr.contains("undefined symbol: x"), "{stderr}");
}
