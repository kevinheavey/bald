//! PowerPC (32-bit and 64-bit ELFv2) links, run under qemu.

use super::*;

/// Gold PR 26902: on ppc64le, a call needing a long branch stub to a local
/// entry point was sent 8 bytes into the stub, and the program crashed.
/// `main` reaches `local` across 33 MiB of padding and the program runs.
#[test]
fn pr_26902_ppc64le_long_branch_stub_is_entered_at_its_start() {
    let Some(f) = Fixture::new(&["powerpc64le-linux-gnu-gcc", "qemu-ppc64le-static"]) else { return };
    let gcc = "powerpc64le-linux-gnu-gcc";
    f.cc(gcc, "main.c", "void local(void);\nint main(void) { local(); return 0; }\n", &["-O0"]);
    f.cc(gcc, "large.s", "\t.abiversion 2\n\t.section \".text\"\n\t.p2align 2\nlarge:\n\t.space 0x2100000, 0\n", &[]);
    f.cc(
        gcc,
        "target.c",
        "#include <stdio.h>\nvoid local(void);\nint a_global;\n\
         void local(void) { printf(\"a_global %d\\n\", a_global); }\n",
        &["-O0"],
    );
    f.driver_link_ok(gcc, &["-o", "test", "main.o", "large.o", "target.o"]);
    let run = f.qemu("qemu-ppc64le-static", "/usr/powerpc64le-linux-gnu", "test");
    assert!(run.status.success(), "{:?}\n{}", run.status, stderr(&run));
    assert_eq!(stdout(&run), "a_global 0\n");
}

/// Gold PR 27140: on 32-bit PowerPC, making a long branch stub for a call
/// to a local symbol read 64-bit-only st_other data and segfaulted. A
/// `-pie` call to a local function 33 MiB away must link through a stub
/// and run.
#[test]
fn pr_27140_ppc32_long_branch_to_local_function() {
    let Some(f) = Fixture::new(&["powerpc-linux-gnu-gcc", "qemu-ppc-static"]) else { return };
    let gcc = "powerpc-linux-gnu-gcc";
    f.cc(
        gcc,
        "b.s",
        "\t.section .text\n\t.globl main\n\t.type main,@function\nmain:\n\tmflr 0\n\tstwu 1,-16(1)\n\
         \tstw 0,20(1)\n\tli 3,41\n\tbl far\n\taddi 3,3,-42\n\tlwz 0,20(1)\n\tmtlr 0\n\taddi 1,1,16\n\
         \tblr\n\t.size main,.-main\n\t.space 0x2100000, 0\n\
         \t.section .text.far,\"ax\",@progbits\n\t.type far,@function\nfar:\n\taddi 3,3,1\n\tblr\n\
         \t.size far,.-far\n",
        &[],
    );
    f.driver_link_ok(gcc, &["-pie", "b.o", "-o", "b"]);
    let run = f.qemu("qemu-ppc-static", "/usr/powerpc-linux-gnu", "b");
    assert!(run.status.success(), "{:?}\n{}", run.status, stderr(&run));
}

/// Gold PR 27625: on powerpc64, a direct call to `__tls_get_addr` without
/// the TLSGD/TLSLD marker relocation was rejected ("lacks marker reloc"),
/// which broke linking glibc. It is an ordinary call: the executable must
/// link, and the object's marked GD sequence must still work.
#[test]
fn pr_27625_ppc64_unmarked_tls_get_addr_call_links() {
    let Some(f) = Fixture::new(&["powerpc64le-linux-gnu-gcc", "qemu-ppc64le-static"]) else { return };
    let gcc = "powerpc64le-linux-gnu-gcc";
    f.cc(
        gcc,
        "m.c",
        "#include <stdio.h>\ntypedef struct { unsigned long mod, off; } tls_index;\n\
         extern void *__tls_get_addr(tls_index *);\n\
         extern __thread int v __attribute__((tls_model(\"global-dynamic\")));\n__thread int v = 42;\n\
         void *raw(tls_index *ti) { return __tls_get_addr(ti); }\nint *addr(void) { return &v; }\n\
         int main(void) {\n  void *(*volatile p)(tls_index *) = raw;\n  (void)p;\n  \
         printf(\"%d\\n\", *addr());\n  return 0;\n}\n",
        &["-O2", "-fPIC"],
    );
    let relocs = f.readelf(&["-r"], "m.o");
    assert!(relocs.contains("R_PPC64_TLSGD") && relocs.matches("__tls_get_addr").count() >= 2, "{relocs}");
    f.driver_link_ok(gcc, &["m.o", "-o", "m"]);
    let run = f.qemu("qemu-ppc64le-static", "/usr/powerpc64le-linux-gnu", "m");
    assert!(run.status.success(), "{:?}\n{}", run.status, stderr(&run));
    assert_eq!(stdout(&run), "42\n");
}
