#![cfg(target_os = "linux")]
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::{CheckedCommand, command_in, uncached_in};

/// A low part without R_RISCV_RELAX keeps the whole group, including
/// earlier marked accesses sharing its high part, even at gp - 2048.
#[test]
fn gp_relaxation_requires_every_low_to_opt_in() {
    let Some(t) =
        TestDir::requiring(&["riscv64-linux-gnu-as", "riscv64-linux-gnu-objdump"], "riscv64 binutils missing")
    else {
        return;
    };
    let dir = t.dir.path();
    std::fs::write(
        t.path("gp.ld"),
        "SECTIONS { . = 0x10000; .text : { *(.text) } . = 0x20000;
         .sdata : { __global_pointer$ = . + 2048; *(.data) *(.sdata) } .sbss : { *(.sbss) } }",
    )
    .unwrap();
    // Exercise the linear scan and the index used above eight relocations.
    for extra in [0, 2] {
        for option in ["relax", "norelax"] {
            let source = format!(
                r#".global _start
_start:
.option norelax
lla gp,__global_pointer$
.option relax
1: auipc t0,%pcrel_hi(x)
sb a1,%pcrel_lo(1b)(t0)
.option {option}
lbu a0,%pcrel_lo(1b)(t0)
ret
.option relax
.rept {extra}
call _start
.endr
.section .sdata,"aw"
x: .byte 1
.section .sbss,"aw",@nobits
.space 4096
"#
            );
            std::fs::write(t.path("a.s"), source).unwrap();
            command_in("riscv64-linux-gnu-as", dir)
                .args(["-march=rv64i", "-mabi=lp64", "a.s", "-o", "a.o"])
                .checked_output();
            uncached_in(bald_bfd_executable(), dir)
                .args(["--flavor", "ld.bfd", "-T", "gp.ld", "a.o", "-o", "out"])
                .checked_output();
            let dump = command_in("riscv64-linux-gnu-objdump", dir).args(["-d", "out"]).checked_output();
            let text = String::from_utf8_lossy(&dump.stdout);
            if option == "relax" {
                assert_eq!(text.matches("-2048(gp)").count(), 2, "{text}");
            } else {
                assert!(text.contains("auipc\tt0"), "{text}");
                assert_eq!(text.matches("(t0)").count(), 2, "{text}");
            }
        }
    }
}
