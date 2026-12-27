#![cfg(target_os = "linux")]
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::{CheckedCommand, command_in, uncached_in};

/// The store and load share one LUI even though the load names a weak alias.
#[test]
fn absolute_gp_relaxation_keeps_alias_consumers_with_their_producer() {
    let Some(t) =
        TestDir::requiring(&["riscv64-linux-gnu-as", "riscv64-linux-gnu-objdump"], "riscv64 binutils missing")
    else {
        return;
    };
    let dir = t.dir.path();
    for (option, offset) in [("relax", 0), ("norelax", 0), ("relax", 4)] {
        let source = format!(
            r#".globl _start
_start:
.option norelax
lla gp,__global_pointer$
.option relax
lui t0,%hi(x)
sb a1,%lo(x)(t0)
.option {option}
lbu a0,%lo(y-{offset})(t0)
ret
.section .sdata,"aw"
.space 32
.globl x
x: .byte 9
.weak y
.set y,x+{offset}
"#
        );
        std::fs::write(t.path("a.s"), source).unwrap();
        command_in("riscv64-linux-gnu-as", dir)
            .args(["-march=rv64i", "-mabi=lp64", "a.s", "-o", "a.o"])
            .checked_output();
        for flavor in ["ld.bfd", "ld.lld"] {
            uncached_in(bald_bfd_executable(), dir)
                .args(["--flavor", flavor, "--relax-gp", "a.o", "-o", "out"])
                .checked_output();
            let dump = command_in("riscv64-linux-gnu-objdump", dir).args(["-d", "out"]).checked_output();
            let text = String::from_utf8_lossy(&dump.stdout);
            if offset != 0 {
                // The same target expressed through a different base still needs its LUI.
                assert!(text.contains("lui\tt0") && text.contains("(t0)"), "{flavor}: {text}");
                continue;
            }
            assert_eq!(text.contains("lui\tt0"), option == "norelax", "{flavor}: {text}");
            let base = if option == "relax" { "(gp)" } else { "(t0)" };
            assert_eq!(text.matches(base).count(), 2, "{flavor}: {text}");
        }
    }
}
