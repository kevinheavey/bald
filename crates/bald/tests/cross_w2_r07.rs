use bald_test_support_base::bald_executable;
use bald_test_support_base::elf_tools::{available, read_at_va, readelf};
use bald_test_support_drivers::uncached;
use bald_test_support_incremental::assemble;

#[test]
fn hidden_weak_pie_pairs() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path();
    let asm = |src: &str| assemble(path, "riscv64-linux-gnu", "weak", src);
    if !available("clang") || !available(readelf()) || !asm(".text\nret\n").status.success() {
        eprintln!("skipping: need RISC-V clang and readelf");
        return;
    }
    let image = path.join("pie");
    let link = |op: &str, flavor: &str, pc: u64| {
        let out = asm(&format!(".option norvc\n.weak w\n.hidden w\n.globl _start\n_start:\n{op}\n"));
        assert!(out.status.success(), "{out:?}");
        uncached(bald_executable())
            .args(["--flavor", flavor, "--no-fork", "-pie", "--no-relax", &format!("-Ttext={pc:#x}")])
            .arg(path.join("weak.o"))
            .arg("-o")
            .arg(&image)
            .output()
            .unwrap()
    };
    // Model loading the PIE away from its link address.
    let bias = 0x40_0000_0000_i64;
    let target = |pc| {
        let code = read_at_va(&image, pc, 8);
        let hi = u32::from_le_bytes(code[..4].try_into().unwrap());
        let lo = u32::from_le_bytes(code[4..].try_into().unwrap());
        let base = if lo >> 15 & 31 == 0 {
            0
        } else {
            let place = if hi & 127 == 0x17 { bias + pc as i64 } else { 0 };
            place + i64::from((hi & 0xffff_f000) as i32)
        };
        base + i64::from(lo as i32 >> 20)
    };
    for flavor in ["ld.bfd", "ld.lld"] {
        for a in [-2147485696_i64, 2147481599] {
            let out = link(&format!("lla a0, w{a:+}"), flavor, 0x10000);
            assert!(out.status.success(), "{out:?}");
            assert_eq!(target(0x10000), a);
        }
        for a in [-2147485697_i64, 2147481600] {
            let out = link(&format!("lla a0, w{a:+}"), flavor, 0x10000);
            assert!(
                !out.status.success() && String::from_utf8_lossy(&out.stderr).contains("range"),
                "{flavor} {a}: {out:?}"
            );
        }
        for pc in [0x10000, 0x90000000] {
            for a in [-2050, -2048, 0, 4, 2046, 2048] {
                let op = format!(".reloc ., R_RISCV_CALL_PLT, w{a:+}\nauipc ra,0\njalr ra");
                let out = link(&op, flavor, pc);
                assert!(out.status.success(), "{out:?}");
                let base = if flavor == "ld.lld" { bias + pc as i64 } else { 0 };
                assert_eq!(target(pc), base + a, "{flavor} {pc:#x} {a}");
            }
        }
    }
}
