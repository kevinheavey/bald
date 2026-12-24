#![cfg(target_os = "linux")]
//! GNU ld reports every reference that only a dropped `--as-needed` library
//! listed before its referrers could satisfy, not just the first.

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_drivers::{command_in, scratch_dir, uncached_in};

#[test]
fn gnu_dropped_as_needed_undefined_lists_every_symbol() {
    let dir = scratch_dir();
    let assemble = |name: &str, source: &str| {
        std::fs::write(dir.join(format!("{name}.s")), source).unwrap();
        let status = command_in("as", &dir).args([&format!("{name}.s"), "-o", &format!("{name}.o")]).status().unwrap();
        assert!(status.success());
    };
    assemble(
        "lib",
        ".globl lx, z\n.type lx,@function\n.type z,@function\nlx: ret\nz: ret\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    // Repeated references interleave, also with those of a second object.
    assemble(
        "a",
        ".globl _start\n_start:\n.rept 4\ncall z@PLT\ncall lx@PLT\n.endr\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    assemble("b", ".globl f\nf:\n.rept 4\ncall lx@PLT\n.endr\n.section .note.GNU-stack,\"\",@progbits\n");
    assemble("m", ".globl _start\n_start: call lx@PLT\ncall z@PLT\n.section .note.GNU-stack,\"\",@progbits\n");
    let link = |args: &[&str]| {
        uncached_in(bald_bfd_executable(), &dir).args(["-flavor", "ld.bfd"]).args(args).output().unwrap()
    };
    assert!(link(&["-shared", "lib.o", "-o", "lib.so"]).status.success());
    let out = link(&["--as-needed", "./lib.so", "m.o", "-o", "out"]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "{stderr}");
    assert!(stderr.contains("`lx'") && stderr.contains("`z'"), "{stderr}");
    let out = link(&["--as-needed", "./lib.so", "m.o", "--warn-unresolved-symbols", "-o", "out"]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("`lx'") && stderr.contains("`z'"), "{stderr}");
    let out = link(&["--as-needed", "./lib.so", "a.o", "b.o", "-o", "out"]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let names: Vec<_> = stderr.split('`').skip(1).filter_map(|rest| rest.split('\'').next()).collect();
    assert_eq!(names, ["_start", "z", "lx", "z", "lx", "z", "lx", "z", "lx", "f", "lx", "lx"], "{stderr}");
    assert!(stderr.contains("more undefined references to `lx' follow"), "{stderr}");
}
