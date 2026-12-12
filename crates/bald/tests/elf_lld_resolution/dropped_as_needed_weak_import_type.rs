#![cfg(target_os = "linux")]
//! LLD 23 binds a weak reference to a shared library's definition even when
//! `--as-needed` then drops that library: the `.dynsym` entry stays
//! undefined but keeps the definition's type (`__cxa_finalize` is a weak
//! FUNC import in every gcc `-shared` link against an unneeded libc).

use bald_test_support_base::bald_executable;
use bald_test_support_drivers::{CheckedCommand, command_in, uncached_in};

#[test]
fn lld_dropped_as_needed_weak_import_keeps_its_type() {
    let dir = std::env::temp_dir().join(format!("bald-lld-dropped-weak-type-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let assemble = |name: &str, source: &str| {
        std::fs::write(dir.join(format!("{name}.s")), source).unwrap();
        let status = command_in("as", &dir).args([&format!("{name}.s"), "-o", &format!("{name}.o")]).status().unwrap();
        assert!(status.success());
    };
    assemble("l", ".globl f, d\n.type f,@function\n.type d,@object\nf: ret\n.data\nd: .long 0\n.size d,4\n");
    assemble("a", ".weak f, d\n.globl g\ng: call f@PLT\nmovq d@GOTPCREL(%rip), %rax\nret\n");
    let link = |args: &[&str]| {
        uncached_in(bald_executable(), &dir).args(["-flavor", "ld.lld"]).args(args).checked_output();
    };
    link(&["-shared", "l.o", "-o", "libl.so"]);
    for (output, kind) in [("out.so", "-shared"), ("out", "--no-pie")] {
        link(&[kind, "-e", "g", "a.o", "--as-needed", "./libl.so", "-o", output]);
        let readelf = command_in("readelf", &dir).args(["--dyn-syms", "-W", output]).output().unwrap();
        let text = String::from_utf8(readelf.stdout).unwrap();
        let entry =
            |name: &str| text.lines().find(|line| line.ends_with(&format!(" {name}"))).expect(&text).to_string();
        assert!(entry("f").contains("FUNC    WEAK"), "{kind}: {text}");
        assert!(entry("d").contains("OBJECT  WEAK"), "{kind}: {text}");
        let dynamic = command_in("readelf", &dir).args(["-d", output]).output().unwrap();
        assert!(!String::from_utf8_lossy(&dynamic.stdout).contains("libl.so"), "{kind}");
    }
}
