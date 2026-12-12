#![cfg(target_os = "linux")]
//! `-z nocopyreloc` refusing a link names the symbol that would have needed
//! the COPY relocation, as GNU ld and lld name the one their unsatisfiable
//! relocation is against.

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_drivers::{command_in, uncached_in};

#[test]
fn nocopyreloc_names_the_symbol() {
    let dir = std::env::temp_dir().join(format!("bald-nocopyreloc-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("l.s"),
        ".globl shared_datum\n.data\nshared_datum: .long 1\n.size shared_datum,4\n.type shared_datum,@object\n",
    )
    .unwrap();
    std::fs::write(dir.join("m.s"), ".globl _start\n_start: movl shared_datum(%rip), %eax\nret\n").unwrap();
    for name in ["l", "m"] {
        let status = command_in("as", &dir).args([&format!("{name}.s"), "-o", &format!("{name}.o")]).status().unwrap();
        assert!(status.success());
    }
    for personality in ["ld.bfd", "ld.lld"] {
        let link = |args: &[&str]| {
            uncached_in(bald_bfd_executable(), &dir).args(["-flavor", personality]).args(args).output().unwrap()
        };
        assert!(link(&["-shared", "l.o", "-o", "libl.so"]).status.success());
        let out = link(&["m.o", "./libl.so", "-z", "nocopyreloc", "-o", "out"]);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && stderr.contains("`shared_datum`"), "{personality}: {stderr}");
    }
}
