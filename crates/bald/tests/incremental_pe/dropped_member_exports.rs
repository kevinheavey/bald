//! An archive member that stops defining a name a DLL exporting every
//! symbol exported: the image must stop exporting it too.

use bald_test_support_base::bald_executable;
use bald_test_support_drivers::command_in;
use bald_test_support_pe::pe::{P, readobj, run, stderr};

const TRIPLE: &str = "x86_64-w64-windows-gnu";

#[test]
fn a_member_dropping_a_name_drops_its_export() {
    let Some(t) = P::with_extra_tools(&["llvm-ar"]) else { return };
    let entry = t.assemble("entry.s", TRIPLE, ".text\n.globl entry\nentry: call kept\nret\n");
    let both = ".text\n.globl kept\nkept: ret\n.globl dropped\ndropped: nop\nret\n";
    let one = ".text\n.globl kept\nkept: ret\n";
    let other = ".text\n.globl kept\nkept: nop\nret\n";
    for flavor in ["ld.bfd", "ld.lld"] {
        let cache = t.path(&format!("cache-{flavor}"));
        for source in [both, one, other] {
            let member = t.assemble("member.s", TRIPLE, source);
            let _ = std::fs::remove_file(t.path("m.a"));
            run(command_in("llvm-ar", t.path("")).args(["rcs", "m.a"]).arg(member));
            let exports = ["warm.dll", "fresh.dll"].map(|image| {
                let output = command_in(bald_executable(), t.path(""))
                    .args(["-flavor", flavor, "--no-fork", "--incremental", "-m", "i386pep", "-shared"])
                    .args(["-e", "entry", "-o", image])
                    .arg(&entry)
                    .arg("m.a")
                    .env("BALD_CACHE", if image == "warm.dll" { cache.as_os_str() } else { "0".as_ref() })
                    .output()
                    .unwrap();
                assert!(output.status.success(), "{}", stderr(&output));
                let report = readobj(&["--coff-exports"], &t.path(image));
                report.lines().filter(|line| line.contains("Name:")).map(str::to_owned).collect::<Vec<_>>()
            });
            assert_eq!(exports[0], exports[1], "{flavor}");
        }
    }
}
