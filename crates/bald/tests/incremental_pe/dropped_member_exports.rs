//! A DLL exporting every symbol stops exporting a name when the archive
//! member defining it drops the name, or when nothing loads the member.

use bald_test_support_base::bald_executable;
use bald_test_support_drivers::command_in;
use bald_test_support_pe::pe::{P, pe_section_bytes, readobj, run, stderr};
use std::path::Path;

const TRIPLE: &str = "x86_64-w64-windows-gnu";

/// Link the DLL `image`, relinking from `cache` if it is `warm.dll`.
fn link(t: &P, flavor: &str, image: &str, inputs: &[&Path], cache: &Path) {
    let output = command_in(bald_executable(), t.path(""))
        .args(["-flavor", flavor, "--no-fork", "--incremental", "-m", "i386pep", "-shared"])
        .args(["-e", "entry", "-o", image])
        .args(inputs)
        .env("BALD_CACHE", if image == "warm.dll" { cache.as_os_str() } else { "0".as_ref() })
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", stderr(&output));
}

fn exported(t: &P, image: &str) -> Vec<String> {
    let report = readobj(&["--coff-exports"], &t.path(image));
    report.lines().filter(|line| line.contains("Name:")).map(str::to_owned).collect()
}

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
                link(&t, flavor, image, &[&entry, &t.path("m.a")], &cache);
                exported(&t, image)
            });
            assert_eq!(exports[0], exports[1], "{flavor}");
        }
    }
}

/// The edit takes the last use that loads the member: a full link neither
/// exports its names nor binds a weak reference to them.
#[test]
fn a_member_no_longer_loaded_drops_its_exports() {
    let Some(t) = P::with_extra_tools(&["llvm-ar"]) else { return };
    let entry = t.assemble("entry.s", TRIPLE, ".text\n.globl entry\nentry: ret\n");
    let member = t.assemble("member.s", TRIPLE, ".data\n.globl loads, maybe\nloads: .long 1\nmaybe: .long 2\n");
    run(command_in("llvm-ar", t.path("")).args(["rcs", "m.a"]).arg(member));
    for flavor in ["ld.bfd", "ld.lld"] {
        let cache = t.path(&format!("cache-{flavor}"));
        for used in ["loads", "0"] {
            let source = format!(".section .ptr,\"dr\"\n.weak maybe\n.quad maybe\n.data\n.quad {used}\n");
            let user = t.assemble("user.s", TRIPLE, &source);
            for image in ["warm.dll", "fresh.dll"] {
                link(&t, flavor, image, &[&entry, &user, &t.path("m.a")], &cache);
                let loaded = used == "loads";
                let names = exported(&t, image);
                assert_eq!(names.iter().any(|name| name.ends_with(" loads")), loaded, "{flavor} {image} {names:?}");
                let pointer = &pe_section_bytes(&t.path(image), b".ptr")[..8];
                assert_eq!(pointer != [0; 8], loaded, "{flavor} {image} {pointer:?}");
            }
        }
    }
}
