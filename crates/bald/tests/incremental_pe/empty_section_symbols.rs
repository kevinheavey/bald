//! Names an object defines in an empty section, in the COFF symbol table of
//! a patched GNU-style image.

use bald_test_support_base::bald_executable;
use bald_test_support_drivers::command_in;
use bald_test_support_pe::pe::{P, run, stderr};

const TRIPLE: &str = "x86_64-w64-windows-gnu";

/// Each name's address, less the ones the sections' bounds give.
fn symbols(t: &P, image: &str) -> Vec<(String, u64)> {
    run(command_in("llvm-nm", t.path("")).arg(image))
        .lines()
        .filter_map(|line| {
            let [address, _, name] = line.split_whitespace().collect::<Vec<_>>()[..] else { return None };
            Some((name.to_owned(), u64::from_str_radix(address, 16).unwrap()))
        })
        .filter(|(name, _)| ["edge", "next", "entry"].contains(&name.as_str()))
        .collect()
}

#[test]
fn a_name_in_an_empty_section_follows_the_data_it_gains() {
    let Some(t) = P::with_extra_tools(&["llvm-nm"]) else { return };
    let entry = t.assemble("entry.s", TRIPLE, ".text\n.globl entry\nentry: ret\n");
    let next = t.assemble("next.s", TRIPLE, ".data\n.globl next\nnext: .quad 0x1111111111111111\n");
    let empty = ".data\n.globl edge\nedge:\n";
    let held = ".data\n.globl edge\nedge: .quad 0x2222222222222222\n";
    let unnamed = ".data\n.quad 0x2222222222222222\n";
    for flavor in ["ld.bfd", "ld.lld"] {
        let cache = t.path(&format!("cache-{flavor}"));
        for (step, source) in [empty, held, empty, unnamed, empty, held].into_iter().enumerate() {
            let edited = t.assemble("edited.s", TRIPLE, source);
            let link = |image: &str, cache: &std::path::Path| {
                let output = command_in(bald_executable(), t.path(""))
                    .args(["-flavor", flavor, "--no-fork", "--stats", "--incremental", "-m", "i386pep"])
                    .args(["-e", "entry", "-o", image])
                    .args([&entry, &edited, &next])
                    .env("BALD_CACHE", cache)
                    .output()
                    .unwrap();
                assert!(output.status.success(), "{}", stderr(&output));
                stderr(&output)
            };
            let log = link("warm.exe", &cache);
            assert!(step != 1 || log.contains("patch-link"), "{flavor}: {log}");
            let warm = symbols(&t, "warm.exe");
            let names = |list: &[(String, u64)]| list.iter().map(|(name, _)| name.clone()).collect::<Vec<_>>();
            link("fresh.exe", "0".as_ref());
            assert_eq!(names(&warm), names(&symbols(&t, "fresh.exe")), "{flavor} {step}");
            let quad = |name: &str| {
                let address = warm.iter().find(|(n, _)| n == name).unwrap().1;
                bald_test_support_pe::pe::read_at_rva(&t.path("warm.exe"), address - 0x1_4000_0000, 8)
            };
            assert_eq!(quad("next"), [0x11; 8], "{flavor} {step}");
            if source == held {
                assert_eq!(quad("edge"), [0x22; 8], "{flavor} {step}");
            }
        }
    }
}
