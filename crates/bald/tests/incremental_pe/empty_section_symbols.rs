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

/// How often the image lists each name, checked against a fresh link after
/// each edit. Says how many of the links were patches.
fn listed_like_fresh(t: &P, flavor: &str, inputs: &[&str], edits: &[(&str, &str)], names: &[&str]) -> usize {
    let triple = if flavor == "lld-link" { "x86_64-pc-windows-msvc" } else { TRIPLE };
    let cache = t.path(&format!("cache-{flavor}"));
    let _ = std::fs::remove_dir_all(&cache);
    let mut patches = 0;
    for (step, (file, source)) in edits.iter().enumerate() {
        t.assemble(file, triple, source);
        if step + 1 < inputs.len() {
            continue;
        }
        let counts = ["warm.exe", "fresh.exe"].map(|image| {
            let mut command = command_in(bald_executable(), t.path(""));
            command.args(["-flavor", flavor, "--stats", "--incremental"]);
            match flavor {
                "lld-link" => command
                    .args(["/entry:entry", "/subsystem:console", "/nodefaultlib", "/debug:symtab"])
                    .arg(format!("/out:{image}")),
                _ => command.args(["--no-fork", "-m", "i386pep", "-e", "entry", "-o", image]),
            };
            let output = command
                .args(inputs)
                .env("BALD_CACHE", if image == "warm.exe" { cache.as_os_str() } else { "0".as_ref() })
                .output()
                .unwrap();
            assert!(output.status.success(), "{}", stderr(&output));
            patches += usize::from(image == "warm.exe" && stderr(&output).contains("patch-link"));
            let list = run(command_in("llvm-nm", t.path("")).arg(image));
            let count = |name: &&str| list.lines().filter(|line| line.split_whitespace().last() == Some(name)).count();
            names.iter().map(count).collect::<Vec<_>>()
        });
        assert_eq!(counts[0], counts[1], "{flavor} {step}");
    }
    patches
}

#[test]
fn a_local_label_at_a_sections_end_stays_with_its_object() {
    let Some(t) = P::with_extra_tools(&["llvm-nm"]) else { return };
    let entry = ".text\n.globl entry\nentry: ret\n";
    let next = ".data\nnext: .quad 1\n";
    let changed = ".data\nnext: .quad 2\n";
    let empty = ".data\nedge:\n";
    let held = ".data\nedge: .quad 3\n";
    let after = ".data\n.quad 3\nedge:\n";
    let grown = ".data\n.zero 72\nedge:\n";
    let unnamed = ".data\n.quad 3\n";
    for flavor in ["ld.bfd", "ld.lld", "lld-link"] {
        let mut edits = vec![("entry", entry), ("next", next), ("edited", empty)];
        edits.extend([("next", changed), ("next", next)]);
        edits.extend([held, empty, unnamed, empty, after, grown, after, unnamed].map(|source| ("edited", source)));
        let inputs = ["entry.obj", "edited.obj", "next.obj"];
        assert!(listed_like_fresh(&t, flavor, &inputs, &edits, &["edge", "next"]) > 4, "{flavor}");
    }
}

/// A section of one byte holds its first address, not the empty one before it.
#[test]
fn a_local_label_of_a_single_byte_leaves_with_its_object() {
    let Some(t) = P::with_extra_tools(&["llvm-nm"]) else { return };
    let entry = ".text\n.globl entry\nentry: ret\n.data\n.zero 64\n.bss\n.zero 32\n";
    let without = ".text\n.globl f\nf: ret\n";
    for section in [".bss\nflag: .zero 1\n", ".data\nflag: .byte 1\n"] {
        let with = format!("{without}{section}");
        let mut edits = vec![("entry", entry), ("before", ".text\n.globl g\ng: ret\n")];
        edits.extend([with.as_str(), without, with.as_str(), without].map(|source| ("edited", source)));
        for flavor in ["ld.bfd", "ld.lld", "lld-link"] {
            let inputs = ["entry.obj", "before.obj", "edited.obj"];
            assert_eq!(listed_like_fresh(&t, flavor, &inputs, &edits, &["flag"]), 3, "{flavor}");
        }
    }
}

/// A label that a patch added is still its object's in the next patch.
#[test]
fn a_local_label_a_patch_adds_leaves_with_its_object() {
    let Some(t) = P::with_extra_tools(&["llvm-nm"]) else { return };
    let without = ".text\n.globl f\nf: ret\n";
    let with = ".text\n.globl f\nf: ret\n.data\nedge:\n";
    let mut edits =
        vec![("entry", ".text\n.globl entry\nentry: ret\n.data\n.zero 64\n"), ("next", ".data\nnext: .quad 1\n")];
    edits.extend([without, with, without, with].map(|source| ("edited", source)));
    for flavor in ["ld.bfd", "ld.lld", "lld-link"] {
        let inputs = ["entry.obj", "edited.obj", "next.obj"];
        assert_eq!(listed_like_fresh(&t, flavor, &inputs, &edits, &["edge", "next"]), 3, "{flavor}");
    }
}

#[test]
fn a_name_moving_to_a_dropped_section_leaves_the_symbol_table() {
    let Some(t) = P::with_extra_tools(&["llvm-nm"]) else { return };
    let entry = ".text\n.globl entry\nentry: ret\n.section .kept,\"dw\"\n.globl first\nfirst: .long 1\n";
    let kept = ".section .kept,\"dw\"\n.globl moved\nmoved: .long 2\n";
    let dropped = ".section .debug_own,\"ndr\"\n.globl moved\nmoved: .long 2\n";
    let edits = [("entry", entry), ("edited", kept), ("edited", dropped)];
    let patches = listed_like_fresh(&t, "lld-link", &["entry.obj", "edited.obj"], &edits, &["first", "moved"]);
    assert_eq!(patches, 1);
}

/// The state has no place for an archive member's empty section, so its label
/// must not pass for the patched object's whose contribution follows it.
#[test]
fn a_local_label_in_an_archive_members_empty_section_survives_a_patch() {
    let Some(t) = P::with_extra_tools(&["llvm-nm", "llvm-ar"]) else { return };
    let member = |name: &str| format!(".text\n.globl {name}\n{name}: ret\n.data\nedge:\n");
    t.assemble("first", TRIPLE, &member("first"));
    t.assemble("second", TRIPLE, &member("second"));
    run(command_in("llvm-ar", t.path("")).args(["rcs", "members.lib", "first.obj", "second.obj"]));
    let entry = ".text\n.globl entry\nentry:\ncall first\ncall second\nret\n.data\n.quad 1\n";
    // GNU-style layouts place it after every `.data`.
    let next = |value: u32| format!(".section .data$x,\"dw\"\nnext: .quad {value}\n");
    let [one, two] = [1, 2].map(next);
    let inputs = ["entry.obj", "edited.obj", "members.lib"];
    let edits = [("entry", entry), ("edited", &one), ("edited", &two), ("edited", &one)];
    for flavor in ["ld.bfd", "ld.lld"] {
        assert!(listed_like_fresh(&t, flavor, &inputs, &edits, &["edge", "next"]) > 0, "{flavor}");
    }
}

/// The next object's data starts where such a name lies, and after the last
/// object nothing does.
#[test]
fn a_global_at_a_sections_end_moves_and_goes_with_its_object() {
    let Some(t) = P::with_extra_tools(&["llvm-nm"]) else { return };
    let entry = t.assemble("entry.s", TRIPLE, ".text\n.globl entry\nentry: ret\n");
    let section = |body: &str| format!(".section .own,\"dw\"\n{body}");
    let other = t.assemble("other.s", TRIPLE, &section(".quad 1\n"));
    let [ends, starts, without] =
        [".quad 7\nedge:\n.globl edge\n", ".globl edge\nedge: .quad 7\n", ".quad 7\n"].map(section);
    for flavor in ["ld.bfd", "ld.lld"] {
        for last in [false, true] {
            let cache = t.path(&format!("cache-{flavor}-{last}"));
            for (step, source) in [&ends, &starts, &ends, &without, &ends].into_iter().enumerate() {
                let edited = t.assemble("edited.s", TRIPLE, source);
                let link = |image: &str, cache: &std::path::Path| {
                    let output = command_in(bald_executable(), t.path(""))
                        .args(["-flavor", flavor, "--no-fork", "--stats", "--incremental", "-m", "i386pep"])
                        .args(["-e", "entry", "-o", image])
                        .arg(&entry)
                        .args(if last { [&other, &edited] } else { [&edited, &other] })
                        .env("BALD_CACHE", cache)
                        .output()
                        .unwrap();
                    assert!(output.status.success(), "{}", stderr(&output));
                    stderr(&output)
                };
                let log = link("warm.exe", &cache);
                assert_eq!(log.contains("patch-link"), step > 0, "{flavor} {last} {step}: {log}");
                link("fresh.exe", "0".as_ref());
                let [warm, fresh] = ["warm.exe", "fresh.exe"].map(|image| symbols(&t, image));
                assert_eq!(warm, fresh, "{flavor} {last} {step}");
            }
        }
    }
}

/// A `.bss` that has only a common left keeps the names of its bounds, also
/// where `--gc-sections` leaves out the objects' empty ones.
#[test]
fn a_bss_with_only_commons_keeps_its_bounds() {
    let Some(t) = P::with_extra_tools(&["llvm-nm"]) else { return };
    let entry = ".text\n.globl entry\nentry: ret\n.comm shared,8,3\n";
    let held = ".text\nnop\n.bss\n.globl own\nown: .zero 8\n";
    let edits = [("entry", entry), ("edited", held), ("edited", held), ("edited", ".text\nnop\n"), ("edited", held)];
    let names = ["__bss_start__", "__bss_end__", "shared", "own"];
    for inputs in [&["entry.obj", "edited.obj"][..], &["entry.obj", "edited.obj", "--gc-sections"]] {
        assert_eq!(listed_like_fresh(&t, "ld.bfd", inputs, &edits, &names), 2, "{inputs:?}");
    }
}

/// A relink sees that a file begins or stops to define a name of the linker's.
#[test]
fn a_file_that_begins_to_define_a_name_of_the_linker() {
    let Some(t) = P::with_extra_tools(&["llvm-nm"]) else { return };
    let base = 0x1_4000_0000;
    let mut patches = 0;
    for (flavor, name) in [
        ("ld.lld", "__ImageBase"),
        ("ld.lld", "__data_start__"),
        ("ld.bfd", "__ImageBase"),
        ("ld.bfd", "__data_start__"),
        ("ld.bfd", "__subsystem__"),
    ] {
        t.assemble(
            "entry",
            TRIPLE,
            &format!(".text\n.globl entry\nentry: ret\n.section .ref,\"dw\"\n.quad {name}\n.data\n.quad 5\n"),
        );
        let plain = ".section .own,\"dw\"\n.quad 1,2\n";
        let taken = format!(".section .own,\"dw\"\n.globl {name}\n.quad 1\n{name}: .quad 2\n");
        let cache = t.path(&format!("cache-{flavor}-{name}"));
        for (step, source) in [plain, &taken, plain, &taken].into_iter().enumerate() {
            t.assemble("edited", TRIPLE, source);
            let [warm, fresh] = [("warm.exe", cache.as_os_str()), ("fresh.exe", "0".as_ref())].map(|(image, cache)| {
                let output = command_in(bald_executable(), t.path(""))
                    .args(["-flavor", flavor, "--no-fork", "--stats", "--incremental", "-m", "i386pep"])
                    .args(["-e", "entry", "-o", image, "entry.obj", "edited.obj"])
                    .env("BALD_CACHE", cache)
                    .output()
                    .unwrap();
                assert!(output.status.success(), "{}", stderr(&output));
                patches += usize::from(stderr(&output).contains("patch-link"));
                let section = |name| bald_test_support_pe::pe::pe_section(&t.path(image), name);
                let value = u64::from_le_bytes(section(b".ref").1[..8].try_into().unwrap());
                (value == base + section(b".own").0 + 8, if value > base { base } else { value })
            });
            assert_eq!(warm, fresh, "{flavor} {name} {step}");
            assert_eq!(
                warm.0,
                flavor == "ld.lld" && name == "__ImageBase" && source == taken,
                "{flavor} {name} {step}"
            );
        }
    }
    assert!(patches > 0, "every relink was a full link");
}
