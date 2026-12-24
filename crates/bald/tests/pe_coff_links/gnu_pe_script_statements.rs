//! Statements of a GNU PE linker script that place, keep or name symbols.
//! Expected values are GNU ld's.
use crate::support::{bald_command, mc_tools, text};
use bald_test_support_drivers::write_fixture;
use bald_test_support_pe::pe::{P, readobj, run};
use std::path::{Path, PathBuf};
use std::process::Command;

const TARGETS: [&str; 2] = ["x86_64-w64-mingw32", "i686-w64-mingw32"];

/// A symbol's section number and its offset there.
fn symbol(image: &Path, wanted: &str) -> (i64, u64) {
    let dump = readobj(&["--symbols"], image);
    let mut lines = dump.lines().map(str::trim).skip_while(|line| *line != format!("Name: {wanted}"));
    let mut field = |key: &str| {
        let line = lines.find_map(|line| line.strip_prefix(key)).unwrap_or_else(|| panic!("no {wanted}: {dump}"));
        line.trim().to_owned()
    };
    let value = field("Value:").parse().unwrap();
    let section = field("Section:");
    let number = section.rsplit_once('(').unwrap().1.trim_end_matches(')').parse().unwrap();
    (number, value)
}

/// The name, address and characteristics of each section.
fn sections(image: &Path) -> Vec<(String, u64, u64)> {
    let dump = readobj(&["--sections"], image);
    let blocks = dump.split("Section {").skip(1);
    blocks
        .map(|block| {
            let field = |key: &str| {
                let line = block.lines().find_map(|line| line.trim().strip_prefix(key)).unwrap();
                line.trim().trim_start_matches("Characteristics [ (").to_owned()
            };
            let hex =
                |text: &str| u64::from_str_radix(text.trim_start_matches("0x").trim_end_matches(')'), 16).unwrap();
            let name = field("Name:").split_whitespace().next().unwrap().to_owned();
            (name, hex(&field("VirtualAddress:")), hex(&field("Characteristics [ (")))
        })
        .collect()
}

fn link(t: &P, target: &str, script: &str, args: &[&str], inputs: &[&Path]) -> PathBuf {
    let script = write_fixture(t.path("s.ld"), script);
    let image = t.path("out.exe");
    let mut command = bald_command(t, &format!("{target}-ld"));
    command.args(["-e", "start", "-T"]).arg(script).args(args).args(inputs).arg("-o").arg(&image);
    let output = command.output().unwrap();
    assert!(output.status.success(), "{target}: {}", text(&output));
    image
}

/// Common symbols kept the offsets of a plain layout while a script moved
/// everything else, so they lay inside other variables or reserved space.
#[test]
fn commons_go_where_the_script_says() {
    let Some(t) = mc_tools(&[]).then(P::new) else { return };
    for target in TARGETS {
        let object = t.assemble(
            "a",
            target,
            "\t.text\n\t.globl start\nstart:\n\tret\n\t.bss\n\t.globl big\n\t.p2align 5\nbig:\n\t.space 0x80\n\
             \t.comm counters, 64, 5\n\t.comm one, 1, 0\n",
        );
        let around = |bss: &str| {
            format!("SECTIONS {{ .text __image_base__ + 0x1000 : {{ *(.text) }} .bss BLOCK(0x1000) : {{ {bss} }} }}")
        };
        let bss = "heap = .; . += 0x8000; end = .; *(.bss) . = ALIGN(0x100); cs = .; *(COMMON) ce = .;";
        let image = link(&t, target, &around(bss), &[], &[&object]);
        let at = |name| symbol(&image, name).1;
        assert_eq!((at("end"), at("big"), at("cs")), (0x8000, 0x8000, 0x8100), "{target}");
        assert!(at("counters") >= at("cs") && at("counters") % 32 == 0 && at("one") >= at("cs"), "{target}");
        assert!(at("counters") + 64 <= at("ce") && at("one") < at("ce") && at("ce") <= 0x8160, "{target}");

        // Commons no statement names follow the whole section.
        let image = link(&t, target, &around("*(.bss) . += 0x4000; stack = .;"), &[], &[&object]);
        let at = |name| symbol(&image, name).1;
        assert_eq!(at("stack"), 0x4080, "{target}");
        assert!(at("counters") >= at("stack") && at("one") >= at("stack"), "{target}");
    }
}

/// So did inputs that no statement names, such as `.data$foo` in `.data`.
#[test]
fn unnamed_inputs_follow_the_space_a_script_reserves() {
    let Some(t) = mc_tools(&[]).then(P::new) else { return };
    for target in TARGETS {
        let object = t.assemble(
            "a",
            target,
            "\t.text\n\t.globl start\nstart:\n\tret\n\t.data\n\t.p2align 4\n\t.globl named\nnamed:\n\t.space 16\n\
             \t.section .data$foo,\"dw\"\n\t.p2align 4\n\t.globl unnamed\nunnamed:\n\t.long 2\n",
        );
        let script = "SECTIONS { .text __image_base__ + 0x1000 : { *(.text) }
             .data BLOCK(0x1000) : { LONG(3) heap = .; . += 0x100; *(.data) end = .; } }";
        let image = link(&t, target, script, &[], &[&object]);
        let at = |name| symbol(&image, name).1;
        assert_eq!((at("heap"), at("named"), at("end"), at("unnamed")), (4, 0x110, 0x120, 0x120), "{target}");
    }
}

/// `KEEP` matched an archive member under its `lib.a(member.o)` spelling, so
/// a pattern that names the archive or the member kept nothing.
#[test]
fn keep_names_archives_and_their_members() {
    let Some(t) = mc_tools(&["llvm-ar"]).then(P::new) else { return };
    for target in TARGETS {
        let main = t.assemble("main", target, "\t.text\n\t.globl start\nstart:\n\t.rva plugin\n");
        let member = t.assemble(
            "reg",
            target,
            "\t.section .text$p,\"xr\"\n\t.globl plugin\nplugin:\n\tret\n\t.section .init_tab,\"dr\"\n\t.long 7\n",
        );
        let archive = t.path(&format!("libreg-{target}.a"));
        run(Command::new("llvm-ar").arg("rcs").arg(&archive).arg(&member));
        for pattern in ["*libreg*.a:*(.init_tab)", "*libreg*.a:(.init_tab)", "*reg*.o*(.init_tab)"] {
            let script = format!(
                "SECTIONS {{ .text __image_base__ + 0x1000 : {{ *(.text .text$p) }}
                 .tab BLOCK(0x1000) : {{ from = .; KEEP({pattern}) to = .; LONG(0) }} }}"
            );
            let image = link(&t, target, &script, &["--gc-sections"], &[&main, &archive]);
            assert_eq!(symbol(&image, "to").1 - symbol(&image, "from").1, 4, "{target}: {pattern}");
        }
    }
}

/// A `(NOLOAD)` section that only reserves space had no access at all.
#[test]
fn noload_reserved_space_is_writable() {
    let Some(t) = mc_tools(&[]).then(P::new) else { return };
    for target in TARGETS {
        let object = t.assemble("a", target, "\t.text\n\t.globl start\nstart:\n\tret\n");
        let script = "SECTIONS { .text __image_base__ + 0x1000 : { *(.text) }
             .noinit BLOCK(0x1000) (NOLOAD) : { from = .; . += 0x2000; } }";
        let image = link(&t, target, script, &[], &[&object]);
        let found = sections(&image);
        let noinit = found.iter().find(|section| section.0 == ".noinit").unwrap();
        assert_eq!(noinit.2 & 0xc200_0000, 0xc200_0000, "{target}: {found:x?}");
    }
}

/// Garbage collection dropped data that only the script's alias refers to,
/// and an alias of a `--defsym` name was unknown; both refused the link.
#[test]
fn script_aliases_find_their_symbols() {
    let Some(t) = mc_tools(&[]).then(P::new) else { return };
    for target in TARGETS {
        let object = t.assemble(
            "a",
            target,
            "\t.text\n\t.globl start\nstart:\n\t.rva alias\n\
             \t.section .data$r,\"dw\"\n\t.globl real\nreal:\n\t.long 5\n\
             \t.section .data$u,\"dw\"\n\t.globl unused\nunused:\n\t.long 6\n",
        );
        let script = |value: &str| {
            format!(
                "alias = {value}; SECTIONS {{ .text __image_base__ + 0x1000 : {{ *(.text) }}
                 .data BLOCK(0x1000) : {{ LONG(1) *(.data$*) }} }}"
            )
        };
        let image = link(&t, target, &script("real"), &["--gc-sections"], &[&object]);
        assert_eq!(symbol(&image, "alias"), symbol(&image, "real"), "{target}");
        assert!(!readobj(&["--symbols"], &image).contains("Name: unused"), "{target}");

        let image = link(&t, target, &script("q"), &["--defsym", "q=real"], &[&object]);
        assert_eq!(symbol(&image, "alias"), symbol(&image, "real"), "{target}");
    }
}

/// `-Ttext` replaces the script's address and the following sections move
/// along. Bald kept them where they were, and refused the overlap.
#[test]
fn a_command_line_section_address_replaces_the_scripts() {
    let Some(t) = mc_tools(&[]).then(P::new) else { return };
    for target in TARGETS {
        let object = t.assemble(
            "a",
            target,
            "\t.text\n\t.globl start\nstart:\n\tret\n\t.data\n\t.long 5\n\t.section .rdata,\"dr\"\n\t.long 6\n",
        );
        let script = "SECTIONS { .text __image_base__ + 0x1000 : { *(.text) }
             .data BLOCK(0x1000) : { *(.data) } .rdata BLOCK(0x1000) : { *(.rdata) } }";
        for (option, expected) in [("-Ttext", [0x3000, 0x4000, 0x5000]), ("-Tdata", [0x1000, 0x3000, 0x4000])] {
            let args = ["--image-base", "0x400000", option, "0x403000"];
            let found = sections(&link(&t, target, script, &args, &[&object]));
            let addresses: Vec<_> = found.iter().take(3).map(|section| section.1).collect();
            assert_eq!(addresses, expected, "{target} {option}: {found:x?}");
        }
    }
}

/// `.CRT` was writable, so code a script put there was writable too.
#[test]
fn a_scripts_crt_section_is_read_only() {
    let Some(t) = mc_tools(&[]).then(P::new) else { return };
    for target in TARGETS {
        let object = t.assemble("a", target, "\t.text\n\t.globl start\nstart:\n\tret\n\t.data\n\t.long 1\n");
        for (body, wanted) in
            [("*(.text)", 0x6000_0060), ("*(.text) FILL(0x90)", 0x6000_0060), ("LONG(1)", 0x4000_0040)]
        {
            let script = format!(
                "SECTIONS {{ .CRT __image_base__ + 0x1000 : {{ {body} }} .rest BLOCK(0x1000) : {{ *(.text .data) }} }}"
            );
            let found = sections(&link(&t, target, &script, &[], &[&object]));
            let crt = found.iter().find(|section| section.0 == ".CRT").unwrap();
            assert_eq!(crt.2 & 0xe000_00e0, wanted, "{target} {body}: {found:x?}");
        }
    }
}

/// `(READONLY)` did nothing for a section that only reserves space.
#[test]
fn readonly_reserved_space_is_not_writable() {
    let Some(t) = mc_tools(&[]).then(P::new) else { return };
    for target in TARGETS {
        let object = t.assemble("a", target, "\t.text\n\t.globl start\nstart:\n\tret\n");
        let script = "SECTIONS { .text __image_base__ + 0x1000 : { *(.text) }
             .zeros BLOCK(0x1000) (READONLY) : { . += 48; } }";
        let found = sections(&link(&t, target, script, &[], &[&object]));
        let zeros = found.iter().find(|section| section.0 == ".zeros").unwrap();
        assert_eq!(zeros.2 & 0xe000_00e0, 0x4000_0080, "{target}: {found:x?}");
    }
}

/// A section that only aligns dot is empty at an aligned address. Once the
/// image dropped it, the address was unaligned and the link was refused.
#[test]
fn empty_sections_may_align_dot() {
    let Some(t) = mc_tools(&[]).then(P::new) else { return };
    for target in TARGETS {
        let object = t.assemble("a", target, "\t.text\n\t.globl start\nstart:\n\tret\n\t.data\n\t.long 1\n");
        for empty in [
            ".none (. + 0x101) : { *(.none) . = ALIGN(64); }",
            ". = . + 3; .none : { from = .; . = ALIGN(16); to = .; }",
        ] {
            let script = format!(
                "SECTIONS {{ .text __image_base__ + 0x1000 : {{ *(.text) }} {empty} .data BLOCK(0x1000) : {{ *(.data) }} }}"
            );
            let found = sections(&link(&t, target, &script, &[], &[&object]));
            let names: Vec<_> = found.iter().map(|section| section.0.as_str()).collect();
            assert!(names.contains(&".data") && !names.contains(&".none"), "{target} {empty}: {found:x?}");
            assert!(found.iter().all(|section| section.1 % 0x1000 == 0), "{target} {empty}: {found:x?}");
        }
    }
}

/// An address computed between sections had no section, so its distance to
/// one in a section came out gigabytes long and the link was refused.
#[test]
fn distances_from_addresses_between_sections() {
    let Some(t) = mc_tools(&[]).then(P::new) else { return };
    for target in TARGETS {
        let object = t.assemble("a", target, "\t.text\n\t.globl start\nstart:\n\tret\n\t.data\n\t.long 1\n");
        let mark = "mark = ADDR(.text) + 32;";
        for (before, after) in [(mark, ""), ("", mark)] {
            let script = format!(
                "SECTIONS {{ .text __image_base__ + 0x1000 : {{ *(.text) }} {before}
                 .data BLOCK(0x1000) : {{ . += mark - ADDR(.text); from = .; *(.data) }} {after} }}"
            );
            let image = link(&t, target, &script, &[], &[&object]);
            assert_eq!(symbol(&image, "from").1, 32, "{target}: {script}");
        }
    }
}

/// A reference by name to a symbol in a discarded section reported it as
/// undefined. GNU ld clears the field, as for a reference by section.
#[test]
fn references_to_discarded_definitions_are_cleared() {
    let Some(t) = mc_tools(&[]).then(P::new) else { return };
    let script = "SECTIONS { /DISCARD/ : { *(.gone) } .text __image_base__ + 0x1000 : { *(.text) }
         .data BLOCK(0x1000) : { *(.data) } .reloc BLOCK(0x1000) : { *(.reloc) } }";
    let definition = "\t.section .gone,\"dw\"\n\t.long 0\n\t.globl gone\ngone:\n\t.long 7\n";
    for (target, pointer) in TARGETS.into_iter().zip([".quad", ".long"]) {
        let user = format!(
            "\t.text\n\t.globl start\nstart:\n\tret\n\t.data\n\t.long 0x5a5a1234\n\t{pointer} gone\n\t.rva gone\n\
             \t.long 0x5a5a5678\n"
        );
        let both = t.assemble("both", target, &format!("{user}{definition}"));
        let (user, definition) = (t.assemble("user", target, &user), t.assemble("definition", target, definition));
        for inputs in [&[&*both][..], &[&*user, &*definition], &[&*definition, &*user]] {
            let image = std::fs::read(link(&t, target, script, &[], inputs)).unwrap();
            let start = image.windows(4).position(|bytes| bytes == 0x5a5a_1234_u32.to_le_bytes()).unwrap() + 4;
            let length = image[start..].windows(4).position(|bytes| bytes == 0x5a5a_5678_u32.to_le_bytes()).unwrap();
            assert_eq!(length, if pointer == ".quad" { 12 } else { 8 }, "{target}");
            assert!(image[start..start + length].iter().all(|&byte| byte == 0), "{target} {inputs:?}");
        }
    }
}

/// Only a script's own discards are cleared. A name that only a COMDAT copy
/// which lost to another defines is undefined, and is reported without those
/// that the script discards.
#[test]
fn names_of_losing_comdat_copies_stay_undefined() {
    let Some(t) = mc_tools(&[]).then(P::new) else { return };
    let script = "SECTIONS { /DISCARD/ : { *(.gone) *first*(COMMON) } .text __image_base__ + 0x1000 : { *(.text*) }
         .data BLOCK(0x1000) : { *(.data) } .reloc BLOCK(0x1000) : { *(.reloc) } }";
    let copy = |more: &str| {
        format!(
            "\t.section .text$f,\"xr\",discard,f\n\t.globl f\nf:\n{more}\tret\n\t.section .gone,\"dw\"\n\t.long 0\n"
        )
    };
    for (target, pointer) in TARGETS.into_iter().zip([".quad", ".long"]) {
        let first = "\t.globl gone\ngone:\n\t.long 7\n\t.comm dropped, 8, 3\n";
        let first = t.assemble("first", target, &(copy("") + first));
        let second = t.assemble("second", target, &copy("\t.globl only\nonly:\n"));
        let user = format!("\t.text\n\t.globl start\nstart:\n\tret\n\t.data\n\t{pointer} f, gone, dropped, only\n");
        let user = t.assemble("user", target, &user);
        let script = write_fixture(t.path("s.ld"), script);
        let mut command = bald_command(&t, &format!("{target}-ld"));
        command.args(["-e", "start", "-T"]).arg(script).args([&first, &second, &user]);
        let output = command.arg("-o").arg(t.path("out.exe")).output().unwrap();
        let error = text(&output);
        assert!(!output.status.success() && error.contains("undefined symbol `only`"), "{target}: {error}");
        assert_eq!(error.matches("undefined symbol").count(), 1, "{target}: {error}");
    }
}

/// Two objects whose common symbols, `ca` and `cs` of the first and `cb` and
/// `large` of the second, `.data` refers to between two marks.
fn commons(t: &P, target: &str, pointer: &str) -> [PathBuf; 2] {
    let first = format!(
        "\t.text\n\t.globl start\nstart:\n\tret\n\t.data\n\t.long 0x5a5a1234\n\t{pointer} ca, cb\n\
         \t.rva cs, large\n\t.long 0x5a5a5678\n\t.comm ca, 16, 4\n\t.comm cs, 4, 2\n\t.comm large, 8, 3\n"
    );
    let second = "\t.data\n\t.long 7\n\t.comm cb, 20, 5\n\t.comm cs, 4, 2\n\t.comm large, 64, 4\n";
    [t.assemble("first", target, &first), t.assemble("second", target, second)]
}

/// A script that put common symbols in more than one output section was
/// refused. Each goes with the first file that has its largest copy.
#[test]
fn commons_go_to_the_section_that_names_their_file() {
    let Some(t) = mc_tools(&[]).then(P::new) else { return };
    let head = ".text __image_base__ + 0x1000 : { *(.text) }";
    for (target, pointer) in TARGETS.into_iter().zip([".quad", ".long"]) {
        let [first, second] = commons(&t, target, pointer);
        let inputs = [&*first, &*second];
        let script = format!(
            "SECTIONS {{ {head} .data BLOCK(0x1000) : {{ *(.data) }}
             .fast BLOCK(0x1000) : {{ LONG(9) f = .; *first*(COMMON) fe = .; LONG(5) }}
             .bss BLOCK(0x1000) : {{ s = .; *(COMMON) se = .; }} }}"
        );
        let image = link(&t, target, &script, &[], &inputs);
        let at = |name| symbol(&image, name);
        let (fast, bss) = (at("f"), at("s"));
        assert_ne!(fast.0, bss.0, "{target}");
        for (names, start, end) in [(["ca", "cs"], fast, at("fe")), (["cb", "large"], bss, at("se"))] {
            for name in names {
                let place = at(name);
                assert!(place.0 == start.0 && (start.1..end.1).contains(&place.1), "{target} {name}: {place:?}");
            }
        }
        assert!(at("ca").1 % 16 == 0 && at("cb").1 % 32 == 0 && at("large").1 % 16 == 0, "{target}");
        // The bytes in the file around them, and references to them.
        let bytes = std::fs::read(&image).unwrap();
        let word = |at: usize| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
        let rva = |name| {
            let (section, offset) = symbol(&image, name);
            sections(&image)[section as usize - 1].1 + offset
        };
        let start = bytes.windows(4).position(|bytes| bytes == 0x5a5a_1234_u32.to_le_bytes()).unwrap() + 4;
        let width = if pointer == ".quad" { 8 } else { 4 };
        assert_eq!(u64::from(word(start + 2 * width)), rva("cs"), "{target}");
        assert_eq!(u64::from(word(start + 2 * width + 4)), rva("large"), "{target}");
        assert_eq!(u64::from(word(start + width) - word(start)), rva("cb") - rva("ca"), "{target}");

        // Those no pattern names go to the section of the first `COMMON`.
        let script = format!(
            "SECTIONS {{ {head} .data BLOCK(0x1000) : {{ *(.data) }} .bss BLOCK(0x1000) : {{ *(.bss) }}
             .fast BLOCK(0x1000) : {{ mark = .; LONG(1) *first*(COMMON) }} }}"
        );
        let image = link(&t, target, &script, &[], &inputs);
        let fast = symbol(&image, "mark").0;
        assert!(["ca", "cs", "cb", "large"].iter().all(|name| symbol(&image, name).0 == fast), "{target}");

        // One file's wildcard takes its commons, and no pattern names the rest.
        for (file, taken, rest) in [("first", ["ca", "cs"], ["cb", "large"]), ("second", ["cb", "large"], ["ca", "cs"])]
        {
            let script = format!(
                "SECTIONS {{ {head} .fast BLOCK(0x1000) : {{ LONG(1) mark = .; *{file}*(*) }}
                 .data BLOCK(0x1000) : {{ *(.data) }} }}"
            );
            let image = link(&t, target, &script, &[], &inputs);
            let mark = symbol(&image, "mark");
            for name in taken {
                let place = symbol(&image, name);
                assert!(place.0 == mark.0 && place.1 >= mark.1, "{target} {name}: {place:?}");
            }
            let [one, other] = rest.map(|name| symbol(&image, name));
            assert!(one.0 == other.0 && one.0 != mark.0 && one.1 != other.1, "{target} {file}: {one:?} {other:?}");
        }
    }
}

/// References to common symbols a script discards are cleared too.
#[test]
fn references_to_discarded_commons_are_cleared() {
    let Some(t) = mc_tools(&[]).then(P::new) else { return };
    for (target, pointer) in TARGETS.into_iter().zip([".quad", ".long"]) {
        let [first, second] = commons(&t, target, pointer);
        for (pattern, all) in [("*(COMMON)", true), ("*first*(COMMON)", false)] {
            let script = format!(
                "SECTIONS {{ /DISCARD/ : {{ {pattern} }} .text __image_base__ + 0x1000 : {{ *(.text) }}
                 .data BLOCK(0x1000) : {{ *(.data) }} .bss BLOCK(0x1000) : {{ *(COMMON) }} }}"
            );
            let image = std::fs::read(link(&t, target, &script, &[], &[&first, &second])).unwrap();
            let start = image.windows(4).position(|bytes| bytes == 0x5a5a_1234_u32.to_le_bytes()).unwrap() + 4;
            let width = if pointer == ".quad" { 8 } else { 4 };
            let zero = |at: usize, len: usize| image[start + at..start + at + len].iter().all(|&byte| byte == 0);
            assert!(zero(0, width) && zero(2 * width, 4), "{target} {pattern}");
            assert_eq!((zero(width, width), zero(2 * width + 4, 4)), (all, all), "{target} {pattern}");
        }
    }
}

/// Common symbols went to an output whose `ONLY_IF_RO` or `ONLY_IF_RW` had
/// failed, and did not count as the writable inputs they are.
#[test]
fn commons_avoid_outputs_whose_constraint_fails() {
    let Some(t) = mc_tools(&[]).then(P::new) else { return };
    for target in TARGETS {
        let start = "\t.text\n\t.globl start\nstart:\n\tret\n\t.comm ca, 16, 4\n";
        let constant = "\t.section .ro,\"dr\"\n\t.long 3\n";
        let first = t.assemble("first", target, start);
        let plain = t.assemble("plain", target, constant);
        let common = t.assemble("common", target, &format!("{constant}\t.comm cx, 8, 3\n"));
        // Whether the constrained output takes the commons.
        for (constraint, input, taken) in [
            ("ONLY_IF_RW", &plain, false),
            ("ONLY_IF_RW", &common, true),
            ("ONLY_IF_RO", &plain, true),
            ("ONLY_IF_RO", &common, false),
        ] {
            let pattern = input.file_stem().unwrap().to_str().unwrap();
            let script = format!(
                "SECTIONS {{ .text __image_base__ + 0x1000 : {{ *(.text) }}
                 .fast BLOCK(0x1000) : {constraint} {{ *{pattern}*(.ro COMMON) }}
                 .last BLOCK(0x1000) : {{ LONG(1) }} }}"
            );
            let image = link(&t, target, &script, &[], &[&first, input]);
            let sections = sections(&image);
            let home = |name| sections[symbol(&image, name).0 as usize - 1].0.as_str();
            let expected = if taken { ".fast" } else { ".bss" };
            assert_eq!(home("ca"), expected, "{target} {constraint} {pattern}");
            if pattern == "common" {
                assert_eq!(home("cx"), expected, "{target} {constraint}");
            }
        }
    }
}
