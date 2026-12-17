#![cfg(target_os = "linux")]
use bald_test_support_base::elf_tools::tools_available;
use bald_test_support_drivers::{CheckedCommand, bald_bin, uncached, uncached_in, write_fixture};
use bald_test_support_host_tools::skip_unless;
use std::path::Path;
use std::process::Command;

use bald_test_support_base::cross::Cross;

fn hex(field: &str) -> u64 {
    u64::from_str_radix(field.trim_start_matches("0x"), 16).unwrap_or_else(|_| panic!("not hex: {field}"))
}

fn readelf(args: &[&str], image: &Path) -> String {
    let out = Command::new("readelf").args(args).arg("-W").arg(image).checked_output();
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// The program headers as `(type, vaddr, memsz, flags)`.
fn segments(text: &str) -> Vec<(String, u64, u64, String)> {
    text.lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            let kind = *fields.first()?;
            if !kind.chars().all(|c| c.is_ascii_uppercase() || c == '_') || !fields.get(1)?.starts_with("0x") {
                return None;
            }
            let flags: String = fields[6..fields.len() - 1].concat();
            Some((kind.to_string(), hex(fields[2]), hex(fields[5]), flags))
        })
        .collect()
}

/// PPC64's writable PLT slots belong to RELRO under eager binding and
/// remain writable under lazy binding. An INSERT fragment must preserve
/// both policies while keeping data out of the executable LOAD.
#[test]
fn gnu_ppc64_insert_script_preserves_binding_dependent_plt_protection() {
    let Some(mut cross) = Cross::glibc::<false>(
        "powerpc64le-linux-gnu-",
        &["qemu-ppc64le-static", "qemu-ppc64le"],
        "/usr/powerpc64le-linux-gnu",
        "skipping: no powerpc64le-linux-gnu toolchain",
    ) else {
        return;
    };
    cross.env.push(("BALD_CACHE", "0".to_string()));
    cross.write("p.c", "#include <stdio.h>\nint main(void) { puts(\"ok\"); return 0; }\n");
    cross.write(
        "package-notes.ld",
        "SECTIONS\n{\n  .note.package (READONLY) : ALIGN(4) {\n    BYTE(0x04) BYTE(0x00) BYTE(0x00) BYTE(0x00)\n    \
         BYTE(0x08) BYTE(0x00) BYTE(0x00) BYTE(0x00)\n    BYTE(0x7e) BYTE(0x1a) BYTE(0xfe) BYTE(0xca)\n    \
         BYTE(0x46) BYTE(0x44) BYTE(0x4f) BYTE(0x00)\n    BYTE(0x7b) BYTE(0x7d) BYTE(0x00) BYTE(0x00)\n    \
         BYTE(0x00) BYTE(0x00) BYTE(0x00) BYTE(0x00)\n  }\n}\nINSERT AFTER .note.gnu.build-id;\n",
    );
    for binding in ["lazy", "now"] {
        for reference in [true, false] {
            let name = format!("{}-{binding}", if reference { "gnu" } else { "bald" });
            let options = format!("-Wl,-z,relro,-z,{binding}");
            let args =
                ["-O1", "-pie", "-fPIE", "p.c", &options, "-Wl,--build-id", "-Wl,-dT,package-notes.ld", "-o", &name];
            if reference {
                cross.gnu(&args);
            } else {
                cross.cc(&args);
            }
            let (out, code) = cross.run(&name, &[]);
            assert_eq!((out.as_str(), code), ("ok\n", Some(0)), "{name}");

            let phdrs = segments(&cross.readelf(&["-l"], &name));
            let loads: Vec<_> = phdrs.iter().filter(|s| s.0 == "LOAD").collect();
            let executable = loads.iter().filter(|s| s.3.contains('E')).count();
            let writable_code = loads.iter().any(|s| s.3.contains('E') && s.3.contains('W'));
            assert!(
                executable == 1 && !writable_code,
                "{name}: INSERT link should keep GNU's one `R E` code segment, got {loads:?}"
            );
            let (plt, size) = cross.section(&name, ".plt").expect("no .plt in a PIE calling puts");
            let (start, end) =
                phdrs.iter().find(|s| s.0 == "GNU_RELRO").map(|s| (s.1, s.1 + s.2)).expect("no PT_GNU_RELRO");
            let protected = plt >= start && plt + size <= end;
            assert_eq!(
                protected,
                binding == "now",
                "{name}: .plt [{plt:#x},{:#x}) and PT_GNU_RELRO [{start:#x},{end:#x})",
                plt + size
            );
            if binding == "lazy" {
                assert!(plt + size <= start || plt >= end, "{name}: lazy PLT slots overlap RELRO");
            }
        }
    }
}

fn section_bounds(image: &Path, name: &str) -> (u64, u64) {
    readelf(&["-S"], image)
        .lines()
        .find_map(|line| {
            let fields: Vec<_> = line.split(']').nth(1)?.split_whitespace().collect();
            (fields.first() == Some(&name)).then(|| (hex(fields[2]), hex(fields[4])))
        })
        .unwrap_or_else(|| panic!("missing {name} in {}", image.display()))
}

/// GNU ld 2.44 moves eager PLT tables before the GOT on both PPC64 ABIs.
/// INSERT AFTER .toc remains beyond RELRO in both binding modes.
#[test]
fn gnu_ppc64_plt_binding_policy_matches_both_abis_with_and_without_insert() {
    skip_unless!(tools_available(&["powerpc64le-linux-gnu-as", "powerpc64le-linux-gnu-ld", "readelf"]));
    let dir = tempfile::tempdir().unwrap();
    let bin = bald_bin(dir.path(), &["ld"]);
    let script =
        write_fixture(dir.path().join("insert.ld"), "SECTIONS { .aftertoc : { *(.wtab) } } INSERT AFTER .toc;\n");
    for (abi, endian, emulation) in [(1, "-mbig", "elf64ppc"), (2, "-mlittle", "elf64lppc")] {
        let mut objects = Vec::new();
        for (name, body) in [("imported", "blr\n"), ("_start", "bl imported\nnop\nblr\n")] {
            let header = if abi == 1 {
                format!(
                    ".section .opd,\"aw\",@progbits\n.p2align 3\n.globl {name}\n.type {name},@function\n\
                     {name}: .quad .Lcode, .TOC.@tocbase, 0\n.text\n.p2align 2\n.Lcode:\n"
                )
            } else {
                format!(".text\n.p2align 2\n.globl {name}\n.type {name},@function\n{name}:\n")
            };
            let tables = if name == "_start" {
                ".section .toc,\"aw\",@progbits\n.p2align 3\n.quad data\n.data\ndata: .quad 1\n\
                 .section .wtab,\"aw\",@progbits\n.p2align 3\n.quad 1, 2\n"
            } else {
                ""
            };
            let source = dir.path().join(format!("abi{abi}-{name}.s"));
            let object = source.with_extension("o");
            std::fs::write(
                &source,
                format!(".abiversion {abi}\n{header}{body}{tables}.section .note.GNU-stack,\"\",@progbits\n"),
            )
            .unwrap();
            Command::new("powerpc64le-linux-gnu-as")
                .args(["-a64", endian])
                .input_output(&source, &object)
                .checked_as("assemble PPC64 fixture");
            objects.push(object);
        }
        let library = dir.path().join(format!("abi{abi}-lib.so"));
        Command::new("powerpc64le-linux-gnu-ld")
            .args(["-m", emulation, "-shared"])
            .input_output(&objects[0], &library)
            .checked_as("link PPC64 reference library");
        for binding in ["lazy", "now"] {
            for insert in [false, true] {
                for reference in [true, false] {
                    let tag = format!("abi{abi}-{binding}-{insert}-{reference}");
                    let image = dir.path().join(&tag);
                    let mut command =
                        if reference { Command::new("powerpc64le-linux-gnu-ld") } else { Command::new(bin.join("ld")) };
                    if !reference {
                        command.args(["-flavor", "ld.bfd"]);
                    }
                    command.args(["-m", emulation, "-pie", "-e", "_start", "-z", "relro", "-z", binding]);
                    if insert {
                        command.arg("-T").arg(&script);
                    }
                    command.arg(&objects[1]).arg(&library).arg("-o").arg(&image).checked_as(&tag);
                    let phdrs = segments(&readelf(&["-l"], &image));
                    let (start, end) = phdrs
                        .iter()
                        .find(|segment| segment.0 == "GNU_RELRO")
                        .map(|segment| (segment.1, segment.1 + segment.2))
                        .expect("missing GNU_RELRO");
                    let (plt, size) = section_bounds(&image, ".plt");
                    assert_eq!(plt >= start && plt + size <= end, binding == "now", "{tag}: PLT protection");
                    if binding == "lazy" {
                        assert!(plt + size <= start || plt >= end, "{tag}: lazy PLT overlaps RELRO");
                    }
                    if insert {
                        let (writable, _) = section_bounds(&image, ".aftertoc");
                        assert!(writable >= end, "{tag}: INSERT AFTER .toc must remain writable");
                    }
                    assert!(
                        !phdrs.iter().any(|segment| {
                            segment.0 == "LOAD" && segment.3.contains('W') && segment.3.contains('E')
                        }),
                        "{tag}: writable executable segment"
                    );
                }
            }
        }
    }
}

/// Fedora's package-notes INSERT fragment (redhat-rpm-config
/// `package-notes.ld`, `--readonly` form): the FDO packaging-metadata note
/// as data statements.
const PACKAGE_NOTES: &str = "SECTIONS\n{\n  .note.package (READONLY) : ALIGN(4) {\n    \
    BYTE(0x04) BYTE(0x00) BYTE(0x00) BYTE(0x00)\n    BYTE(0x0c) BYTE(0x00) BYTE(0x00) BYTE(0x00)\n    \
    BYTE(0x7e) BYTE(0x1a) BYTE(0xfe) BYTE(0xca)\n    BYTE(0x46) BYTE(0x44) BYTE(0x4f) BYTE(0x00)\n    \
    BYTE(0x7b) BYTE(0x22) BYTE(0x61) BYTE(0x22)\n    BYTE(0x3a) BYTE(0x31) BYTE(0x7d) BYTE(0x00)\n    \
    BYTE(0x00) BYTE(0x00) BYTE(0x00) BYTE(0x00)\n  }\n}\nINSERT AFTER .note.gnu.build-id;\n";

/// A project's full `-T` script cut down from GNU ld 2.44's `ld --verbose`
/// default script, which (since 2.39) names `.note.package` for
/// `--package-metadata`.
const FULL_SCRIPT: &str = r#"SECTIONS
{
  PROVIDE (__executable_start = SEGMENT_START("text-segment", 0x400000)); . = SEGMENT_START("text-segment", 0x400000) + SIZEOF_HEADERS;
  .note.gnu.build-id  : { *(.note.gnu.build-id) }
  .text : { *(.text .text.*) }
  .rodata : { *(.rodata .rodata.*) }
  .note.package : { *(.note.package) }
  . = ALIGN(CONSTANT (MAXPAGESIZE));
  .data : { *(.data .data.*) }
  .bss : { *(.bss .bss.*) *(COMMON) }
  /DISCARD/ : { *(.note.GNU-stack) }
}
"#;

/// GNU ld (since 2.26) makes a separate output section for every output-section
/// statement, even when the name repeats; an INSERT script that precedes a full
/// `SECTIONS` script is spliced into it, so the fragment's data-only
/// `.note.package : { BYTE(…) … }` becomes its own output section after
/// `.note.gnu.build-id` (GNU ld 2.44: a `.note.package` NOTE section holding
/// the FDO packaging-metadata note), and the script's later `.note.package : {
/// *(.note.package) }` statement, with no inputs, is dropped. The same happens
/// in a single `-T` script that has a data-only statement and a later `*(name)`
/// statement for any linker-made section name (`.note.package`,
/// `.note.gnu.build-id`, `.note.gnu.property`, `.hash`, `.gnu.version_d`,
/// `.rela.dyn`, …); other names (`.tag`, `.rodata`) keep both, as do statements
/// with input sections.
#[test]
fn gnu_insert_ahead_of_full_script_keeps_data_only_package_note() {
    skip_unless!(tools_available(&["as", "readelf"]));
    let dir = tempfile::tempdir().unwrap();
    let bin = bald_bin(dir.path(), &["ld"]);
    let src = write_fixture(
        dir.path().join("s.s"),
        ".globl _start\n_start: mov $60, %eax\n xor %edi, %edi\n syscall\n.data\n.quad 1\n",
    );
    let obj = dir.path().join("s.o");
    Command::new("as").input_output(&src, &obj).checked_output();
    write_fixture(dir.path().join("package-notes.ld"), PACKAGE_NOTES);
    write_fixture(dir.path().join("full.ld"), FULL_SCRIPT);
    let exe = dir.path().join("s");
    uncached_in(bin.join("ld"), dir.path())
        .args(["--build-id", "-T", "package-notes.ld", "-T", "full.ld"])
        .input_output(&obj, &exe)
        .checked_as("bald ld");
    let status = Command::new(&exe).status().expect("run the program");
    assert_eq!(status.code(), Some(0));
    let notes = readelf(&["-n"], &exe);
    assert!(
        notes.contains("FDO_PACKAGING_METADATA"),
        "the INSERTed .note.package was dropped:\n{notes}\n{}",
        readelf(&["-S"], &exe)
    );
}

/// A generated note belongs to the statement that explicitly collects it,
/// even when an earlier data-only statement has the same output name.
#[test]
fn gnu_generated_notes_do_not_reuse_data_only_statements() {
    skip_unless!(tools_available(&["as", "readelf"]));
    let dir = tempfile::tempdir().unwrap();
    let bin = bald_bin(dir.path(), &["ld"]);
    let src =
        write_fixture(dir.path().join("s.s"), ".globl _start\n_start: mov $60, %eax\n xor %edi, %edi\n syscall\n");
    let obj = dir.path().join("s.o");
    Command::new("as").input_output(&src, &obj).checked_output();
    let data = "LONG(4) LONG(8) LONG(0x12345678) LONG(0x00445541) \
                BYTE(0x61) BYTE(0x75) BYTE(0x64) BYTE(0x69) \
                BYTE(0x74) BYTE(0x2d) BYTE(0x6f) BYTE(0x6b)";
    for (name, option, generated) in [
        (".note.package", "--package-metadata={\"producer\":true}", "FDO_PACKAGING_METADATA"),
        (".note.gnu.build-id", "--build-id", "Build ID:"),
    ] {
        let script = write_fixture(
            dir.path().join("notes.ld"),
            format!(
                "SECTIONS {{ . = 0x400000 + SIZEOF_HEADERS; \
                 {name} (READONLY) : ALIGN(4) {{ {data} }} \
                 .text : {{ *(.text .text.*) }} \
                 {name} : {{ *({name}) }} \
                 /DISCARD/ : {{ *(.note.GNU-stack) }} }}\n"
            ),
        );
        let image = dir.path().join("s");
        uncached(bin.join("ld"))
            .args(["-T"])
            .arg(&script)
            .arg(option)
            .input_output(&obj, &image)
            .checked_as("bald notes link");
        assert_eq!(Command::new(&image).status().expect("run notes image").code(), Some(0));
        let notes = readelf(&["-n"], &image);
        assert!(notes.contains("AUD") && notes.contains("61 75 64 69 74 2d 6f 6b"), "lost script note: {notes}");
        assert!(notes.contains(generated), "lost generated note: {notes}");
        let sections = readelf(&["-S"], &image);
        let count = sections
            .lines()
            .filter(|line| line.split_once(']').is_some_and(|(_, rest)| rest.split_whitespace().next() == Some(name)))
            .count();
        assert_eq!(count, 2, "same-name output statements must stay distinct:\n{sections}");
    }
}

/// A script can put `.got.plt` beyond the +-2 GiB an `addis`/`ld` pair
/// reaches from the TOC: GNU ld refuses the call stubs rather than wrap them.
#[test]
fn gnu_ppc64_plt_slots_out_of_toc_reach_are_refused() {
    skip_unless!(tools_available(&["powerpc64le-linux-gnu-as", "powerpc64le-linux-gnu-ld"]));
    let dir = tempfile::tempdir().unwrap();
    let bin = bald_bin(dir.path(), &["ld"]);
    let mut objects = Vec::new();
    for (name, body) in [("p", ".globl puts\nputs: blr\n"), ("a", ".globl _start\n_start: bl puts\nnop\nblr\n")] {
        let source = write_fixture(dir.path().join(format!("{name}.s")), format!(".abiversion 2\n.text\n{body}"));
        let object = source.with_extension("o");
        Command::new("powerpc64le-linux-gnu-as").input_output(&source, &object).checked_as("assemble PPC64 fixture");
        objects.push(object);
    }
    let library = dir.path().join("libp.so");
    Command::new("powerpc64le-linux-gnu-ld").arg("-shared").input_output(&objects[0], &library).checked_as("library");
    for (far, plt) in [(true, "0x210000000"), (false, "0x10100000")] {
        let script = write_fixture(
            dir.path().join("far.ld"),
            format!(
                "SECTIONS {{ . = 0x10000000 + SIZEOF_HEADERS; .text : {{ *(.text) }} .got : {{ *(.got) }}\n\
                 . = {plt}; .plt : {{ *(.plt) }} }}\n"
            ),
        );
        let output = Command::new(bin.join("ld"))
            .args(["-flavor", "ld.bfd", "-T"])
            .arg(&script)
            .arg(&objects[1])
            .arg(&library)
            .arg("-o")
            .arg(dir.path().join("out"))
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.success(), !far, "{plt}: {stderr}");
        assert_eq!(stderr.contains("linkage table error"), far, "{stderr}");
    }
}

/// ld starts an ELFv1 executable with no entry symbol at `.opd` when it has
/// function descriptors, and otherwise at `.text`, as on other targets.
#[test]
fn gnu_ppc64_elfv1_without_descriptors_starts_at_text() {
    skip_unless!(tools_available(&["powerpc64-linux-gnu-as"]));
    let dir = tempfile::tempdir().unwrap();
    let bin = bald_bin(dir.path(), &["ld"]);
    let script =
        write_fixture(dir.path().join("t.ld"), "SECTIONS { .text 0x10000000 : { *(.text) } .data : { *(.data) } }\n");
    for (name, body, entry) in [
        ("text", ".text\nnop\nnop\n", 0x1000_0000),
        ("opd", ".section .opd,\"aw\"\n.p2align 3\n.quad 0\n.text\nnop\n", 0x1000_0008),
    ] {
        let source = write_fixture(dir.path().join(format!("{name}.s")), body);
        let object = source.with_extension("o");
        Command::new("powerpc64-linux-gnu-as")
            .arg("-a64")
            .input_output(&source, &object)
            .checked_as("assemble ELFv1 fixture");
        let out = dir.path().join(name);
        let output = Command::new(bin.join("ld"))
            .args(["-flavor", "ld.bfd", "-T"])
            .arg(&script)
            .arg(&object)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        let header = std::fs::read(&out).unwrap();
        assert_eq!(u64::from_be_bytes(header[24..32].try_into().unwrap()), entry, "{name}");
    }
}
