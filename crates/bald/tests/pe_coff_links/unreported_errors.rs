//! Links that lld-link, `ld.lld -m i386pep` or GNU ld refuse or warn about,
//! and that once succeeded here without a word.

use crate::support::GNU_LD;
use bald_test_support_lld::{Flavor, reference_lld};
use bald_test_support_pe::pe::{P, assembler, run};
use std::path::Path;
use std::process::{Command, Output};

const MAIN: &str = ".text\n.globl mainCRTStartup\nmainCRTStartup: ret\n";
const MSVC: [&str; 4] = ["/nodefaultlib", "/subsystem:console", "/entry:mainCRTStartup", "/out:out.exe"];
const MINGW: [&str; 6] = ["-m", "i386pep", "-e", "mainCRTStartup", "-o", "out.exe"];

fn assemble(t: &P, name: &str, triple: &str, source: &str) {
    std::fs::write(t.path(&format!("{name}.s")), source).unwrap();
    run(assembler(triple).arg("-o").arg(t.path(name)).arg(t.path(&format!("{name}.s"))));
}

fn msvc(t: &P, name: &str, source: &str) {
    assemble(t, name, "x86_64-pc-windows-msvc", source);
}

fn mingw(t: &P, name: &str, source: &str) {
    assemble(t, name, "x86_64-w64-windows-gnu", source);
}

fn directives(text: &str) -> String {
    format!("{MAIN}.section .drectve,\"yn\"\n.ascii \"{}\"\n", text.replace('"', "\\\""))
}

fn output(t: &P, mut command: Command, args: &[&str]) -> (Output, String) {
    let output = command.current_dir(t.dir.path()).args(args).output().unwrap();
    let text = String::from_utf8_lossy(&output.stderr).into_owned();
    (output, text)
}

/// Bald and the reference LLD of the same name.
fn both(t: &P, flavor: Flavor) -> [Command; 2] {
    [bald(t, if flavor == Flavor::LldLink { "lld-link" } else { "ld.lld" }), reference_lld(flavor)]
}

fn bald(t: &P, name: &str) -> Command {
    let mut command = Command::new(bald_test_support_base::bald_as(t.dir.path(), name));
    command.arg("--no-fork");
    command
}

/// Bald's GNU ld, and GNU ld itself where it is installed.
fn both_gnu(t: &P) -> Vec<Command> {
    let reference = Path::new(GNU_LD).is_file().then(|| Command::new(GNU_LD));
    std::iter::once(bald(t, "ld.bfd")).chain(reference).collect()
}

#[test]
fn drectve_options_with_a_missing_or_superfluous_value_are_errors() {
    let Some(t) = P::with_tools() else { return };
    let refused = [
        "/include",
        "/export",
        "/alternatename",
        "/defaultlib",
        "/failifmismatch",
        "/manifestdependency",
        "/exclude-symbols",
        "/guardsym",
        "/aligncomm",
        "/release:no",
        "/editandcontinue:x",
        "/throwingnew:",
        "/inferasanlibs:x",
        "/inferasanlibs:yes",
    ];
    for (index, option) in refused.into_iter().enumerate() {
        let object = format!("{index}.obj");
        msvc(&t, &object, &directives(option));
        for command in both(&t, Flavor::LldLink) {
            let (result, text) = output(&t, command, &[&MSVC[..], &[&object]].concat());
            assert!(!result.status.success(), "{option}");
            assert!(text.contains(&format!("{option} is not allowed in .drectve ({object})")), "{option}: {text}");
        }
    }
    msvc(&t, "ok.obj", &directives("/release /editandcontinue /throwingnew /inferasanlibs:no"));
    msvc(&t, "empty.obj", &directives("/defaultlib:"));
    for command in both(&t, Flavor::LldLink) {
        let (result, text) = output(&t, command, &[&MSVC[..], &["ok.obj"]].concat());
        assert!(result.status.success() && text.is_empty(), "{text}");
    }
    // `/nodefaultlib` suppresses the library with no name too.
    for (args, succeeds) in [(&MSVC[..], true), (&MSVC[1..], false)] {
        for command in both(&t, Flavor::LldLink) {
            let (result, text) = output(&t, command, &[args, &["empty.obj"]].concat());
            assert_eq!(result.status.success(), succeeds, "{text}");
        }
    }
}

/// Microsoft's ARM64EC C runtime (`tlsdyn.obj`) has this directive, so every
/// C++ program linked with it needs it accepted.
#[test]
fn a_drectve_same_address_is_for_arm64ec_objects() {
    let Some(t) = P::with_tools() else { return };
    let source = ".text\n.globl func\nfunc: ret\n.section .drectve, \"yn\"\n.ascii \" /arm64xsameaddress:func\"\n";
    for (machine, warning) in [("arm64ec", ""), ("arm64", "is not allowed in non-ARM64EC files")] {
        let triple = if machine == "arm64" { "aarch64-windows-msvc" } else { "arm64ec-windows-msvc" };
        let object = t.assemble(machine, triple, source);
        for command in both(&t, Flavor::LldLink) {
            let machine = format!("/machine:{machine}");
            let args = [&machine, "/dll", "/noentry", "/nodefaultlib", object.to_str().unwrap()];
            let (result, text) = output(&t, command, &args);
            assert!(result.status.success(), "{machine}: {text}");
            assert_eq!(text.contains("sameaddress"), !warning.is_empty(), "{machine}: {text}");
            assert!(text.contains(warning), "{machine}: {text}");
        }
    }
}

#[test]
fn drectve_common_alignments_are_checked_without_commons() {
    let Some(t) = P::with_extra_tools(&["llvm-nm"]) else { return };
    for (index, value) in ["", "x", "x,", "x,y", "x,08", "x,+5", ",5"].into_iter().enumerate() {
        let object = format!("{index}.obj");
        msvc(&t, &object, &directives(&format!("/aligncomm:{value}")));
        for command in both(&t, Flavor::LldLink) {
            let (result, text) = output(&t, command, &[&MSVC[..], &[&object]].concat());
            assert!(!result.status.success(), "{value}");
            assert!(text.contains(&format!("/aligncomm: invalid argument: {value}")), "{value}: {text}");
        }
    }
    // LLVM's radixes and a negative or large logarithm link, with a common or not.
    for (index, value) in ["0X5", "0b11", "0o5", "-1", "40"].into_iter().enumerate() {
        for common in ["", ".comm here,4,2\n"] {
            let object = format!("radix{index}.obj");
            msvc(&t, &object, &(directives(&format!("/aligncomm:here,{value}")) + common));
            for command in both(&t, Flavor::LldLink) {
                let (result, text) = output(&t, command, &[&MSVC[..], &[&object]].concat());
                assert!(result.status.success(), "{value}: {text}");
            }
        }
    }
    // GNU ld warns of one it cannot parse, and links the common.
    mingw(&t, "unparsed.o", &(directives("-aligncomm:here") + ".comm here,4,2\n"));
    for command in both_gnu(&t) {
        let (result, text) = output(&t, command, &[&MINGW[..], &["unparsed.o"]].concat());
        assert!(result.status.success() && text.contains("unrecognized"), "{text}");
    }
    // It reads a sign, which lld-link refuses above.
    mingw(&t, "sign.o", &(directives("-aligncomm:here,+5") + ".comm first,4,2\n.comm here,4,2\n"));
    for command in both_gnu(&t) {
        let (result, text) = output(&t, command, &[&MINGW[..], &["sign.o"]].concat());
        assert!(result.status.success() && text.is_empty(), "{text}");
        let symbols = run(Command::new("llvm-nm").arg(t.path("out.exe")));
        let here = symbols.lines().find(|line| line.ends_with(" here")).unwrap();
        let address = u64::from_str_radix(here.split(' ').next().unwrap(), 16).unwrap();
        assert_eq!(address % 32, 0, "{symbols}");
    }
    let source = directives("-aligncomm:\"here\",4 -aligncomm:\"gone\",4") + ".comm here,4,2\n";
    msvc(&t, "gone.obj", &source);
    mingw(&t, "gone.o", &source);
    for (flavor, args, object) in [(Flavor::LldLink, &MSVC[..], "gone.obj"), (Flavor::LdLld, &MINGW[..], "gone.o")] {
        for command in both(&t, flavor) {
            let (result, text) = output(&t, command, &[args, &[object]].concat());
            assert!(result.status.success(), "{text}");
            assert!(text.contains("/aligncomm symbol gone not found"), "{text}");
            assert!(!text.contains("here"), "{text}");
        }
    }
}

#[test]
fn an_image_whose_inputs_name_no_machine_warns() {
    let Some(t) = P::with_tools() else { return };
    // An empty resource, which starts every .res file, and one RCDATA.
    let mut res = vec![0u8; 32];
    res[4] = 32;
    res[8..12].copy_from_slice(&[0xff, 0xff, 0, 0]);
    res[12..16].copy_from_slice(&[0xff, 0xff, 0, 0]);
    let mut data = res.clone();
    (data[0], data[10], data[14]) = (4, 10, 1);
    res.extend_from_slice(&data);
    res.extend_from_slice(b"data");
    std::fs::write(t.path("r.res"), res).unwrap();
    std::fs::write(t.path("d.def"), "LIBRARY d\nEXPORTS\nf\n").unwrap();
    msvc(&t, "a.obj", MAIN);
    let warning = "/machine is not specified. x64 is assumed";
    let dll = ["/dll", "/noentry", "/out:r.dll"];
    for (inputs, warns) in [
        (&["r.res"][..], true),
        (&["/def:d.def"], true),
        (&["r.res", "/machine:x64"], false),
        (&["r.res", "a.obj"], false),
    ] {
        for command in both(&t, Flavor::LldLink) {
            let (result, text) = output(&t, command, &[&dll[..], inputs].concat());
            assert!(result.status.success(), "{inputs:?}: {text}");
            assert_eq!(text.contains(warning), warns, "{inputs:?}: {text}");
        }
    }
    for command in both(&t, Flavor::LldLink) {
        assert!(!output(&t, command, &[&dll[..], &["r.res", "/wx"]].concat()).0.status.success());
    }
}

#[test]
fn a_debug_section_without_room_for_its_signature_is_an_error() {
    let Some(t) = P::with_tools() else { return };
    msvc(&t, "short.obj", &format!("{MAIN}.section .debug$S,\"dr\"\n.byte 4, 0\n"));
    msvc(&t, "none.obj", &format!("{MAIN}.section .debug$S,\"dr\"\n"));
    for (object, succeeds) in [("short.obj", false), ("none.obj", true)] {
        for command in both(&t, Flavor::LldLink) {
            let (result, text) = output(&t, command, &[&MSVC[..], &["/debug", object]].concat());
            assert_eq!(result.status.success(), succeeds, "{object}: {text}");
            assert_eq!(text.contains("the section is too short: .debug$S"), !succeeds, "{object}: {text}");
        }
    }
}

/// A relink patches the PDB in place. The patch dropped what reading the
/// changed object's records warned about.
#[test]
fn a_relink_repeats_the_warnings_of_a_changed_objects_debug_records() {
    let Some(t) = P::with_tools() else { return };
    msvc(&t, "a.obj", MAIN);
    let link = || {
        let (result, text) =
            output(&t, bald(&t, "lld-link"), &[&MSVC[..], &["/debug", "/incremental", "a.obj", "b.obj"]].concat());
        assert!(result.status.success(), "{text}");
        text
    };
    let object = |signature: u32| format!(".text\n.globl f\nf: ret\n.section .debug$S,\"dr\"\n.long {signature}\n");
    msvc(&t, "b.obj", &object(4));
    assert!(!link().contains("unknown signature"));
    msvc(&t, "b.obj", &object(5));
    for _ in 0..2 {
        let text = link();
        assert!(text.contains("b.obj: ignoring a .debug$S section of unknown signature 0x5"), "{text}");
    }
}

/// Only a local symbol of a section the link leaves out may be referred to:
/// a global one is undefined, unless another object defines it.
#[test]
fn mingw_references_to_globals_of_removed_sections_are_undefined() {
    let Some(t) = P::with_tools() else { return };
    let source = |global: &str| {
        format!(
            ".text\n.globl mainCRTStartup\nmainCRTStartup:\nleaq gone(%rip), %rax\nret\n\
             .section .gone,\"n\"\n{global}\ngone: .quad 1\n"
        )
    };
    mingw(&t, "global.o", &source(".globl gone"));
    mingw(&t, "local.o", &source(""));
    mingw(&t, "other.o", ".text\nnop\n.globl gone\ngone: ret\n");
    let commands = || both(&t, Flavor::LdLld).into_iter().chain(both_gnu(&t));
    for command in commands() {
        let (result, text) = output(&t, command, &[&MINGW[..], &["global.o"]].concat());
        assert!(!result.status.success());
        assert!(text.contains("undefined") && text.contains("gone"), "{text}");
    }
    for inputs in [&["local.o"][..], &["global.o", "other.o"]] {
        for command in commands() {
            let (result, text) = output(&t, command, &[&MINGW[..], inputs].concat());
            assert!(result.status.success(), "{inputs:?}: {text}");
        }
    }
    // `leaq` reaches the other object's definition.
    output(&t, bald(&t, "ld.bfd"), &[&MINGW[..], &["global.o", "other.o"]].concat());
    let (address, text) = bald_test_support_pe::pe::pe_section(&t.path("out.exe"), b".text");
    let displacement = i32::from_le_bytes(text[3..7].try_into().unwrap());
    let target = usize::try_from(7 + displacement).unwrap();
    assert_eq!(text[target - 1..=target], [0x90, 0xc3], "{address:#x}: {text:02x?}");
}

#[test]
fn ld_lld_warns_about_the_duplicates_it_allows() {
    let Some(t) = P::with_tools() else { return };
    mingw(&t, "a.o", &format!("{MAIN}.globl f\nf: ret\n"));
    mingw(&t, "b.o", ".text\n.globl f\nf: ret\n");
    let args = [&MINGW[..], &["--allow-multiple-definition", "a.o", "b.o"]].concat();
    for command in both(&t, Flavor::LdLld) {
        let (result, text) = output(&t, command, &args);
        assert!(result.status.success(), "{text}");
        assert!(text.contains("warning: duplicate symbol"), "{text}");
    }
    // GNU ld keeps the first without a word.
    for command in both_gnu(&t) {
        let (result, text) = output(&t, command, &args);
        assert!(result.status.success() && text.is_empty(), "{text}");
    }
}

/// `ld.lld -m i386pep` dropped the dependency without a word.
#[test]
fn a_manifest_dependency_makes_a_manifest_in_ld_lld_too() {
    let Some(t) = P::with_tools() else { return };
    mingw(&t, "d.o", &directives("/manifestdependency:name='x'"));
    mingw(&t, "a.o", MAIN);
    let manifest = t.path("out.exe.manifest");
    for (inputs, written) in [
        (&["d.o"][..], true),
        (&["a.o", "--Xlink=/manifestdependency:name='x'"], true),
        (&["a.o"], false),
        (&["d.o", "--Xlink=/manifest:no"], false),
    ] {
        for command in both(&t, Flavor::LdLld) {
            let (result, text) = output(&t, command, &[&MINGW[..], inputs].concat());
            assert!(result.status.success(), "{inputs:?}: {text}");
            let xml = std::fs::read_to_string(&manifest).unwrap_or_default();
            assert_eq!(xml.contains("name='x'"), written, "{inputs:?}: {xml}");
            let _ = std::fs::remove_file(&manifest);
        }
    }
}

#[test]
fn gnu_ld_warns_about_drectve_values_it_cannot_parse() {
    let Some(t) = P::with_tools() else { return };
    let object = |text: &str| directives(text) + ".text\n.globl f\nf: ret\n";
    for (index, (text, warns)) in [
        ("-export:f", false),
        ("-export:f,data", false),
        ("-export:f @3 NONAME", false),
        ("-export:\"f\"", false),
        ("-stack:0x200000,4096 -heap:4096", false),
        ("-aligncomm:\"x\",4", false),
        ("-exclude-symbols:a,b -exclude-symbols:c", false),
        ("-attr:mydata READ", false),
        ("junk", true),
        ("-export", true),
        ("-export:f,@3", true),
        ("-export:f=", true),
        ("-export:f,,data", true),
        ("-stack:junk", true),
        ("-heap:5 junk", true),
        ("-attr:.text,rwx", true),
        ("-aligncomm:x", true),
        ("-aligncomm:x,junk", true),
        ("-exclude-symbols:a,,b", true),
        ("- -export:f", true),
    ]
    .into_iter()
    .enumerate()
    {
        let name = format!("{index}.o");
        mingw(&t, &name, &object(text));
        for command in both_gnu(&t) {
            let (result, stderr) = output(&t, command, &[&MINGW[..], &[&name]].concat());
            assert!(result.status.success(), "{text}: {stderr}");
            assert_eq!(!stderr.is_empty(), warns, "{text}: {stderr}");
            assert!(!warns || stderr.contains("unrecognized") || stderr.contains("corrupt .drectve"), "{stderr}");
        }
    }
}

#[test]
fn a_gnu_def_file_has_one_comma_between_attributes() {
    let Some(t) = P::with_tools() else { return };
    mingw(&t, "a.o", MAIN);
    for (export, succeeds) in [("mainCRTStartup, data, private", true), ("mainCRTStartup,, data", false)] {
        std::fs::write(t.path("x.def"), format!("EXPORTS\n{export}\n")).unwrap();
        for command in both_gnu(&t) {
            let (result, text) = output(&t, command, &[&MINGW[..], &["-shared", "a.o", "x.def"]].concat());
            assert_eq!(result.status.success(), succeeds, "{export}: {text}");
        }
    }
}

#[test]
fn gnu_pe_links_check_the_options_elf_links_check() {
    let Some(t) = P::with_tools() else { return };
    mingw(&t, "a.o", MAIN);
    for (options, succeeds, message) in [
        (&["-f", "x"][..], false, "-f may not be used without -shared"),
        (&["-F", "x"], false, "-F may not be used without -shared"),
        (&["-Ttext-segment=junk"], false, ""),
        (&["-Ttext-segment", "0x"], false, ""),
        (&["-Ttext-segment=0x1000"], true, ""),
        (&["-EB"], true, "could not find any targets that match endianness requirement"),
        (&["--file-alignment", "0x2000"], true, "file alignment > section alignment"),
        (&["--section-alignment", "0x100"], true, "file alignment > section alignment"),
        (&["--image-base=0x1ffffffffffffffff"], true, "section below image base"),
        (&["--image-base=0xffffffffffff0000"], true, ""),
        (&["--file-alignment", "0x2000", "--section-alignment", "0x2000"], true, ""),
    ] {
        for command in both_gnu(&t) {
            let (result, text) = output(&t, command, &[&MINGW[..], options, &["a.o"]].concat());
            assert_eq!(result.status.success(), succeeds, "{options:?}: {text}");
            assert!(text.contains(message), "{options:?}: {text}");
            assert_eq!(text.is_empty(), succeeds && message.is_empty(), "{options:?}: {text}");
        }
    }
}

#[test]
fn a_call_graph_file_naming_no_symbol_warns() {
    let Some(t) = P::with_tools() else { return };
    let source = format!("{MAIN}.globl f\nf: ret\n");
    msvc(&t, "a.obj", &source);
    mingw(&t, "a.o", &source);
    std::fs::write(t.path("cg"), "mainCRTStartup f 5\ngone f 5\n").unwrap();
    let file = "/call-graph-ordering-file:cg";
    let xlink = format!("--Xlink={file}");
    for (flavor, args, warns) in [
        (Flavor::LldLink, [&MSVC[..], &["a.obj", file]].concat(), true),
        (Flavor::LldLink, [&MSVC[..], &["a.obj", file, "/ignore:4037"]].concat(), false),
        (Flavor::LdLld, [&MINGW[..], &["a.o", &xlink]].concat(), true),
    ] {
        for command in both(&t, flavor) {
            let (result, text) = output(&t, command, &args);
            assert!(result.status.success(), "{text}");
            assert_eq!(text.contains("no such symbol: gone"), warns, "{text}");
            assert_eq!(text.is_empty(), !warns, "{text}");
        }
    }
}

#[test]
fn malformed_include_globs_are_errors() {
    let Some(t) = P::with_tools() else { return };
    msvc(&t, "a.obj", MAIN);
    mingw(&t, "a.o", MAIN);
    for (glob, succeeds) in [("[a", false), ("a\\", false), ("[z-a]", false), ("zz*", true), ("a]", true)] {
        let options = [format!("/includeglob:{glob}"), format!("--undefined-glob={glob}")];
        for (flavor, args) in [
            (Flavor::LldLink, [&MSVC[..], &["a.obj", &options[0]]].concat()),
            (Flavor::LdLld, [&MINGW[..], &["a.o", &options[1]]].concat()),
        ] {
            for command in both(&t, flavor) {
                let (result, text) = output(&t, command, &args);
                assert_eq!(result.status.success(), succeeds, "{glob}: {text}");
                assert_eq!(text.contains("invalid glob pattern"), !succeeds, "{glob}: {text}");
            }
        }
    }
}
