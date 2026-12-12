#![cfg(not(windows))]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_base::{bald_as, bald_bfd_executable};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;
use std::process::Command;

#[test]
fn ordinary_groups_survive_gc_and_partial_links_without_deduplication() {
    let Some(mut t) = TestDir::x86_64() else { return };
    // Equal signatures do not make ordinary groups interchangeable.
    for (file, name, value) in [("a.s", "_start", 42), ("b.s", "other", 77)] {
        t.compile(
            file,
            &format!(
                ".section .text.item,\"axG\",@progbits,sig\n\
             .globl {name}\n{name}: ret\n\
             .section .data.item,\"awG\",@progbits,sig\n\
             .globl data_{name}\ndata_{name}: .long {value}\n"
            ),
            &[],
        );
    }
    let partial = t.link_ok(&["-r"]);
    let groups = readelf_stdout(&["-gW"], &partial);
    assert_eq!(groups.matches("group section").count(), 2, "{groups}");
    assert!(!groups.contains("COMDAT"), "{groups}");
    let sections = readelf_stdout(&["-SW"], &partial);
    for name in [".text.item", ".data.item"] {
        let members: Vec<_> = sections.lines().filter(|line| line.contains(name)).collect();
        assert_eq!(members.len(), 2, "{sections}");
        assert!(
            members.iter().all(|line| line.split_whitespace().any(|flags| flags == "AXG" || flags == "WAG")),
            "{sections}"
        );
    }
    // Test both direct links and a second linker consuming our partial.
    for (name, linker, inputs) in [
        ("direct", bald_bfd_executable(), t.objects.clone()),
        ("partial", bald_bfd_executable(), vec![partial.clone()]),
        ("gnu-consumer", "ld".into(), vec![partial.clone()]),
    ] {
        let exe = t.path(name);
        Command::new(linker)
            .args(["--gc-sections", "-u", "other"])
            .args(inputs)
            .arg("-o")
            .arg(&exe)
            .checked_as("group link");
        let symbols = readelf_stdout(&["-sW"], &exe);
        for symbol in ["data__start", "data_other"] {
            assert!(symbols.lines().any(|line| line.ends_with(symbol)), "{name}: {symbols}");
        }
    }
}

#[test]
fn partial_links_preserve_section_symbol_signatures() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.compile("group.s", ".section .text.f,\"axG\",@progbits,.text.f,comdat\n.globl f\nf: ret\n", &[]);
    let partial = t.link_ok(&["-r"]);
    let groups = readelf_stdout(&["-gW"], &partial);
    assert!(groups.contains("COMDAT") && groups.contains(".text.f"), "{groups}");
    Command::new("ld")
        .arg("-r")
        .arg(partial)
        .arg("-o")
        .arg(t.path("second.o"))
        .checked_as("GNU consumes section-signature group");
}

/// A `-r` script that gathers `.text.*` into `.text`: GNU ld leaves a COMDAT
/// member unclaimed, its own grouped section, so a later link that already
/// has the group drops only it; ld.lld merges it, and `.text` joins the group.
#[test]
fn scripted_partial_links_keep_comdat_members_apart_as_gnu_ld_does() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.compile(
        "main.s",
        ".text\n.globl main\nmain: call inl\n\
         .section .text.inl,\"axG\",@progbits,inl,comdat\n.weak inl\ninl: ret\n",
        &[],
    );
    let script = write_fixture(t.path("r.ld"), "SECTIONS { .text : { *(.text .text.*) } }\n");
    let lld = bald_as(t.dir.path(), "ld.lld");
    for (linker, kept) in [(bald_bfd_executable(), true), (lld, false), ("ld".into(), true)] {
        let partial = t.path("partial.o");
        Command::new(&linker)
            .env("BALD_CACHE", "0")
            .args(["-r", "-T"])
            .arg(&script)
            .args(&t.objects)
            .arg("-o")
            .arg(&partial)
            .checked_as("scripted partial link");
        let sections = readelf_stdout(&["-SW"], &partial);
        let flags = |name: &str| {
            sections.lines().find_map(|line| {
                let fields: Vec<_> = line.split_once(']')?.1.split_whitespace().collect();
                (fields[0] == name).then(|| fields[6].to_string())
            })
        };
        let groups = readelf_stdout(&["-gW"], &partial);
        if kept {
            assert_eq!(flags(".text").as_deref(), Some("AX"), "{linker:?}: {sections}");
            assert_eq!(flags(".text.inl").as_deref(), Some("AXG"), "{linker:?}: {sections}");
            assert!(groups.contains(".text.inl"), "{linker:?}: {groups}");
        } else {
            assert_eq!(flags(".text").as_deref(), Some("AXG"), "{linker:?}: {sections}");
            assert_eq!(flags(".text.inl"), None, "{linker:?}: {sections}");
        }
    }
}

#[test]
fn linkonce_sections_dedupe_against_single_member_comdat_groups() {
    let Some(mut t) = TestDir::x86_64() else { return };
    // Old glibc i386 crti.o's thunk in `.gnu.linkonce.t.*`, against GCC's
    // COMDAT copy of it.
    let thunk = "__x86.get_pc_thunk.bx";
    let group = t.obj(
        "group.s",
        &format!(
            ".section .text.{thunk},\"axG\",@progbits,{thunk},comdat\n\
             .globl {thunk}\n.hidden {thunk}\n{thunk}: mov $1,%eax\n ret\n\
             .text\n.globl _start\n_start: call {thunk}\n call thunk2\n\
             mov %eax,%ebx\n mov $1,%eax\n int $0x80\n"
        ),
        &["-m32"],
    );
    let linkonce = t.obj(
        "linkonce.s",
        &format!(
            ".section .gnu.linkonce.t.{thunk},\"ax\",@progbits\n\
             .globl {thunk}\n.hidden {thunk}\n{thunk}: mov $2,%eax\n ret\n\
             .text\n.globl thunk2\nthunk2: call {thunk}\n ret\n"
        ),
        &["-m32"],
    );
    let lld = bald_as(t.dir.path(), "ld.lld");
    for linker in [bald_bfd_executable(), lld] {
        // The first copy wins, either way round, as in GNU ld and ld.lld.
        for (inputs, code) in [([&group, &linkonce], 1), ([&linkonce, &group], 2)] {
            let exe = t.path("thunk");
            Command::new(&linker)
                .env("BALD_CACHE", "0")
                .args(["-m", "elf_i386"])
                .args(inputs)
                .arg("-o")
                .arg(&exe)
                .checked_as("linkonce against a group");
            let status = match Command::new(&exe).status() {
                Ok(status) => status,
                Err(error) if error.raw_os_error() == Some(8) => {
                    match Command::new("qemu-i386-static").arg(&exe).status() {
                        Ok(status) => status,
                        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                            eprintln!("skipping i386 execution: kernel and qemu unavailable");
                            continue;
                        }
                        Err(error) => panic!("run i386 image: {error}"),
                    }
                }
                Err(error) => panic!("run linked image: {error}"),
            };
            assert_eq!(status.code(), Some(code), "{linker:?}");
        }
    }
}
