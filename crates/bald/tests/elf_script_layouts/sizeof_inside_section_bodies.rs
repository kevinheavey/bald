//! `SIZEOF` of the output section being described, queried from inside and
//! after its body, compared with GNU ld 2.44 and LLD.

use bald_test_support_base::elf_core::elf_x86_64_host;
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::elf_image::Image;
use bald_test_support_host_tools::gnu_ld;
use bald_test_support_lld::{Flavor, reference_lld_path};
use std::path::{Path, PathBuf};

const START: &str = ".text\n.global _start\n_start: mov $60,%eax; mov $23,%edi; syscall\n";

fn setup() -> Option<AsmLinks> {
    if !elf_x86_64_host() {
        eprintln!("skipping: needs an x86-64 Linux ELF host");
        return None;
    }
    if !gnu_ld().is_file() {
        eprintln!("skipping: GNU ld 2.44 is not available");
        return None;
    }
    let t = AsmLinks::new();
    t.obj("start", START);
    Some(t)
}

/// The reference linker or bald, under the GNU or LLD personality.
fn linker(t: &AsmLinks, lld: bool, reference: bool) -> PathBuf {
    match (reference, lld) {
        (true, true) => reference_lld_path(Flavor::LdLld),
        (true, false) => gnu_ld(),
        (false, true) => t.bald("ld.lld"),
        (false, false) => t.bald("ld.bfd"),
    }
}

fn link(t: &AsmLinks, linker: &Path, script: &str, flags: &[&str], objects: &[&str]) {
    t.write("script.ld", script);
    t.link_ok(linker, &[&["-T", "script.ld"], flags, objects].concat());
}

/// Section-relative values are compared, so INSERT's ordinary image base
/// does not affect this contract.
#[test]
fn sizeof_of_the_current_body_tracks_its_prefix() {
    let Some(t) = setup() else { return };
    t.obj("payload", ".section .payload,\"a\"\n.byte 0xaa\n");
    let names = ["before", "after_input", "after_align", "after_long", "outside", "previous"];
    for partial in [false, true] {
        for insert in [false, true] {
            let (prefix, address, advance) = if insert {
                ("", "", ". += 3;")
            } else {
                (".text 0x400000 : { *(.text) } ", "0x501003", ". = ALIGN(16);")
            };
            let script = format!(
                "SECTIONS {{ {prefix}.probe {address} : {{ before = SIZEOF(.probe); *(.payload) \
                 after_input = SIZEOF(.probe); {advance} after_align = SIZEOF(.probe); LONG(SIZEOF(.probe)); \
                 after_long = SIZEOF(.probe); previous = SIZEOF(.text); }} outside = SIZEOF(.probe); }}{}",
                if insert { " INSERT AFTER .text;" } else { "" }
            );
            let mut flags = Vec::new();
            if partial {
                flags.push("-r");
            }
            if insert {
                flags.push("-Ttext=0x400000");
            }
            for lld in [false, true] {
                let snapshots: Vec<_> = [true, false]
                    .into_iter()
                    .map(|reference| {
                        link(&t, &linker(&t, lld, reference), &script, &flags, &["start.o", "payload.o"]);
                        let image = Image::read(&t.path("out"));
                        let probe = image.sections.iter().find(|section| section.name == ".probe").unwrap();
                        let relative: Vec<i64> = names
                            .iter()
                            .map(|name| {
                                let symbol = t.symbol(name);
                                let value = u64::from_str_radix(&symbol[1], 16).unwrap() as i64;
                                value - if symbol[6] == "ABS" { 0 } else { probe.addr as i64 }
                            })
                            .collect();
                        (relative, probe.size, image.contents(probe).to_vec())
                    })
                    .collect();
                let why = format!("partial={partial} insert={insert} lld={lld}");
                if !lld {
                    assert_eq!(snapshots[1], snapshots[0], "{why}");
                    continue;
                }
                // LLD gives the size so far inside the body; Bald gives the
                // final size, as GNU ld does (LLD #107064).
                let (reference, size, contents) = &snapshots[0];
                assert_eq!((&snapshots[1].1, &snapshots[1].2), (size, contents), "{why}");
                assert_eq!(reference[..5], [0, 1, *size as i64 - 4, *size as i64, *size as i64], "{why} reference");
                assert_eq!(snapshots[1].0[..5], [*size as i64; 5], "{why}");
                assert_eq!(snapshots[1].0[5], reference[5], "{why}");
            }
        }
    }
}

/// A body that grows by its own final size (`. += SIZEOF(.probe)` inside
/// `.probe`) has no consistent layout. LLD reads the size so far there; Bald
/// reads the final size, as GNU ld does (LLD #107064), so it reports the
/// cycle in both personalities, fresh and with the relink cache.
#[test]
fn sizeof_controls_body_growth_and_cached_relinks() {
    let Some(t) = setup() else { return };
    let script = "SECTIONS { .text 0x400000 : { *(.text) } .probe 0x501003 : { before = SIZEOF(.probe); *(.payload) \
                  . += SIZEOF(.probe); doubled = SIZEOF(.probe); . = ALIGN(16); aligned = SIZEOF(.probe); } \
                  outside = SIZEOF(.probe); }";
    for personality in ["ld.lld", "ld.bfd"] {
        let bald = t.bald(personality);
        for padding in [0, 3, 0] {
            t.obj("payload", &format!(".section .payload,\"a\"\n.byte 0xaa\n.space {padding}\n"));
            t.write("script.ld", script);
            for incremental in [&["--incremental"][..], &[]] {
                let args = [&["-T", "script.ld"], incremental, &["start.o", "payload.o", "-o", "out"]].concat();
                let output = std::process::Command::new(&bald).current_dir(t.path("")).args(&args).output().unwrap();
                let stderr = String::from_utf8_lossy(&output.stderr);
                let why = format!("{personality} padding {padding} {incremental:?}");
                assert!(!output.status.success() && stderr.contains("does not settle"), "{why}: {stderr}");
                assert!(!stderr.contains("panicked"), "{why}: {stderr}");
            }
        }
    }
}

type Case = (&'static [bool], &'static str, &'static [(&'static str, u64)], &'static [(&'static str, u64)]);

/// LLD leaves forward sizes deferred in -r links, so the forward query runs
/// only in final links. Empty backend sections can report an aligned VMA
/// beyond dot.
#[test]
fn sizeof_respects_description_identity_and_empty_backend_sections() {
    let Some(t) = setup() else { return };
    let cases: [Case; 3] = [
        (
            &[false, true],
            ".probe 0x501003 : { first = SIZEOF(.probe); BYTE(1); } \
             .probe : { other = SIZEOF(.probe); BYTE(2); last = SIZEOF(.probe); }",
            &[("first", 0), ("other", 1), ("last", 1)],
            // The final size, also at the start of the body (LLD #107064).
            &[("first", 1)],
        ),
        (
            &[false],
            ".probe 0x501003 : { first = SIZEOF(.later); BYTE(1); last = SIZEOF(.later); } \
             .later : { BYTE(2); BYTE(3); BYTE(4); }",
            &[("first", 3), ("last", 3)],
            &[],
        ),
        (
            &[false, true],
            ".got 0x501003 : { first = SIZEOF(.got); last = SIZEOF(.got); }",
            &[("first", 0), ("last", 0)],
            &[],
        ),
    ];
    for (partials, body, expected, bald) in cases {
        let script = format!("SECTIONS {{ .text 0x400000 : {{ *(.text) }} {body} }}");
        for &partial in partials {
            for reference in [true, false] {
                let flags: &[&str] = if partial { &["-r"] } else { &[] };
                link(&t, &linker(&t, true, reference), &script, flags, &["start.o"]);
                for (name, value) in expected {
                    let value = (bald.iter().find(|(own, _)| !reference && own == name)).map_or(value, |(_, own)| own);
                    let symbol = t.symbol(name);
                    let why = format!("{body} partial={partial} reference={reference} {name}");
                    assert_eq!(u64::from_str_radix(&symbol[1], 16).unwrap(), *value, "{why}");
                    assert_eq!(symbol[6], "ABS", "{why}");
                }
            }
        }
    }
}
