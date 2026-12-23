//! TLS symbol identity and SHF_EXCLUDE sections, with their groups, `KEEP`
//! and `SHF_LINK_ORDER` dependents, through `-r` and final links, against
//! GNU ld 2.44 and LLD.

use bald_test_support_base::elf_core::elf_x86_64_host;
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::elf_image::{Image, PT_TLS};
use bald_test_support_host_tools::{gnu_ld, have};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

fn setup() -> Option<AsmLinks> {
    if !elf_x86_64_host() || !have(&["clang"]) {
        eprintln!("skipping: needs clang on an x86-64 Linux ELF host");
        return None;
    }
    if !gnu_ld().is_file() {
        eprintln!("skipping: GNU ld 2.44 is not available");
        return None;
    }
    Some(AsmLinks::new())
}

/// (reference, bald) for GNU ld and LLD.
fn pairs(t: &AsmLinks) -> [(PathBuf, PathBuf); 2] {
    let [gnu, lld, bald_gnu, bald_lld] = t.gnu_lld_and_bald();
    [(gnu, bald_gnu), (lld, bald_lld)]
}

/// `t`'s value as a TLS-block coordinate when it lies in a section of an
/// image with a TLS segment, with its size, type and binding.
fn tls_identity(image: &Image) -> (u64, u64, u8, u8) {
    let symbol = image.symbol_record("t");
    let mut value = symbol.value;
    let tls = image.segments.iter().find(|segment| segment.kind == PT_TLS);
    if let (Some(section), Some(tls)) = (image.sections.get(usize::from(symbol.shndx)), tls) {
        value = value.wrapping_sub(section.addr).wrapping_add(tls.vaddr);
    }
    (value, symbol.size, symbol.kind, symbol.bind)
}

#[test]
fn tls_section_identity_through_partial_links() {
    let Some(t) = setup() else { return };
    for source in [
        ".section .tdata,\"awT\",@progbits\n.globl t\n.type t,@tls_object\nt:.quad 17\n",
        ".section .tbss,\"awT\",@nobits\n.globl t\n.type t,@tls_object\nt:.zero 0\n",
        ".data\n.globl t\n.type t,@tls_object\nt:.quad 17\n",
        ".data\n.globl t\n.type t,@tls_object\nt:.quad 17\n.section .tdata,\"awT\",@progbits\n.quad 19\n",
        ".globl t\n.type t,@tls_object\n.set t,123\n",
    ] {
        let obj = t.obj("tls", source);
        for partial in [false, true] {
            for (reference, bald) in pairs(&t) {
                let results = [&reference, &bald].map(|linker| {
                    let mut input = obj.as_str();
                    if partial {
                        if !t.link_to(linker, "part.o", &["-r", &obj], false).status.success() {
                            return None;
                        }
                        input = "part.o";
                    }
                    let linked = t.link(linker, &["-shared", input]).status.success();
                    linked.then(|| tls_identity(&Image::read(&t.path("out"))))
                });
                assert_eq!(results[0], results[1], "{source:?} partial {partial} {}", bald.display());
            }
        }
    }
}

/// The `.omit` and `.linked` sections `linker` keeps, when the link succeeds.
fn kept(t: &AsmLinks, linker: &Path, args: &[&str]) -> Option<BTreeSet<String>> {
    if !t.link(linker, args).status.success() {
        return None;
    }
    let image = Image::read(&t.path("out"));
    Some(
        image
            .sections
            .iter()
            .map(|section| section.name.clone())
            .filter(|name| name == ".omit" || name == ".linked")
            .collect(),
    )
}

#[test]
fn excluded_groups_follow_keep_and_partial_links() {
    let Some(t) = setup() else { return };
    t.write("exclude.ld", "SECTIONS { .text : { *(.text) } .omit : { KEEP(*(.omit)) } }");
    for grouped in [false, true] {
        let (flags, group) = if grouped { ("aGe", ",signature,comdat") } else { ("ae", "") };
        let obj = t.obj(
            "exclude",
            &format!(
                ".text\n.globl _start\n_start:ret\n.section .omit,\"{flags}\",@progbits{group}\n\
                 .globl hidden\nhidden:.quad 0x76543210\n"
            ),
        );
        for (partial, keep) in [(false, false), (false, true), (true, false), (true, true)] {
            let mut args = Vec::new();
            if partial {
                args.push("-r");
            }
            if keep {
                args.extend(["-T", "exclude.ld"]);
            }
            args.push(&obj);
            for (reference, bald) in pairs(&t) {
                let results =
                    [&reference, &bald].map(|linker| kept(&t, linker, &args).map(|kept| kept.contains(".omit")));
                assert_eq!(results[0], results[1], "grouped {grouped} {args:?} {}", bald.display());
            }
        }
    }
}

#[test]
fn excluded_sections_follow_link_order_and_retained_relocations() {
    let Some(t) = setup() else { return };
    for referenced in [false, true] {
        let obj = t.obj(
            "exclude-order",
            &format!(
                ".text\n.globl _start\n_start:ret\n.data\n{}.section .omit,\"ae\",@progbits\n.globl hidden\nhidden:.quad 17\n\
                 .section .linked,\"ao\",@progbits,.omit\n.quad 23\n",
                if referenced { ".quad hidden\n" } else { ".quad 0\n" }
            ),
        );
        for flags in [&[][..], &["-shared"], &["-r"], &["--gc-sections"]] {
            let args = [flags, &[obj.as_str()]].concat();
            for (personality, (reference, bald)) in pairs(&t).iter().enumerate() {
                let results = [reference, bald].map(|linker| {
                    let sections = kept(&t, linker, &args)?;
                    if flags == ["-r"] && sections.contains(".linked") {
                        let image = Image::read(&t.path("out"));
                        let link = image.expect(".linked").link as usize;
                        assert_eq!(image.sections[link].name, ".omit", "{}", linker.display());
                    }
                    Some(sections)
                });
                if referenced && flags == ["-shared"] && personality == 0 {
                    assert_eq!(results, [Some(BTreeSet::new()), None], "{}", bald.display());
                } else {
                    assert_eq!(results[0], results[1], "referenced {referenced} {flags:?} {}", bald.display());
                }
            }
        }
    }
}

/// `--icf` over mergeable data and links of 8,192 sections classify sections
/// before --gc-sections has dropped any, and refused a dead section whose
/// SHF_LINK_ORDER target is excluded.
#[test]
fn early_classification_accepts_collected_metadata_of_excluded_sections() {
    let Some(t) = setup() else { return };
    let (reference, bald) = pairs(&t)[1].clone();
    for live in [false, true] {
        let obj = t.obj(
            "exclude-early",
            &format!(
                ".text\n.globl _start\n_start:ret\n.quad text{}\n\
                 .section .rodata.str1.1,\"aMS\",@progbits,1\ntext:.string \"text\"\n\
                 .section .omit,\"ae\",@progbits\n.quad 17\n\
                 .section .linked,\"ao\",@progbits,.omit\nlinked:.quad 23\n",
                if live { "\n.quad linked" } else { "" }
            ),
        );
        let args = ["--gc-sections", "--icf=all", &obj];
        let results = [&reference, &bald].map(|linker| kept(&t, linker, &args));
        assert_eq!(results, if live { [None, None] } else { [const { Some(BTreeSet::new()) }; 2] }, "live {live}");
    }
}

#[test]
fn excluded_debug_sections_follow_strip_options_through_partial_links() {
    let Some(t) = setup() else { return };
    let obj = t.obj(
        "debug",
        ".text\n.globl f\nf: ret\n.section .debug_info.dwo,\"e\",@progbits\n.byte 42\n\
         .section .gnu.debuglto_.debug_info,\"e\",@progbits\n.byte 43\n.section .excluded,\"e\",@progbits\n.byte 44\n",
    );
    let probed = [".debug_info.dwo", ".gnu.debuglto_.debug_info", ".excluded"];
    for strip in [&[][..], &["-S"], &["-s"]] {
        let args = [&["-r"][..], strip, &[obj.as_str()]].concat();
        let kept = [gnu_ld(), t.bald("ld.bfd")].map(|linker| {
            t.link_ok(&linker, &args);
            let image = Image::read(&t.path("out"));
            image
                .sections
                .iter()
                .map(|section| section.name.clone())
                .filter(|name| probed.contains(&name.as_str()))
                .collect::<BTreeSet<_>>()
        });
        assert_eq!(kept[0], kept[1], "{strip:?}");
        assert!(kept[1].contains(".excluded"), "{strip:?}");
        assert_eq!(kept[1].contains(".debug_info.dwo"), strip.is_empty(), "{strip:?}");
    }
}

/// GNU ld 2.44 and LLD copy each input's `.llvm_addrsig` (an SHF_EXCLUDE
/// table) into a `-r` output unchanged, one table after another, with
/// `sh_link` 0: its symbol indexes no longer name the output's symbols, so a
/// later LLD `--icf=safe` link warns that it ignores the table.
#[test]
fn partial_links_keep_address_significance_tables_unlinked() {
    let Some(t) = setup() else { return };
    let first = t.obj("sig1", ".text\n.globl f\nf: ret\n.globl g\ng: ret\n.addrsig\n.addrsig_sym g\n");
    let second = t.obj("sig2", ".text\n.globl h\nh: ret\n.addrsig\n.addrsig_sym h\n");
    for (personality, (reference, bald)) in pairs(&t).iter().enumerate() {
        let results = [reference, bald].map(|linker| {
            t.link_to_ok(linker, "part.o", &["-r", &first, &second], false);
            let image = Image::read(&t.path("part.o"));
            let table = image.expect(".llvm_addrsig");
            let table = (table.kind, table.flags, table.link, image.contents(table).to_vec());
            let icf = (personality == 1).then(|| {
                let output = t.link(linker, &["--icf=safe", "-e", "f", "part.o"]);
                assert!(output.status.success(), "{}", linker.display());
                String::from_utf8_lossy(&output.stderr).contains("SHT_LLVM_ADDRSIG [index")
            });
            (table, icf)
        });
        assert_eq!(results[0], results[1], "{}", bald.display());
        assert_eq!(results[1].0.2, 0, "{}", bald.display());
        assert_ne!(results[1].1, Some(false), "{}", bald.display());
    }
}
