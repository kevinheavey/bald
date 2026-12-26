#![cfg(target_os = "linux")]
use crate::support::{gas, readelf};
use bald_test_support_base::bald_as;
use bald_test_support_drivers::{CheckedCommand, scratch_dir};
use std::path::Path;
use std::process::Command;

fn linked(dir: &Path, personality: &str, args: &[&str]) {
    Command::new(bald_as(dir, personality)).current_dir(dir).env("BALD_CACHE", "0").args(args).checked_output();
}

/// One symbol table entry, with its section spelled by name.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Entry {
    value: u64,
    kind: String,
    bind: String,
    vis: String,
    /// `ABS`, `UND` or the output section's name.
    section: String,
}

fn section_names(image: &Path) -> Vec<(String, String)> {
    readelf(&["-S", "-W"], image)
        .lines()
        .filter_map(|line| {
            let rest = line.trim_start().strip_prefix('[')?;
            let (index, rest) = rest.split_once(']')?;
            Some((index.trim().to_string(), rest.split_whitespace().next()?.to_string()))
        })
        .collect()
}

/// The `.symtab` (or `.dynsym`, `dynamic`) entry named `name`.
fn symbol(image: &Path, dynamic: bool, name: &str) -> Option<Entry> {
    let sections = section_names(image);
    let table = if dynamic { "--dyn-syms" } else { "-s" };
    let text = readelf(&["-W", table], image);
    let mut in_table = false;
    for line in text.lines() {
        if line.starts_with("Symbol table") {
            in_table = dynamic == line.contains(".dynsym");
            continue;
        }
        let fields: Vec<&str> = line.split_whitespace().collect();
        if in_table && fields.len() >= 8 && fields[7] == name {
            let section = sections
                .iter()
                .find(|(index, _)| index == fields[6])
                .map_or_else(|| fields[6].to_string(), |(_, name)| name.clone());
            return Some(Entry {
                value: u64::from_str_radix(fields[1], 16).unwrap(),
                kind: fields[3].to_string(),
                bind: fields[4].to_string(),
                vis: fields[5].to_string(),
                section,
            });
        }
    }
    None
}

fn entry(image: &Path, dynamic: bool, name: &str) -> Entry {
    symbol(image, dynamic, name).unwrap_or_else(|| panic!("no {name} in {}", readelf(&["-sW"], image)))
}

const START: &str = ".text\n.globl _start\n_start: ret\n";

/// LLD 23 demotes hidden and internal definitions to `STB_LOCAL`
/// in `.symtab` and keeps their `st_other` visibility (`LOCAL HIDDEN`,
/// `LOCAL INTERNAL`); only GNU ld clears it.
#[test]
fn a34_symval_01_lld_demoted_hidden_symbols_keep_visibility() {
    let t = &scratch_dir();
    gas(
        t,
        "h",
        ".globl _start, hf, inf, habs\n.hidden hf\n.internal inf\n.hidden habs\nhabs = 5\n.text\n_start: ret\nhf: ret\ninf: ret\n",
    );
    for mode in [&[][..], &["-pie"], &["-shared"]] {
        let args: Vec<&str> = mode.iter().copied().chain(["h.o", "-o", "out"]).collect();
        linked(t, "ld.lld", &args);
        let out = t.join("out");
        for (name, vis) in [("hf", "HIDDEN"), ("inf", "INTERNAL"), ("habs", "HIDDEN")] {
            let e = entry(&out, false, name);
            assert_eq!((e.bind.as_str(), e.vis.as_str()), ("LOCAL", vis), "{name} under {mode:?}: {e:?}");
        }
    }
}

/// GNU ld 2.42/2.44 define `__executable_start` relative to the
/// image (the first output section's index, as for `__ehdr_start`), in
/// `.symtab` and, under `-pie -E`, in `.dynsym`.
#[test]
fn a34_symval_02_gnu_executable_start_is_image_relative() {
    let t = &scratch_dir();
    gas(t, "a", &format!("{START}.data\n.quad __executable_start, __ehdr_start\n"));
    for (mode, tables) in [(&["-pie", "-E"][..], &[false, true][..]), (&[], &[false])] {
        let args: Vec<&str> = mode.iter().copied().chain(["a.o", "-o", "out"]).collect();
        linked(t, "ld", &args);
        let out = t.join("out");
        let ehdr = entry(&out, false, "__ehdr_start");
        for &dynamic in tables {
            let e = entry(&out, dynamic, "__executable_start");
            assert_eq!(e.section, ehdr.section, "{mode:?} dynamic={dynamic}: {e:?} vs __ehdr_start {ehdr:?}");
        }
    }
}

/// LLD 23 `addOptionalRegular` defines `__executable_start`,
/// `__dso_handle`, the `__preinit_array_*`/`__init_array_*`/`__fini_array_*`
/// bounds and `__rela_iplt_*` as `STV_HIDDEN`, so `.symtab` holds them as
/// `LOCAL HIDDEN`; an absent array's bounds (like `__executable_start`) are
/// relative to the ELF header (section index of the first section), never
/// `SHN_ABS`.
#[test]
fn a34_symval_03_lld_reserved_symbols_are_local_hidden_and_relative() {
    let t = &scratch_dir();
    gas(
        t,
        "a",
        &format!(
            "{START}.section .init_array,\"aw\",@init_array\n.quad _start\n.data\n.quad __executable_start, __dso_handle, __init_array_start, __init_array_end, __preinit_array_start, __fini_array_end\n"
        ),
    );
    linked(t, "ld.lld", &["-pie", "a.o", "-o", "out"]);
    let out = t.join("out");
    for name in [
        "__executable_start",
        "__dso_handle",
        "__init_array_start",
        "__init_array_end",
        "__preinit_array_start",
        "__fini_array_end",
    ] {
        let e = entry(&out, false, name);
        assert!(e.bind == "LOCAL" && e.vis == "HIDDEN" && e.section != "ABS", "{name}: {e:?}");
    }
}

/// LLD 23 defines `__rela_iplt_start`/`__rela_iplt_end` in a
/// non-PIC link relative to the ELF header (`addOptionalRegular(...,
/// Out::elfHeader, 0)`) and moves them only when `.rela.iplt` exists, so
/// without IRELATIVE records both are the image base (0x200000).
#[test]
fn a34_symval_04_lld_empty_rela_iplt_bounds_are_the_image_base() {
    let t = &scratch_dir();
    gas(t, "a", &format!("{START}.data\n.quad __rela_iplt_start, __rela_iplt_end, __ehdr_start\n"));
    linked(t, "ld.lld", &["a.o", "-o", "out"]);
    let out = t.join("out");
    let base = entry(&out, false, "__ehdr_start").value;
    assert_eq!(base, 0x200000);
    for name in ["__rela_iplt_start", "__rela_iplt_end"] {
        let e = entry(&out, false, name);
        assert_eq!(e.value, base, "{name}: {e:?}");
    }
}

/// GNU ld 2.42/2.44 attribute a symbol that ends a section to
/// that section: `_edata`/`edata` to the last data section (the orphan `foo`
/// after `.data`, value at its end), `__init_array_end` (assigned inside the
/// `.init_array` statement) to `.init_array`.
#[test]
fn a34_symval_05_gnu_end_symbols_name_the_section_they_end() {
    let t = &scratch_dir();
    gas(
        t,
        "a",
        &format!(
            "{START}.data\n.quad _edata, edata, __init_array_end\n.bss\n.zero 16\n.section .init_array,\"aw\",@init_array\n.quad _start\n.section foo,\"aw\"\n.quad 2\n"
        ),
    );
    linked(t, "ld", &["a.o", "-o", "out"]);
    let out = t.join("out");
    for (name, section) in [("_edata", "foo"), ("edata", "foo"), ("__init_array_end", ".init_array")] {
        let e = entry(&out, false, name);
        assert_eq!(e.section, section, "{name}: {e:?}");
    }
}

/// LLD 23 defines `_edata`/`edata` at the end of the last
/// non-`SHT_NOBITS` output section (`ElfSym::edata*->section = last`,
/// value its size) and `__init_array_end` as `addOptionalRegular(end, os,
/// -1)` of `.init_array` itself.
#[test]
fn a34_symval_06_lld_end_symbols_name_the_section_they_end() {
    let t = &scratch_dir();
    gas(
        t,
        "a",
        &format!(
            "{START}.data\n.quad _edata, edata, __init_array_end\n.bss\n.zero 16\n.section .init_array,\"aw\",@init_array\n.quad _start\n.section foo,\"aw\"\n.quad 2\n"
        ),
    );
    linked(t, "ld.lld", &["-pie", "a.o", "-o", "out"]);
    let out = t.join("out");
    for name in ["_edata", "edata"] {
        let e = entry(&out, false, name);
        assert_ne!(e.section, ".bss", "{name} must end the last PROGBITS section: {e:?}");
    }
    let e = entry(&out, false, "__init_array_end");
    assert_eq!(e.section, ".init_array", "{e:?}");
}

/// GNU ld 2.42/2.44 always type `_DYNAMIC` and
/// `_GLOBAL_OFFSET_TABLE_` `STT_OBJECT` (elflink.c
/// `_bfd_elf_define_linkage_sym`), referenced or not, and force them local
/// (`LOCAL DEFAULT` in `.symtab`).
#[test]
fn a34_symval_07_gnu_referenced_dynamic_and_got_are_objects() {
    let t = &scratch_dir();
    gas(t, "a", &format!("{START}.data\n.quad _DYNAMIC, _GLOBAL_OFFSET_TABLE_\n"));
    for mode in ["-shared", "-pie"] {
        linked(t, "ld", &[mode, "a.o", "-o", "out"]);
        let out = t.join("out");
        for name in ["_DYNAMIC", "_GLOBAL_OFFSET_TABLE_"] {
            let e = entry(&out, false, name);
            assert_eq!(
                (e.kind.as_str(), e.bind.as_str(), e.vis.as_str()),
                ("OBJECT", "LOCAL", "DEFAULT"),
                "{mode} {name}: {e:?}"
            );
        }
    }
}

/// LLD 23 defines `_DYNAMIC` and `_GLOBAL_OFFSET_TABLE_` as
/// `STT_NOTYPE`, `STV_HIDDEN` (`LOCAL HIDDEN` in `.symtab`), referenced or
/// not.
#[test]
fn a34_symval_08_lld_dynamic_and_got_are_notype_hidden() {
    let t = &scratch_dir();
    gas(t, "a", &format!("{START}.data\n.quad _DYNAMIC, _GLOBAL_OFFSET_TABLE_\n"));
    gas(t, "b", &format!("{START}.data\n.quad 0\n"));
    for object in ["a.o", "b.o"] {
        linked(t, "ld.lld", &["-shared", object, "-o", "out"]);
        let out = t.join("out");
        let e = entry(&out, false, "_DYNAMIC");
        assert_eq!((e.kind.as_str(), e.vis.as_str()), ("NOTYPE", "HIDDEN"), "_DYNAMIC from {object}: {e:?}");
        if let Some(e) = symbol(&out, false, "_GLOBAL_OFFSET_TABLE_") {
            assert_eq!((e.kind.as_str(), e.vis.as_str()), ("NOTYPE", "HIDDEN"), "GOT from {object}: {e:?}");
        }
    }
}

/// `(st_name, st_shndx)` of every `STT_SECTION` entry of a little-endian
/// ELF64 image's `.symtab`.
fn section_symbols(image: &Path) -> Vec<(u32, u16)> {
    let data = std::fs::read(image).unwrap();
    let word = |at: usize| u64::from_le_bytes(data[at..at + 8].try_into().unwrap());
    let half = |at: usize| u16::from_le_bytes(data[at..at + 2].try_into().unwrap());
    let long = |at: usize| u32::from_le_bytes(data[at..at + 4].try_into().unwrap());
    let (shoff, shentsize, shnum) = (word(0x28) as usize, usize::from(half(0x3a)), usize::from(half(0x3c)));
    let mut out = Vec::new();
    for index in 0..shnum {
        let header = shoff + index * shentsize;
        if long(header + 4) != 2 {
            continue;
        }
        let (offset, size, entsize) =
            (word(header + 24) as usize, word(header + 32) as usize, word(header + 56) as usize);
        for entry in (offset..offset + size).step_by(entsize) {
            if data[entry + 4] & 0xf == 3 {
                out.push((long(entry), half(entry + 6)));
            }
        }
    }
    out
}

/// GNU ld 2.42/2.44 and LLD 18/23 write the `STT_SECTION`
/// symbols of an `--emit-relocs` output with `st_name` 0 (readers print the
/// section's name from `st_shndx`).
#[test]
fn a34_symval_09_emit_relocs_section_symbols_are_unnamed() {
    let t = &scratch_dir();
    gas(t, "a", &format!("{START}.data\n.quad _start\n"));
    for personality in ["ld", "ld.lld"] {
        linked(t, personality, &["-q", "a.o", "-o", "out"]);
        let symbols = section_symbols(&t.join("out"));
        assert!(!symbols.is_empty(), "{personality}: no section symbols");
        assert!(symbols.iter().all(|&(name, _)| name == 0), "{personality}: {symbols:?}");
    }
}

/// LLD 23 `Writer::addSectionSymbols` (under `--emit-relocs`)
/// adds an `STT_SECTION` symbol only for an output section holding an input
/// section that is not synthetic (or is a merge section); `.dynsym`,
/// `.dynstr`, `.hash`/`.gnu.hash`, `.rela.dyn`, `.dynamic` and `.got.plt`
/// get none.
#[test]
fn a34_symval_10_lld_emit_relocs_has_no_synthetic_section_symbols() {
    let t = &scratch_dir();
    gas(t, "a", &format!("{START}.data\n.quad _start\n.quad _GLOBAL_OFFSET_TABLE_\n"));
    linked(t, "ld.lld", &["-q", "-pie", "a.o", "-o", "out"]);
    let out = t.join("out");
    let names: std::collections::HashMap<String, String> = section_names(&out).into_iter().collect();
    let named: Vec<String> = section_symbols(&out)
        .into_iter()
        .map(|(_, shndx)| names.get(&shndx.to_string()).cloned().unwrap_or_default())
        .collect();
    for synthetic in [".dynsym", ".dynstr", ".hash", ".gnu.hash", ".rela.dyn", ".dynamic", ".got.plt"] {
        assert!(!named.iter().any(|n| n == synthetic), "section symbol for {synthetic}: {named:?}");
    }
    assert!(named.iter().any(|n| n == ".text"), "{named:?}");
}

/// GNU ld 2.42/2.44 `-shared --no-define-common` leave each
/// common symbol undefined but keep it `STT_OBJECT` in `.dynsym` and
/// `.symtab` (`UND OBJECT`), as the common it was.
#[test]
fn a34_symval_11_gnu_no_define_common_imports_stay_objects() {
    let t = &scratch_dir();
    gas(t, "a", ".comm cm,8,8\n.data\n.quad cm\n");
    linked(t, "ld", &["-shared", "--no-define-common", "a.o", "-o", "out"]);
    let out = t.join("out");
    for dynamic in [true, false] {
        let e = entry(&out, dynamic, "cm");
        assert_eq!((e.kind.as_str(), e.section.as_str()), ("OBJECT", "UND"), "dynamic={dynamic}: {e:?}");
    }
}

/// GNU ld 2.42/2.44 apply a version script's `local:` only to
/// symbols that could be dynamic; a static non-PIE executable (no dynamic
/// sections) keeps every global `GLOBAL` in `.symtab`. (With a shared
/// library on the line, or `-pie`/`-shared`, GNU localizes them, as bald
/// does; LLD 23 localizes them in every link.)
#[test]
fn a34_symval_12_gnu_static_executable_ignores_version_script_locals() {
    let t = &scratch_dir();
    gas(t, "a", ".globl _start, keep, hide\n.text\n_start: ret\nkeep: ret\nhide: ret\n");
    std::fs::write(t.join("v.map"), "{ global: keep; local: *; };\n").unwrap();
    for mode in [&[][..], &["-static"]] {
        let args: Vec<&str> = mode.iter().copied().chain(["--version-script=v.map", "a.o", "-o", "out"]).collect();
        linked(t, "ld", &args);
        for name in ["_start", "keep", "hide"] {
            let e = entry(&t.join("out"), false, name);
            assert_eq!(e.bind, "GLOBAL", "{mode:?} {name}: {e:?}");
        }
    }
}

/// The output section named `name` and its address.
fn section_addr(image: &Path, name: &str) -> u64 {
    readelf(&["-S", "-W"], image)
        .lines()
        .find_map(|line| {
            let (_, rest) = line.trim_start().strip_prefix('[')?.split_once(']')?;
            let fields: Vec<&str> = rest.split_whitespace().collect();
            (fields.first() == Some(&name)).then(|| u64::from_str_radix(fields[2], 16).unwrap())
        })
        .unwrap_or_else(|| panic!("no {name} in {image:?}"))
}

/// With no `.preinit_array`, `.init_array` or `.fini_array`, GNU ld 2.44's
/// default script leaves the arrays' bounds at the dot after `.tdata` and
/// `.tbss` (`.tbss` takes no room: the dot is its aligned start) and gives
/// them to the TLS section before the removed array (`_bfd_nearby_section`),
/// not `SHN_ABS`: the Wild suite's `tls-segment-align` static links. Checked
/// against the reference GNU ld as (section, offset in it), which no layout
/// difference changes, in static, PIE and static-PIE links.
#[test]
fn a34_symval_13_gnu_missing_array_bounds_after_tls_belong_to_the_tls_section() {
    let t = &scratch_dir();
    let names = [
        "__preinit_array_start",
        "__preinit_array_end",
        "__init_array_start",
        "__init_array_end",
        "__fini_array_start",
        "__fini_array_end",
    ];
    let reference = bald_test_support_host_tools::gnu_ld();
    let tdata = ".section .tdata,\"awT\",@progbits\n.quad 5\n";
    let tbss = ".section .tbss,\"awT\",@nobits\n.balign 256\n.zero 32\n";
    for (case, tls) in [("tdata", tdata.to_string()), ("tbss", tbss.to_string()), ("both", format!("{tdata}{tbss}"))] {
        gas(t, case, &format!("{START}.data\n.quad {}\n{tls}", names.join(", ")));
        let object = format!("{case}.o");
        for mode in [&[][..], &["-pie"], &["-static", "-pie", "--no-dynamic-linker"]] {
            let args: Vec<&str> = mode.iter().copied().chain([object.as_str(), "-o"]).collect();
            linked(t, "ld", &[&args[..], &["bald"]].concat());
            Command::new(&reference).current_dir(t).args(&args).arg("gnu").checked_output();
            for name in names {
                let placed = |image: &str| {
                    let image = t.join(image);
                    let e = entry(&image, false, name);
                    assert_ne!(e.section, "ABS", "{case} {mode:?} {image:?} {name}: {e:?}");
                    let offset = e.value - section_addr(&image, &e.section);
                    (e.section, offset)
                };
                assert_eq!(placed("bald"), placed("gnu"), "{case} {mode:?} {name}");
            }
        }
    }
}

/// GNU ld defines the GOT's and `.dynamic`'s names before it lays anything
/// out, so an assignment's `DEFINED` sees them.
#[test]
fn defined_sees_the_names_of_the_got_and_of_dynamic() {
    let dir = &scratch_dir();
    let source = ".globl _start\n_start: mov x@GOTPCREL(%rip), %rax\nlea _GLOBAL_OFFSET_TABLE_(%rip), %rbx\n\
                  .data\n.globl x\nx: .quad 1\n";
    gas(dir, "o", source);
    let script = "SECTIONS { . = 0x10000; .text : { *(.text) } .dynamic : { *(.dynamic) } .data : { *(.data) }\n\
                  .got : { *(.got) } .got.plt : { *(.got.plt) }\n\
                  got = DEFINED(_GLOBAL_OFFSET_TABLE_) ? 1 : 2; dynamic = DEFINED(_DYNAMIC) ? 1 : 2; }\n";
    std::fs::write(dir.join("names.ld"), script).unwrap();
    for (mode, dynamic) in [("-no-pie", 2), ("-shared", 1)] {
        linked(dir, "ld.bfd", &[mode, "-T", "names.ld", "o.o", "-o", "image"]);
        let value = |name| symbol(&dir.join("image"), false, name).unwrap().value;
        assert_eq!((value("got"), value("dynamic")), (1, dynamic), "{mode}");
    }
}

/// Without initialized data, GNU ld gives the bounds of the absent arrays to
/// the last read-only section (`.eh_frame`, `.rodata` or `.text`): the Wild
/// suite's `linker-defined-provide`. Their address, on the next page, lies in
/// no section, and Bald wrote `SHN_ABS`, with which `objcopy` left them behind
/// on moving the image. An ordinary `.bss` has no bytes in the file, so it
/// does not own them either. LLD names a section of the image too.
#[test]
fn a34_symval_14_missing_array_bounds_belong_to_a_section_without_data() {
    let t = &scratch_dir();
    let reference = bald_test_support_host_tools::gnu_ld();
    let start = ".globl _start\n.text\n_start:\n.cfi_startproc\nlea __init_array_start(%rip), %rax\n\
                 lea __init_array_end(%rip), %rax\nlea __fini_array_end(%rip), %rax\n.cfi_endproc\n";
    let plain = start.replace(".cfi_startproc\n", "").replace(".cfi_endproc\n", "");
    let names = ["__init_array_start", "__init_array_end", "__fini_array_end"];
    let rodata = ".section .rodata,\"a\"\n.quad 1\n";
    let bss = ".bss\n.quad 0\n";
    for (case, source) in [
        ("text", plain.clone()),
        ("rodata", format!("{plain}{rodata}")),
        ("cfi", start.to_string()),
        ("rodata-cfi", format!("{start}{rodata}")),
        ("bss", format!("{plain}{bss}")),
        ("rodata-bss", format!("{plain}{rodata}{bss}")),
        ("data", format!("{plain}.data\n.quad 1\n")),
    ] {
        gas(t, case, &source);
        let object = format!("{case}.o");
        for mode in [
            &["-static"][..],
            &["-static", "--gc-sections"],
            &["-static", "-z", "norelro"],
            &["-static", "-z", "noseparate-code"],
            &["-static", "-n"],
            &["-pie"],
        ] {
            let args: Vec<&str> = mode.iter().copied().chain([object.as_str(), "-o"]).collect();
            linked(t, "ld.bfd", &[&args[..], &["bald"]].concat());
            Command::new(&reference).current_dir(t).args(&args).arg("gnu").checked_output();
            for name in names {
                let (bald, gnu) = (entry(&t.join("bald"), false, name), entry(&t.join("gnu"), false, name));
                assert_eq!(bald.section, gnu.section, "{case} {mode:?} {name}");
            }
            linked(t, "ld.lld", &[&args[..], &["lld"]].concat());
            for name in names {
                assert_eq!(entry(&t.join("lld"), false, name).section, ".text", "{case} {mode:?} {name}");
            }
        }
    }
    gas(t, "cfi", start);
    linked(t, "ld.bfd", &["-static", "cfi.o", "-o", "low"]);
    Command::new("objcopy").current_dir(t).args(["--change-addresses", "0x100000", "low", "high"]).checked_output();
    for name in names {
        let value = |image: &str| entry(&t.join(image), false, name).value;
        assert_eq!(value("high"), value("low") + 0x100000, "{name}");
    }
}
