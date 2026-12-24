use std::fs;
use std::path::Path;
use std::process::Command;

use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_lld::{Flavor, reference_lld};
use serde_json::{Value, json};

use super::super::{evaluate, run, successful};
use super::{check, clean, compile, rules};

const VERIFIER: &str = "elf_verify";
const MAIN: &str = r#"
    .text
    .globl _start, func
    .type func, @function
_start:
    .cfi_startproc
    call func@PLT
    call lib_func@PLT
    movq lib_data@GOTPCREL(%rip), %rax
    ret
    .cfi_endproc
func:
    .cfi_startproc
    ret
    .cfi_endproc
    .data
    .globl ptr
ptr:
    .quad func
    .section .rodata.str1.1,"aMS",@progbits,1
    .asciz "hello"
"#;
const LIB: &str = r#"
    .text
    .globl lib_func, lib_old, lib_new
    .type lib_func, @function
lib_func:
    .cfi_startproc
    ret
    .cfi_endproc
lib_old:
lib_new:
    ret
    .symver lib_old, lib_v@V1
    .symver lib_new, lib_v@@V2
    .data
    .globl lib_data
    .type lib_data, @object
lib_data:
    .quad lib_func
"#;

fn elf_layout(path: &Path) -> Value {
    evaluate(
        r#"
from elf_facts import Elf
from pathlib import Path
elf = Elf(Path(data).read_bytes())
sections = {s["name"]: s for s in elf.sections}
table = sections.get(".symtab")
symbols = {row["name"]: table["offset"] + i * 24 for i, row in enumerate(elf.symbols(table))} if table else {}
result = {"sections": sections, "segments": elf.segments, "symbols": symbols, "phoff": elf.phoff, "phentsize": elf.phentsize}
"#,
        json!(path),
    )
}

fn number(value: &Value, field: &str) -> usize {
    usize::try_from(value[field].as_u64().unwrap_or_else(|| panic!("{field} missing in {value}"))).unwrap()
}

fn sections<'a>(layout: &'a Value, name: &str) -> &'a Value {
    &layout["sections"][name]
}

fn segment(layout: &Value, predicate: impl Fn(&Value) -> bool) -> (usize, &Value) {
    let (index, segment) = layout["segments"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .find(|(_, segment)| predicate(segment))
        .expect("fixture program header");
    (number(layout, "phoff") + index * number(layout, "phentsize"), segment)
}

fn dynamic_tag(bytes: &[u8], dynamic: &Value, tag: u64) -> usize {
    let start = number(dynamic, "offset");
    (start..start + number(dynamic, "size"))
        .step_by(16)
        .find(|at| Le::get_at::<u64>(bytes, *at) == tag)
        .unwrap_or_else(|| panic!("dynamic fixture tag {tag:#x}"))
}

#[test]
#[ignore = "requires Clang, reference LLD, and managed Python"]
fn reference_elf_links_pass_and_each_invalid_field_reports_its_rule() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    compile(root, "x86_64-linux-gnu", "main.s", "main.o", MAIN, false);
    compile(root, "x86_64-linux-gnu", "library.s", "lib.o", LIB, false);
    fs::write(root.join("version.map"), "V1 { global: lib_func; lib_data; local: *; }; V2 { } V1;\n").unwrap();
    let lld = || {
        let mut command = reference_lld(Flavor::LdLld);
        command.current_dir(root);
        command
    };
    successful(lld().args(["-shared", "--version-script", "version.map", "--eh-frame-hdr", "lib.o", "-o", "libv.so"]));
    successful(lld().args(["-pie", "--eh-frame-hdr", "--hash-style=both", "main.o", "libv.so", "-o", "pie"]));
    successful(lld().args(["--emit-relocs", "main.o", "libv.so", "-o", "exe"]));
    successful(lld().args(["-r", "main.o", "lib.o", "-o", "rel.o"]));
    let (shared, pie, executable, relocatable) =
        (root.join("libv.so"), root.join("pie"), root.join("exe"), root.join("rel.o"));
    clean(VERIFIER, &[&shared, &pie, &executable, &relocatable]);

    let pie_layout = elf_layout(&pie);
    let lib_layout = elf_layout(&shared);
    let rel_layout = elf_layout(&relocatable);
    let pie = fs::read(pie).unwrap();
    let shared = fs::read(shared).unwrap();
    let mut fixtures = Vec::new();

    let mut undecorated = pie.clone();
    Le::put_at(&mut undecorated, number(&pie_layout["symbols"], "func") + 6, 0u16);
    fixtures.push(("undefined-with-value", undecorated));

    let mut shifted = pie.clone();
    let (at, load) = segment(&pie_layout, |segment| segment["type"] == 1 && segment["offset"] != 0);
    Le::put_at(&mut shifted, at + 8, (number(load, "offset") + 0x10) as u64);
    fixtures.push(("section-offset", shifted));

    let mut no_bloom = shared.clone();
    let at = number(sections(&lib_layout, ".gnu.hash"), "offset");
    let bloom_size = Le::get_at::<u32>(&no_bloom, at + 8) as usize;
    no_bloom[at + 16..at + 16 + 8 * bloom_size].fill(0);
    fixtures.push(("gnu-hash", no_bloom));

    // Every bucket empty, and the first hashed symbol past the last one.
    let mut hidden_exports = shared.clone();
    let buckets = Le::get_at::<u32>(&hidden_exports, at) as usize;
    let symbols = number(sections(&lib_layout, ".dynsym"), "size") / 24;
    Le::put_at(&mut hidden_exports, at + 4, symbols as u32);
    let first = at + 16 + 8 * bloom_size;
    hidden_exports[first..first + 4 * buckets].fill(0);
    fixtures.push(("gnu-hash", hidden_exports));

    let mut everything_writable = shared.clone();
    let (at, load) = segment(&lib_layout, |segment| segment["type"] == 1 && segment["flags"] == 5);
    assert_ne!(number(load, "memsz"), 0);
    Le::put_at(&mut everything_writable, at + 4, 7u32);
    fixtures.push(("excess-permissions", everything_writable));

    let mut unprotected = shared.clone();
    let (at, relro) = segment(&lib_layout, |segment| segment["type"] == 0x6474e552u32);
    assert_ne!(number(relro, "memsz"), 0);
    for field in [32, 40] {
        Le::put_at(&mut unprotected, at + field, 0u64);
    }
    fixtures.push(("relro", unprotected));

    let mut invalid_version = shared;
    let version = sections(&lib_layout, ".gnu.version");
    Le::put_at(&mut invalid_version, number(version, "offset") + number(version, "size") - 2, 9u16);
    fixtures.push(("versym", invalid_version));

    let mut extra_fde = pie.clone();
    let at = number(sections(&pie_layout, ".eh_frame_hdr"), "offset") + 8;
    let count = Le::get_at::<u32>(&extra_fde, at);
    Le::put_at(&mut extra_fde, at, count + 1);
    fixtures.push(("eh-frame-hdr", extra_fde));

    let mut lost_fde = pie.clone();
    Le::put_at(&mut lost_fde, at, count - 1);
    fixtures.push(("eh-frame-hdr", lost_fde));

    let mut stale_start = pie.clone();
    let last = at + 4 + 8 * (count as usize - 1);
    let start = Le::get_at::<u32>(&stale_start, last);
    Le::put_at(&mut stale_start, last, start + 1);
    fixtures.push(("eh-frame-hdr", stale_start));

    let mut moved_symtab = pie;
    let at = dynamic_tag(&moved_symtab, sections(&pie_layout, ".dynamic"), 6) + 8;
    let address = Le::get_at::<u64>(&moved_symtab, at);
    Le::put_at(&mut moved_symtab, at, address + 8);
    fixtures.push(("dynamic-pointer", moved_symtab));

    let mut far_relocation = fs::read(relocatable).unwrap();
    Le::put_at(&mut far_relocation, number(sections(&rel_layout, ".rela.text"), "offset"), 0x100000u64);
    fixtures.push(("reloc-offset", far_relocation));

    for (expected, bytes) in fixtures {
        let got = rules(VERIFIER, root, &bytes);
        assert!(got.contains(expected), "expected {expected}, got {got:?}");
    }

    assert_eq!(check(VERIFIER, &[&root.join("main.s")]), json!([null]));
    lazy_relro(root);
}

fn lazy_relro(root: &Path) {
    let version = run(Command::new("ld").arg("--version"));
    if !version.status.success() || !String::from_utf8_lossy(&version.stdout).contains("GNU ld") {
        eprintln!("skipping: GNU lazy-GOTPLT layout: requires GNU ld");
        return;
    }
    successful(Command::new("ld").current_dir(root).args([
        "-shared",
        "--hash-style=both",
        "--eh-frame-hdr",
        "main.o",
        "-o",
        "lazy.so",
    ]));
    let path = root.join("lazy.so");
    clean(VERIFIER, &[&path]);
    let original = fs::read(&path).unwrap();
    let layout = elf_layout(&path);
    let (at, relro) = segment(&layout, |segment| segment["type"] == 0x6474e552u32);
    let destination = number(relro, "vaddr");
    let end = destination + number(relro, "memsz");
    let got = sections(&layout, ".got.plt");
    let got_address = number(got, "addr");
    // The three reserved x86-64 GOTPLT words are covered by GNU RELRO.
    assert_eq!(end, got_address + 24);
    assert!(end < got_address + number(got, "size"));

    let dynamic = sections(&layout, ".dynamic");
    let mut fixtures = Vec::new();
    for (name, boundary) in [
        ("inside jump slot", end + 1),
        ("inside dynamic section", number(dynamic, "addr") + number(dynamic, "size") - 1),
    ] {
        let mut bytes = original.clone();
        for field in [32, 40] {
            Le::put_at(&mut bytes, at + field, (boundary - destination) as u64);
        }
        fixtures.push((name, bytes));
    }
    let hash_tag = dynamic_tag(&original, dynamic, 4);
    for (name, tag, flags) in [("DT_BIND_NOW", 24u64, 0u64), ("DT_FLAGS", 30, 8), ("DT_FLAGS_1", 0x6ffffffb, 1)] {
        let mut bytes = original.clone();
        Le::put_at(&mut bytes, hash_tag, tag);
        Le::put_at(&mut bytes, hash_tag + 8, flags);
        fixtures.push((name, bytes));
    }
    let mut jump_slot = original;
    Le::put_at(&mut jump_slot, number(sections(&layout, ".rela.plt"), "offset"), (end - 8) as u64);
    fixtures.push(("jump slot inside reserved prefix", jump_slot));
    for (name, bytes) in fixtures {
        let got = rules(VERIFIER, root, &bytes);
        assert!(got.contains("relro"), "{name}: {got:?}");
    }
}

#[test]
#[ignore = "requires managed Python"]
fn verifier_routes_default_outputs_and_flavors() {
    let paths: &[(&str, &[&str], Option<&str>)] = &[
        ("ld.lld", &["a.o", "-o", "out"], Some("/w/out")),
        ("ld.lld", &["a.o", "-oout"], Some("/w/out")),
        ("ld.lld", &["a.o", "--output=x/y"], Some("/w/x/y")),
        ("ld.lld", &["a.o"], Some("/w/a.out")),
        ("ld.lld", &["a.o", "-o", "/dev/null"], None),
        ("lld-link", &["/out:c.exe", "a.obj"], Some("/w/c.exe")),
        ("lld-link", &["a.obj"], None),
        ("wasm-ld", &["a.o", "-o", "a.wasm"], Some("/w/a.wasm")),
    ];
    let flavors: &[(&str, &[&str], &str)] = &[
        ("/usr/bin/ld.lld", &[], "ld.lld"),
        ("bald", &["-flavor", "link"], "lld-link"),
        ("ld64.lld", &[], "ld64.lld"),
        ("bald", &["-flavor", "wasm"], "wasm-ld"),
        ("lld-link.exe", &[], "lld-link"),
    ];
    let result = evaluate(
        r#"
from linker_args import flavor_of, output_path
result = [[output_path(flavor, args, "/w") for flavor, args, _ in data[0]],
          [flavor_of(program, args) for program, args, _ in data[1]]]
"#,
        json!([paths, flavors]),
    );
    assert_eq!(result[0], json!(paths.iter().map(|row| row.2).collect::<Vec<_>>()));
    assert_eq!(result[1], json!(flavors.iter().map(|row| row.2).collect::<Vec<_>>()));
}
