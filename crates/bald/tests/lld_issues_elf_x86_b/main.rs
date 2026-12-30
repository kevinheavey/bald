//! Reproducers from open LLD issues (github.com/llvm/llvm-project), run
//! against Bald's `ld.lld` personality to check whether Bald shares each bug.
//! Each test names the issue it comes from; tests for bugs Bald shares are
//! `#[ignore]`d with a note saying what Bald does wrong.

#![cfg(not(windows))]

use bald_test_support_base::bald_as;
use bald_test_support_base::elf_core::{TestDir, elf_x86_64_host, output_ok};
use bald_test_support_base::elf_tools::{readelf_stdout, tools_available};
use bald_test_support_drivers::write_fixture;
use bald_test_support_drivers::{CheckedCommand, command_in};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

mod scripts;

/// Can this host build x86-64 ELF objects with `tools` (and run them)?
/// Says why when it cannot.
fn ready(tools: &[&str]) -> bool {
    if !elf_x86_64_host() {
        eprintln!("skipping: host cannot assemble/run x86-64 Linux ELF");
        return false;
    }
    tools_available(tools)
}

fn write(t: &TestDir, name: &str, text: &str) -> PathBuf {
    write_fixture(t.path(name), text)
}

/// Assemble `source` for x86-64 Linux into `<name>.o`.
fn asm(t: &TestDir, name: &str, source: &str) -> PathBuf {
    let src = write(t, &format!("{name}.s"), source);
    let obj = t.path(&format!("{name}.o"));
    Command::new("llvm-mc")
        .args(["-filetype=obj", "-triple=x86_64-unknown-linux"])
        .arg(&src)
        .arg("-o")
        .arg(&obj)
        .checked_output();
    obj
}

/// Compile `source` with `compiler <flags> -c` into `<name>.o`.
fn compile(t: &TestDir, compiler: &str, name: &str, source: &str, flags: &[&str]) -> PathBuf {
    let src = write(t, name, source);
    let obj = t.path(&format!("{name}.o"));
    output_ok(Command::new(compiler).args(flags).arg("-c").arg(&src).arg("-o").arg(&obj), compiler);
    obj
}

/// Bald as `ld.lld`, run in the test directory.
fn lld(t: &TestDir) -> Command {
    let mut command = Command::new(bald_as(t.dir.path(), "ld.lld"));
    command.current_dir(t.dir.path());
    command
}

fn lld_ok(t: &TestDir, args: &[&str]) -> Output {
    lld(t).args(args).checked_as("bald as ld.lld")
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn tool_ok(t: &TestDir, tool: &str, args: &[&str]) {
    output_ok(command_in(tool, t.dir.path()).args(args), tool);
}

#[derive(Debug)]
struct Section {
    name: String,
    kind: String,
    addr: u64,
    offset: u64,
    size: u64,
}

fn hex(text: &str) -> u64 {
    u64::from_str_radix(text.trim_start_matches("0x"), 16).unwrap_or_else(|_| panic!("not hex: {text}"))
}

/// The section headers `readelf -SW` lists.
fn sections(image: &Path) -> Vec<Section> {
    readelf_stdout(&["-SW"], image)
        .lines()
        .filter_map(|line| {
            let rest = line.trim_start().strip_prefix('[')?.split_once(']')?.1;
            let fields: Vec<&str> = rest.split_whitespace().collect();
            if fields.len() < 5 || fields[0] == "Name" || fields[1] == "NULL" {
                return None;
            }
            Some(Section {
                name: fields[0].to_owned(),
                kind: fields[1].to_owned(),
                addr: hex(fields[2]),
                offset: hex(fields[3]),
                size: hex(fields[4]),
            })
        })
        .collect()
}

fn section(image: &Path, name: &str) -> Option<Section> {
    sections(image).into_iter().find(|section| section.name == name)
}

/// The file bytes of section `name`.
fn section_bytes(image: &Path, name: &str) -> Vec<u8> {
    let section = section(image, name).unwrap_or_else(|| panic!("no {name} in {}", image.display()));
    let bytes = std::fs::read(image).unwrap();
    bytes[section.offset as usize..(section.offset + section.size) as usize].to_vec()
}

#[derive(Debug)]
struct Segment {
    kind: String,
    vaddr: u64,
    filesz: u64,
    memsz: u64,
}

/// The program headers `readelf -lW` lists.
fn segments(image: &Path) -> Vec<Segment> {
    readelf_stdout(&["-lW"], image)
        .lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            if fields.len() < 6 || !fields[1].starts_with("0x") {
                return None;
            }
            Some(Segment {
                kind: fields[0].to_owned(),
                vaddr: hex(fields[2]),
                filesz: hex(fields[4]),
                memsz: hex(fields[5]),
            })
        })
        .collect()
}

/// Every PT_LOAD has a size that fits in 32 bits and holds its file part,
/// and one of them spans `[start, end)`.
#[track_caller]
fn assert_sane_loads_covering(image: &Path, start: u64, end: u64) {
    let loads: Vec<Segment> = segments(image).into_iter().filter(|segment| segment.kind == "LOAD").collect();
    for load in &loads {
        assert!(load.memsz < 1 << 32 && load.filesz <= load.memsz, "insane PT_LOAD {load:?}: {loads:?}");
    }
    assert!(
        loads.iter().any(|load| load.vaddr <= start && load.vaddr + load.memsz >= end),
        "no PT_LOAD spans {start:#x}..{end:#x}: {loads:?}"
    );
}

#[derive(Debug)]
struct Symbol {
    value: u64,
    ndx: String,
}

/// `name` in `.symtab` (or `.dynsym` with `dynamic`).
fn symbol(image: &Path, name: &str, dynamic: bool) -> Option<Symbol> {
    readelf_stdout(&[if dynamic { "--dyn-syms" } else { "-s" }, "-W"], image).lines().find_map(|line| {
        let fields: Vec<&str> = line.split_whitespace().collect();
        if fields.len() < 8 || fields[7].split('@').next() != Some(name) {
            return None;
        }
        Some(Symbol { value: hex(fields[1]), ndx: fields[6].to_owned() })
    })
}

/// LLD #59199: an output with STT_GNU_IFUNC symbols must say so with
/// EI_OSABI = ELFOSABI_GNU, as GNU ld and gold do; LLD wrote ELFOSABI_NONE.
#[test]
fn lld_59199_ifunc_output_claims_gnu_osabi() {
    let Some(t) = ready(&["llvm-mc"]).then(TestDir::new) else { return };
    let obj = asm(
        &t,
        "ifunc",
        ".text\n.type impl,@function\nimpl: ret\n.type resolver,@function\nresolver: lea impl(%rip),%rax\n ret\n\
         .globl magic\n.type magic,@gnu_indirect_function\n.set magic, resolver\n\
         .globl _start\n_start: call magic\n ret\n",
    );
    lld_ok(&t, &[obj.to_str().unwrap(), "-o", "a.out"]);
    let image = std::fs::read(t.path("a.out")).unwrap();
    assert_eq!(image[7], 3, "EI_OSABI is not ELFOSABI_GNU");
}

/// LLD #60310: ThinLTO inputs (one in an archive) with conflicting
/// `override-stack-alignment` module flags crashed LLD with "LLVM ERROR".
/// The link must fail with an ordinary diagnostic naming the inputs.
#[test]
fn lld_60310_conflicting_lto_module_flags_fail_cleanly() {
    let Some(t) = ready(&["clang", "llvm-ar"]).then(TestDir::new) else { return };
    let flags = |align: &'static str| ["-flto=thin", "-O2", "-fPIC", align];
    compile(&t, "clang", "a.c", "int g(void); int f(void) { return g() + 1; }\n", &flags("-mstack-alignment=16"));
    compile(&t, "clang", "b.c", "int g(void) { return 2; }\n", &flags("-mstack-alignment=8"));
    tool_ok(&t, "llvm-ar", &["rc", "libb.a", "b.c.o"]);
    let out = lld(&t).args(["-shared", "a.c.o", "-L.", "-lb", "-o", "r.so"]).output().unwrap();
    let err = stderr(&out);
    assert!(!err.contains("panicked") && !err.contains("LLVM ERROR"), "{err}");
    if !out.status.success() {
        assert!(out.status.code().is_some(), "killed by a signal: {:?}\n{err}", out.status);
        assert!(err.contains("override-stack-alignment") && err.contains("b.c.o"), "{err}");
    }
}

/// LLD #63919: a fill expression `=0xFF` is a one-byte pattern under GNU
/// ld's rules for hex-literal fills (the bytes of the literal, repeated);
/// LLD filled with the 4-byte big-endian word 00 00 00 ff.
#[test]
fn lld_63919_one_byte_fill_expression_repeats_the_byte() {
    let Some(t) = ready(&["llvm-mc"]).then(TestDir::new) else { return };
    let obj = asm(
        &t,
        "fill",
        ".section .text.a,\"ax\",@progbits\n.globl _start\n_start: .byte 0x11\n\
         .section .text.b,\"ax\",@progbits\n.p2align 5\n.byte 0x22\n",
    );
    write(&t, "fill.ld", "SECTIONS { .text : { *(.text*) } =0xFF }\n");
    lld_ok(&t, &["-T", "fill.ld", obj.to_str().unwrap(), "-o", "a.out"]);
    let text = section_bytes(&t.path("a.out"), ".text");
    assert_eq!(text.len(), 33, "{text:02x?}");
    assert_eq!((text[0], text[32]), (0x11, 0x22), "{text:02x?}");
    assert!(text[1..32].iter().all(|&byte| byte == 0xff), "padding is not all 0xff: {text:02x?}");
}

/// LLD #62816: `-z "max-page-size=4096 "` was rejected with "invalid
/// max-page-size: 4096", hiding the trailing space. Accepting the value or
/// quoting it in the diagnostic are both fine.
#[test]
fn lld_62816_bad_max_page_size_diagnostic_shows_trailing_space() {
    let Some(t) = ready(&["llvm-mc"]).then(TestDir::new) else { return };
    let obj = asm(&t, "a", ".globl _start\n_start: ret\n");
    let out = lld(&t).args(["-z", "max-page-size=4096 ", obj.to_str().unwrap(), "-o", "a.out"]).output().unwrap();
    if out.status.success() {
        return;
    }
    let err = stderr(&out);
    assert!(
        [
            "'4096 '",
            "\"4096 \"",
            "`4096 `",
            "'max-page-size=4096 '",
            "\"max-page-size=4096 \"",
            "`max-page-size=4096 `"
        ]
        .iter()
        .any(|quoted| err.contains(quoted)),
        "the rejected value is not quoted: {err}"
    );
}

/// LLD #64573: with LTO, a `. = 0x100000;` between `*(.text)` and `*(foo)`
/// no longer separated `main` from `bar`: LTO code went to `.text.main`, an
/// orphan placed after the whole `.text`. Without LTO they are 1 MiB apart.
#[test]
fn lld_64573_lto_keeps_script_dot_move_between_functions_and_data() {
    let Some(t) = ready(&["clang"]).then(TestDir::new) else { return };
    compile(
        &t,
        "clang",
        "x.c",
        "__attribute__((section(\"foo\"), used)) volatile int bar = 42;\nint main(void) { return bar; }\n",
        &["-O0", "-flto"],
    );
    write(
        &t,
        "foo.lds",
        "PHDRS { text PT_LOAD; }\nSECTIONS {\n  .text : {\n    *(.text)\n    . = 0x100000;\n    *(foo)\n  } : text\n}\n",
    );
    lld_ok(&t, &["-T", "foo.lds", "-e", "main", "x.c.o", "-o", "a.out"]);
    let image = t.path("a.out");
    let main = symbol(&image, "main", false).expect("main").value;
    let bar = symbol(&image, "bar", false).expect("bar").value;
    assert!(bar >= main + 0x100000, "main={main:#x} bar={bar:#x}");
}

/// A partial link has no addresses to get wrong: its LTO code keeps a section
/// per function and variable with a script as without one, for the final link
/// to collect from. Linux makes the `vmlinux.o` of a ThinLTO kernel this way,
/// and its `modpost` refused one whose variables had all gone to `.data`.
#[test]
fn partial_lto_links_keep_split_sections_with_a_script() {
    let Some(t) = ready(&["clang"]).then(TestDir::new) else { return };
    let source = "int counter = 1;\nint used(void) { return counter++; }\nint other(void) { return 3; }\n\
                  __attribute__((section(\".init.text\"))) int first(void) { return used(); }\n";
    write(&t, "init.lds", "SECTIONS { .init.text : { *(.init.text) } }\n");
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu"] {
        for lto in ["-flto=thin", "-flto=full"] {
            compile(&t, "clang", "x.c", source, &["-O2", lto, &format!("--target={target}")]);
            for script in [&[][..], &["-T", "init.lds"]] {
                lld_ok(&t, &[&["-r", "x.c.o", "-o", "x.o"], script].concat());
                for name in [".init.text", ".text.used", ".text.other", ".data.counter"] {
                    assert!(section(&t.path("x.o"), name).is_some(), "{target} {lto} {script:?}: no {name}");
                }
            }
        }
    }
}

/// LLD #70126: `--why-extract=<file>` wrote nothing when the link then
/// failed (here on a duplicate symbol), though that is when it helps most.
#[test]
fn lld_70126_why_extract_is_written_when_the_link_fails() {
    let Some(t) = ready(&["llvm-mc", "llvm-ar"]).then(TestDir::new) else { return };
    asm(&t, "w1", ".globl _start\n_start: call foo\n.globl dup\ndup: ret\n");
    asm(&t, "w2", ".globl foo\nfoo: ret\n.globl dup\ndup: ret\n");
    tool_ok(&t, "llvm-ar", &["rc", "libw.a", "w2.o"]);
    let out = lld(&t).args(["w1.o", "libw.a", "--why-extract=why.txt", "-o", "a.out"]).output().unwrap();
    assert!(!out.status.success(), "the duplicate `dup` must fail the link");
    let why = std::fs::read_to_string(t.path("why.txt")).unwrap_or_default();
    assert!(why.contains("libw.a(w2.o)") && why.contains("foo"), "why-extract file: {why:?}\n{}", stderr(&out));

    // A failed link may publish the explanation above, but it must never
    // replace an input with that explanation, even through an alias.
    let archive = std::fs::read(t.path("libw.a")).unwrap();
    std::fs::hard_link(t.path("libw.a"), t.path("alias.a")).unwrap();
    for path in ["libw.a", "alias.a"] {
        let out = lld(&t).args(["w1.o", "libw.a", &format!("--why-extract={path}"), "-o", "a.out"]).output().unwrap();
        assert!(!out.status.success());
        assert_eq!(std::fs::read(t.path(path)).unwrap(), archive);
        assert!(stderr(&out).contains("would replace input"), "{}", stderr(&out));
    }
}

/// LLD #73693: a COMMON symbol in an object, with a real definition in a
/// shared library on the link line, was allocated in the output's `.bss`;
/// GNU ld (and mold) let the shared library's definition win and leave the
/// symbol undefined, to resolve to that library at run time.
#[test]
fn lld_73693_common_symbol_defers_to_shared_library_definition() {
    let Some(t) = ready(&["llvm-mc"]).then(TestDir::new) else { return };
    asm(&t, "lib1", ".data\n.globl obj\n.type obj,@object\n.size obj,8\nobj: .quad 5\n");
    asm(&t, "c2", ".comm obj,8,8\n.text\n.globl get\nget: movq obj@GOTPCREL(%rip),%rax\n ret\n");
    lld_ok(&t, &["-shared", "lib1.o", "-o", "libone.so"]);
    lld_ok(&t, &["-shared", "c2.o", "libone.so", "-o", "two.so"]);
    let obj = symbol(&t.path("two.so"), "obj", true).expect("obj in .dynsym");
    assert_eq!(obj.ndx, "UND", "obj was allocated locally: {obj:?}");
}

/// `--as-needed` dropped the library whose variable had taken the place of a COMMON one that no section refers to. The
/// output still named the variable, and nothing defined it any more.
#[test]
fn a_library_that_replaces_an_unreferenced_common_symbol_is_needed() {
    let Some(t) = ready(&["llvm-mc"]).then(TestDir::new) else { return };
    asm(&t, "lib1", ".data\n.globl obj\n.type obj,@object\n.size obj,8\nobj: .quad 5\n");
    asm(&t, "c2", ".comm obj,8,8\n.text\n.globl get\nget: ret\n");
    lld_ok(&t, &["-shared", "lib1.o", "-soname", "libone.so", "-o", "libone.so"]);
    for kind in ["-shared", "-pie", "-no-pie"] {
        for inputs in [["c2.o", "--as-needed", "libone.so"], ["--as-needed", "libone.so", "c2.o"]] {
            lld_ok(&t, &[&[kind, "-e", "get", "-o", "two"][..], &inputs].concat());
            let undefined = symbol(&t.path("two"), "obj", true).is_some_and(|obj| obj.ndx == "UND");
            assert!(undefined, "{kind} {inputs:?}");
            let dynamic = readelf_stdout(&["-dW"], &t.path("two"));
            assert!(dynamic.contains("[libone.so]"), "{kind} {inputs:?}\n{dynamic}");
        }
    }
}

/// The library's variable took the place of a COMMON one that the version script keeps private to the output too: the two
/// then shared storage, and a script that names the variable was refused as naming an undefined symbol.
#[test]
fn a_common_symbol_the_version_script_makes_local_is_not_a_librarys() {
    let Some(t) = ready(&["llvm-mc"]).then(TestDir::new) else { return };
    asm(&t, "lib1", ".data\n.globl obj\n.type obj,@object\n.size obj,8\nobj: .quad 5\n");
    asm(&t, "c2", ".comm obj,8,8\n.text\n.globl get\nget: movq obj@GOTPCREL(%rip),%rax\n ret\n");
    lld_ok(&t, &["-shared", "lib1.o", "-o", "libone.so"]);
    for (script, private) in
        [("{ global: get; local: *; };", true), ("{ local: obj; };", true), ("{ global: *; local: other*; };", false)]
    {
        std::fs::write(t.path("map"), script).unwrap();
        for kind in ["-shared", "-pie"] {
            lld_ok(&t, &[kind, "-e", "get", "c2.o", "libone.so", "--version-script=map", "-o", "two.so"]);
            assert_eq!(symbol(&t.path("two.so"), "obj", true).is_none(), private, "{kind} {script}");
            if private {
                let obj = symbol(&t.path("two.so"), "obj", false).expect("obj in .symtab");
                assert_ne!(obj.ndx, "UND", "{kind} {script}");
            }
        }
    }
}

/// A script that names the variable under `global:`, also among C++ names, was
/// refused as naming an undefined symbol. LLD exports the output's own.
#[test]
fn a_common_symbol_the_version_script_names_is_exported() {
    let Some(t) = ready(&["llvm-mc"]).then(TestDir::new) else { return };
    asm(&t, "lib1", ".data\n.globl obj\n.type obj,@object\n.size obj,8\nobj: .quad 5\n");
    asm(&t, "c2", ".comm obj,8,8\n.text\n.globl get\nget: movq obj@GOTPCREL(%rip),%rax\n ret\n");
    lld_ok(&t, &["-shared", "lib1.o", "-o", "libone.so"]);
    for script in [
        "{ global: get; obj; local: *; };",
        "{ global: obj; };",
        "V1 { global: get; obj; local: *; };",
        "{ global: get; extern \"C++\" { obj; }; local: *; };",
    ] {
        std::fs::write(t.path("map"), script).unwrap();
        for kind in ["-shared", "-pie"] {
            lld_ok(&t, &[kind, "-e", "get", "c2.o", "libone.so", "--version-script=map", "-o", "two.so"]);
            let symbols = readelf_stdout(&["--dyn-syms", "-W"], &t.path("two.so"));
            let obj =
                symbols.lines().find(|line| line.contains(" obj")).unwrap_or_else(|| panic!("{script}\n{symbols}"));
            assert!(!obj.contains(" UND "), "{kind} {script}\n{symbols}");
        }
    }
}

/// LLD #85616: `-fsplit-stack -fpatchable-function-entry=1` code calling a
/// function without split-stack (`puts`) failed with "couldn't adjust its
/// prologue" because of the leading NOP; GNU ld links it.
#[test]
fn lld_85616_split_stack_with_patchable_entry_links() {
    let Some(t) = ready(&["clang"]).then(TestDir::new) else { return };
    let obj = compile(
        &t,
        "clang",
        "ss.c",
        "int puts(const char *);\nint main(void) { return puts(\"hello\") < 0; }\n",
        &["-fsplit-stack", "-fpatchable-function-entry=1"],
    );
    let program = t.path("ss");
    Command::new("clang")
        .arg(format!("--ld-path={}", bald_as(t.dir.path(), "ld.lld").display()))
        .arg(&obj)
        .arg("-o")
        .arg(&program)
        .checked_as("clang with Bald as ld.lld");
    let ran = Command::new(&program).output().unwrap();
    assert_eq!(ran.status.code(), Some(0));
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "hello\n");
}

/// LLD #86047: `--just-symbols` of an executable defining `foo`, plus an
/// object also defining `foo`, was a duplicate-symbol error; GNU ld and gold
/// link it, the just-symbols definitions being absolute addresses only.
#[test]
fn lld_86047_just_symbols_do_not_clash_with_object_definitions() {
    let Some(t) = ready(&["llvm-mc"]).then(TestDir::new) else { return };
    let def =
        |name: &str, value: u32| format!(".globl {name}\n.type {name},@function\n{name}: movl ${value},%eax\n retq\n");
    asm(&t, "fz", &format!(".text\n{}{}", def("baz", 55), def("foo", 65)));
    asm(&t, "fb", &format!(".text\n{}{}", def("bar", 45), def("foo", 65)));
    asm(&t, "jm", ".text\n.globl _start\n_start: call baz\n call foo\n call bar\n ret\n");
    lld_ok(&t, &["fz.o", "-e", "baz", "-o", "fz.elf"]);
    let out = lld(&t).args(["--just-symbols", "fz.elf", "fb.o", "jm.o", "-o", "a.out"]).output().unwrap();
    assert!(out.status.success(), "{}", stderr(&out));
    assert!(symbol(&t.path("a.out"), "bar", false).is_some_and(|bar| bar.ndx != "UND"));
}

/// LLD #91460: `--exclude-libs ALL` hid the members of a `--whole-archive`
/// archive, but not when they were LTO bitcode and a version script named
/// them global; GNU ld (and LLD without LTO) make them local.
#[test]
fn lld_91460_exclude_libs_hides_lto_archive_members_despite_version_script() {
    let Some(t) = ready(&["clang++", "llvm-ar"]).then(TestDir::new) else { return };
    for name in ["a", "b", "c"] {
        compile(
            &t,
            "clang++",
            &format!("{name}.cpp"),
            &format!(
                "extern \"C\" int puts(const char *);\n__attribute__((noinline)) void {name}() {{ puts(\"{name}\"); }}\n"
            ),
            &["-flto", "-fPIC", "-O2"],
        );
    }
    compile(
        &t,
        "clang++",
        "main.cpp",
        "void a(); void b(); void c();\nint main() { a(); b(); c(); }\n",
        &["-flto", "-fPIC", "-O2"],
    );
    tool_ok(&t, "llvm-ar", &["cr", "s.a", "a.cpp.o", "b.cpp.o", "c.cpp.o"]);
    write(&t, "map.txt", "{ global: extern \"C++\" { a*; b*; c*; }; local: *; };\n");
    lld_ok(
        &t,
        &[
            "-shared",
            "main.cpp.o",
            "--whole-archive",
            "s.a",
            "--no-whole-archive",
            "--exclude-libs",
            "ALL",
            "--version-script=map.txt",
            "-o",
            "out.so",
        ],
    );
    for name in ["_Z1av", "_Z1bv", "_Z1cv"] {
        assert!(symbol(&t.path("out.so"), name, true).is_none(), "{name} is exported");
    }
}

/// LLD #97845: a thin archive naming its member by absolute path was copied
/// verbatim into a `--reproduce` tarball, so replaying the tarball without
/// the original tree failed to find the member.
#[test]
fn lld_97845_reproduce_tarball_replays_thin_archive_with_absolute_member() {
    let Some(t) = ready(&["llvm-mc", "llvm-ar", "tar"]).then(TestDir::new) else { return };
    let foo = asm(&t, "foo", ".globl _start\n_start: nop\n");
    tool_ok(&t, "llvm-ar", &["rcsT", "foo.a", foo.to_str().unwrap()]);
    lld_ok(&t, &["foo.a", "-u", "_start", "-o", "first.out", "--reproduce", "repro.tar"]);
    std::fs::remove_file(&foo).unwrap();
    std::fs::create_dir(t.path("x")).unwrap();
    command_in("tar", t.path("x")).arg("xf").arg(t.path("repro.tar")).checked_output();
    let out = command_in(bald_as(t.dir.path(), "ld.lld"), t.path("x/repro")).arg("@response.txt").output().unwrap();
    assert!(out.status.success(), "replay failed: {}", stderr(&out));
}

/// LLD #98290: a thin archive holding a regular (non-thin) nested archive
/// failed with "truncated or malformed archive"; GNU ld and gold take the
/// nested archive's members.
#[test]
fn lld_98290_thin_archive_nesting_a_regular_archive_links() {
    let Some(t) = ready(&["llvm-mc", "ar"]).then(TestDir::new) else { return };
    asm(&t, "foo1", ".globl foo1\nfoo1: ret\n");
    asm(&t, "foo2", ".globl foo2\nfoo2: ret\n");
    asm(&t, "driver", ".globl _start\n_start: call foo1\n call foo2\n");
    tool_ok(&t, "ar", &["rc", "nonthin1.a", "foo1.o"]);
    tool_ok(&t, "ar", &["rTc", "thin2_nonthin1.a", "foo2.o", "nonthin1.a"]);
    lld_ok(&t, &["driver.o", "thin2_nonthin1.a", "-o", "a.out"]);
    for name in ["foo1", "foo2"] {
        assert!(symbol(&t.path("a.out"), name, false).is_some_and(|sym| sym.ndx != "UND"), "{name}");
    }
}

/// LLD #107749: a `-nostdlib` non-PIE program with no shared libraries,
/// linked with clang's usual `-dynamic-linker`, got a PT_INTERP but no
/// PT_DYNAMIC, and ld.so crashed starting it. It must run.
#[test]
fn lld_107749_nostdlib_executable_with_dynamic_linker_runs() {
    let interpreter = "/lib64/ld-linux-x86-64.so.2";
    bald_test_support_host_tools::skip_unless!(ready(&["llvm-mc"]) && Path::new(interpreter).exists());
    let t = TestDir::new();
    asm(&t, "start", ".globl _start\n_start: mov $60,%eax\n xor %edi,%edi\n syscall\n");
    lld_ok(&t, &["-dynamic-linker", interpreter, "start.o", "-o", "a.out"]);
    let ran = Command::new(t.path("a.out")).status().unwrap();
    assert_eq!(ran.code(), Some(0), "{ran:?}");
}

/// LLD #109896: GNU ld ignores `--dynamic-linker` for a position-dependent
/// executable with no DT_NEEDED (it has no dynamic section at all); LLD
/// wrote a PT_INTERP anyway.
#[test]
fn lld_109896_dynamic_linker_ignored_without_shared_libraries() {
    let Some(t) = ready(&["llvm-mc"]).then(TestDir::new) else { return };
    asm(&t, "start", ".globl _start\n_start: mov $60,%eax\n xor %edi,%edi\n syscall\n");
    lld_ok(&t, &["--dynamic-linker=/x", "start.o", "-o", "a.out"]);
    let headers = segments(&t.path("a.out"));
    assert!(!headers.iter().any(|segment| segment.kind == "INTERP"), "{headers:?}");
}
