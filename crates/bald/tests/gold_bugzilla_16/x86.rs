//! x86-64 reproducers: garbage collection, symbol versioning, segment and
//! note layout, GNU properties and plugin edge cases.

use super::*;

/// The `--dyn-syms` names (with any `@VER`/`@@VER` suffix) of `file`.
fn dynsym_names(f: &Fixture, file: &str) -> Vec<String> {
    f.readelf(&["--dyn-syms"], file)
        .lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            (fields.len() >= 8 && fields[0].ends_with(':')).then(|| fields[7].to_string())
        })
        .collect()
}

/// (type, file offset, vaddr, filesz, memsz, flags, align) of each program
/// header of `file`.
fn program_headers(f: &Fixture, file: &str) -> Vec<(String, u64, u64, u64, u64, String, u64)> {
    let hex = |text: &str| u64::from_str_radix(text.trim_start_matches("0x"), 16).unwrap();
    f.readelf(&["-l"], file)
        .lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            if fields.len() < 8 || !fields[1].starts_with("0x") {
                return None;
            }
            let flags = fields[6..fields.len() - 1].join("");
            Some((
                fields[0].to_string(),
                hex(fields[1]),
                hex(fields[2]),
                hex(fields[4]),
                hex(fields[5]),
                flags,
                hex(fields[fields.len() - 1]),
            ))
        })
        .collect()
}

/// Gold PR 28139: with `--gc-sections` gold discarded the `.text` that a
/// SystemTap `.note.stapsdt` probe points into and failed with "relocation
/// refers to local symbol ... defined in a discarded section". GNU ld treats
/// note sections outside groups as GC roots: the link must succeed and the
/// probe must still point at the probed code.
#[test]
#[ignore = "Bald shares gold PR 28139: --gc-sections drops the .text a .note.stapsdt probe points into (probe address becomes 0)"]
fn pr_28139_gc_sections_keeps_code_named_by_stapsdt_note() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "b",
        "\t.text\n\t.globl f\n\t.type f,@function\nf:\n1:\tnop\n\tret\n\
         \t.section .text.startup,\"ax\",@progbits\n\t.globl main\n\t.type main,@function\n\
         main:\n\txorl %eax,%eax\n\tret\n\
         \t.section .note.stapsdt,\"?\",\"note\"\n\t.balign 4\n\
         \t.4byte 992f-991f,994f-993f,3\n991:\t.asciz \"stapsdt\"\n992:\t.balign 4\n\
         993:\t.8byte 1b\n\t.8byte 0\n\t.8byte 0\n\t.asciz \"foo\"\n\t.asciz \"foo\"\n\t.asciz \"\"\n\
         994:\t.balign 4\n",
    );
    f.gold_ok(&["--gc-sections", "-e", "main", "b.o", "-o", "b"]);
    let note = f.section_bytes("b", ".note.stapsdt");
    let location = u64::from_le_bytes(note[20..28].try_into().unwrap());
    let probed = f.symbol("b", "f");
    assert!(location != 0 && Some(location) == probed, "probe location {location:#x}, f at {probed:x?}");
}

/// Gold PR 28195: two version nodes that both say `local: *;` (as glibc's
/// scripts do to hide non-default versions) made gold warn "wildcard match
/// appears in both version". That is a normal script: no warning.
#[test]
fn pr_28195_local_wildcard_in_two_version_nodes_is_not_warned() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "a",
        ".symver aa_2_29, aa@GLIBC_2.29\n.globl aa_2_29\naa_2_29:\n  nop\n\
         .symver bb_2_30, aa@GLIBC_2.30\n.globl bb_2_30\nbb_2_30:\n  nop\n",
    );
    f.write("a.ver", "GLIBC_2.29 { local: *; };\nGLIBC_2.30 { local: *; };\n");
    let out = f.gold_ok(&["-shared", "--version-script", "a.ver", "a.o", "-o", "a.so"]);
    let text = stderr(&out);
    assert!(!text.contains("wildcard") && !text.contains("warning"), "{text}");
}

/// Gold PR 28196: when `__free_hook@GLIBC_2.2.5` came before `__free_hook`
/// in the input `.symtab`, a version script naming `__free_hook` made gold
/// export it as the default version `__free_hook@@GLIBC_2.2.5`. The
/// `.symver` name is a non-default version and must stay
/// `__free_hook@GLIBC_2.2.5` whatever the symbol order.
#[test]
fn pr_28196_symver_stays_non_default_when_listed_first() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    // Defining the versioned name directly puts it first in .symtab, the
    // order `ld -r` produced in the report.
    f.asm(
        "a",
        ".weak \"__free_hook@GLIBC_2.2.5\"\n.set \"__free_hook@GLIBC_2.2.5\", __free_hook\n\
         .weak __free_hook\n__free_hook:\n  nop\n  call __free_hook\n",
    );
    let symtab = f.readelf(&["-s"], "a.o");
    let versioned = symtab.find("__free_hook@GLIBC_2.2.5").unwrap();
    let plain = symtab.find("__free_hook\n").unwrap();
    assert!(versioned < plain, "the reproducer needs the versioned name first:\n{symtab}");
    f.write("a.ver", "GLIBC_2.2.5 { __free_hook; };\n");
    f.gold_ok(&["-shared", "--version-script=a.ver", "a.o", "-o", "a.so"]);
    let names = dynsym_names(&f, "a.so");
    assert!(names.iter().any(|name| name == "__free_hook@GLIBC_2.2.5"), "{names:?}");
    assert!(!names.iter().any(|name| name.starts_with("__free_hook@@")), "{names:?}");
}

/// Gold PR 28385: a linker-script assignment `"symtest_o@SYM_1.0" =
/// symtest_old;` combined with a version script listing `symtest_o` under
/// SYM_1.0 (and `local: *`) left the alias local in gold; GNU ld exports
/// `symtest_o@SYM_1.0` at `symtest_old`'s address.
#[test]
fn pr_28385_script_assigned_versioned_alias_is_exported() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "test.c", "void symtest_new() {}\nvoid symtest_old() {}\n", &["-fPIC"]);
    f.write("test.lds", "\"symtest_o@SYM_1.0\" = symtest_old;\n");
    f.write("test.ver", "SYM_1.0 {\nglobal: symtest_o;\nlocal: *;\n};\nSYM_1.1 {\nglobal: symtest_new;\n};\n");
    f.gold_ok(&["-shared", "test.o", "--version-script=test.ver", "test.lds", "-o", "libtest.so"]);
    let dynsyms = f.readelf(&["--dyn-syms"], "libtest.so");
    let alias = dynsyms
        .lines()
        .find(|line| line.split_whitespace().nth(7) == Some("symtest_o@SYM_1.0"))
        .unwrap_or_else(|| panic!("symtest_o@SYM_1.0 not exported:\n{dynsyms}"));
    assert!(alias.contains(" GLOBAL "), "{alias}");
    let value = u64::from_str_radix(alias.split_whitespace().nth(1).unwrap(), 16).unwrap();
    assert_eq!(Some(value), f.symbol("libtest.so", "symtest_old"), "{alias}");
    assert!(dynsym_names(&f, "libtest.so").iter().any(|name| name == "symtest_new@@SYM_1.1"));
}

/// Gold PR 28494: gold put the 8-aligned `.note.gnu.property` between the
/// 4-aligned `.note.ABI-tag` and `.note.gnu.build-id` and covered all three
/// with one PT_NOTE, whose notes then could not be parsed. Every allocated
/// note section must be in exactly one PT_NOTE whose alignment is its own.
#[test]
fn pr_28494_pt_note_segments_do_not_mix_note_alignments() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.write("m.c", "int main(void) { return 0; }\n");
    f.driver_link_ok("gcc", &["m.c", "-Wl,--build-id", "-o", "m"]);
    let notes: Vec<_> = program_headers(&f, "m").into_iter().filter(|p| p.0 == "NOTE").collect();
    let sections = f.readelf(&["-S"], "m");
    let mut checked = 0;
    for line in sections.lines() {
        let Some((_, rest)) = line.split_once(']') else { continue };
        let fields: Vec<&str> = rest.split_whitespace().collect();
        if fields.len() < 10 || fields[1] != "NOTE" || !fields[6].contains('A') {
            continue;
        }
        let offset = u64::from_str_radix(fields[3], 16).unwrap();
        let size = u64::from_str_radix(fields[4], 16).unwrap();
        let align: u64 = fields[9].parse().unwrap();
        let covering: Vec<_> = notes.iter().filter(|p| p.1 <= offset && offset + size <= p.1 + p.3).collect();
        assert_eq!(covering.len(), 1, "{} in {covering:?}\n{sections}", fields[0]);
        assert_eq!(covering[0].6, align, "{} (align {align}) in {:?}", fields[0], covering[0]);
        checked += 1;
    }
    assert!(checked >= 2, "expected several note sections:\n{sections}");
}

/// Gold PR 28585: with `-plugin` given, an empty input file ("file is
/// empty") crashed gold in `Plugin_hook::run`. The link must end with a
/// diagnostic or an output, not a crash.
#[test]
fn pr_28585_plugin_with_empty_input_does_not_crash() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    let plugin = f.stdout("gcc", &["-print-prog-name=liblto_plugin.so"]).trim().to_string();
    if !std::path::Path::new(&plugin).exists() {
        eprintln!("skipping: no liblto_plugin.so");
        return;
    }
    f.write("foobar", "");
    no_crash(&f.gold(&["-plugin", &plugin, "foobar", "-o", "out1"]), "plugin + empty file");
    no_crash(&f.gold(&["-m", "elf_x86_64", "-plugin", &plugin, "foobar", "-o", "out2"]), "plugin + empty file, -m");
}

/// Gold PR 28876: non-PIC code in an executable taking the address of a
/// protected function defined in a shared library got a canonical PLT
/// address, which breaks function-pointer equality with the library. GNU ld
/// rejects the link ("non-canonical reference to canonical protected
/// function"); so must Bald.
#[test]
fn pr_28876_address_of_protected_function_from_non_pic_is_rejected() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.write(
        "libb.c",
        "__attribute__((visibility(\"protected\"))) long internal_i = 0;\n\
         __attribute__((visibility(\"protected\"))) long internal_f() { return 2; }\n",
    );
    f.driver_link_ok("gcc", &["-shared", "-fPIC", "libb.c", "-o", "libb.so"]);
    f.cc("gcc", "main.c", "extern long internal_f();\nint main() { return (long) &internal_f; }\n", &["-fno-pic"]);
    let text = rejected(&f.driver_link("gcc", &["-no-pie", "main.o", "./libb.so", "-o", "main"]), "protected address");
    assert!(text.contains("internal_f"), "{text}");
}

/// Gold PR 30187: `--enable-linker-version` (added by the fix, as in GNU
/// ld) puts the linker's version string into `.comment`. Bald accepts the
/// option, so `.comment` must gain a linker entry besides the compiler's.
#[test]
#[ignore = "Bald shares gold PR 30187: --enable-linker-version is accepted but adds no linker version to .comment"]
fn pr_30187_enable_linker_version_records_linker_in_comment() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "m.c", "int main(void) { return 0; }\n", &[]);
    f.gold_ok(&["--enable-linker-version", "-e", "main", "m.o", "-o", "m"]);
    let comment = f.section_bytes("m", ".comment");
    let strings: Vec<String> = comment
        .split(|&byte| byte == 0)
        .filter(|s| !s.is_empty())
        .map(|s| String::from_utf8_lossy(s).into_owned())
        .collect();
    assert!(strings.iter().any(|s| !s.starts_with("GCC:")), "no linker entry in .comment: {strings:?}");
}

/// Gold PR 30524: `--gc-sections --emit-relocs` hit "internal error in
/// do_layout" (gold 2.42 still does with a plain C++ program). The link
/// must work: unused functions are collected, relocations are kept and the
/// program runs.
#[test]
fn pr_30524_gc_sections_with_emit_relocs_links() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    f.cc(
        "g++",
        "gc.cpp",
        "#include <cstdio>\nint unused() { return 3; }\nint main() { std::puts(\"hi\"); }\n",
        &["-O2", "-ffunction-sections"],
    );
    f.driver_link_ok("g++", &["-Wl,--gc-sections", "-Wl,--emit-relocs", "gc.o", "-o", "gc"]);
    let run = f.exec("gc");
    assert!(run.status.success(), "{:?}", run.status);
    assert_eq!(stdout(&run), "hi\n");
    assert!(f.symbol("gc", "main").is_some());
    assert!(f.symbol("gc", "_Z6unusedv").is_none(), "unused() was not collected");
    assert!(f.readelf(&["-r"], "gc").contains("'.rela.text'"), "no relocations emitted for .text");
}

/// Gold PR 30552: with `-rosegment` gold placed the read-only data segment
/// on the same page as the executable text segment (overlapping LOADs with
/// different permissions), and the program crashed. No two PT_LOADs may
/// share a page, and the linked program must run.
#[test]
fn pr_30552_rosegment_loads_do_not_share_pages() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "m.c", "int main(void) { return 0; }\n", &[]);
    f.gold_ok(&["-rosegment", "-Ttext", "0x08500000", "-no-pie", "-e", "main", "m.o", "-o", "a"]);
    assert_eq!(f.section("a", ".text").map(|s| s.0), Some(0x0850_0000));
    f.driver_link_ok("gcc", &["-pie", "-Wl,-rosegment", "-Wl,-z,now", "-Wl,-z,relro", "m.c", "-o", "b"]);
    for exe in ["a", "b"] {
        let loads: Vec<_> = program_headers(&f, exe).into_iter().filter(|p| p.0 == "LOAD").collect();
        let page = 0x1000;
        for (i, x) in loads.iter().enumerate() {
            for y in &loads[i + 1..] {
                let (x0, x1) = (x.2 / page, (x.2 + x.4).div_ceil(page));
                let (y0, y1) = (y.2 / page, (y.2 + y.4).div_ceil(page));
                assert!(x1 <= y0 || y1 <= x0, "{exe}: {x:?} and {y:?} share a page");
            }
        }
    }
    let run = f.exec("b");
    assert!(run.status.success(), "{:?}", run.status);
}

const RETAIN_PARTS: [(&str, &str); 2] = [
    (
        "a",
        "\t.section mydata,\"a\",@progbits\n\t.quad 1\n\
         \t.section mydata,\"aR\",@progbits\n\t.quad 2\n\
         \t.text\n\t.globl _start\n_start:\n\tlea __start_mydata(%rip), %rax\n\
         \tlea __stop_mydata(%rip), %rax\n\tret\n",
    ),
    ("b", "\t.section mydata,\"aR\",@progbits\n\t.quad 3\n"),
];

/// Link the `mydata` pieces (one without and two with SHF_GNU_RETAIN) and
/// check they form one output section that `__start_`/`__stop_` span.
fn check_retain_merge(gc: bool) {
    let Some(f) = Fixture::native(&["as"]) else { return };
    for (name, source) in RETAIN_PARTS {
        f.asm(name, source);
    }
    let mut args = vec!["a.o", "b.o", "-o", "out"];
    if gc {
        args.insert(0, "--gc-sections");
    }
    f.gold_ok(&args);
    let sections = f.readelf(&["-S"], "out");
    assert_eq!(sections.matches(" mydata ").count(), 1, "{sections}");
    assert_eq!(f.section("out", "mydata").map(|s| s.2), Some(24), "{sections}");
    let start = f.symbol("out", "__start_mydata").unwrap();
    let stop = f.symbol("out", "__stop_mydata").unwrap();
    assert_eq!(stop - start, 24);
}

/// Gold PR 31415: input sections of one name that differ only in
/// SHF_GNU_RETAIN went to separate output sections, so `__start_`/`__stop_`
/// covered only part of the data. They must merge into one output section.
#[test]
fn pr_31415_retain_flag_does_not_split_output_section() {
    check_retain_merge(false);
}

/// Gold PR 31415, with `--gc-sections`: the `__start_mydata`/`__stop_mydata`
/// references keep every `mydata` input (as in gold and GNU ld), not just
/// the SHF_GNU_RETAIN ones.
#[test]
#[ignore = "Bald shares gold PR 31415: with --gc-sections the non-retained mydata input is dropped despite __start_/__stop_ references"]
fn pr_31415_gc_sections_keeps_unretained_part_of_start_stop_section() {
    check_retain_merge(true);
}

/// Gold PR 33262: gold warned "unknown program property type" for
/// GNU_PROPERTY_1_NEEDED (an OR-merged property, from
/// `-mno-direct-extern-access`) and dropped it. Every input has
/// `1_needed: indirect external access`, so the output must too.
#[test]
#[ignore = "Bald follows LLD here: ld.lld 18 writes only the x86 feature word and drops GNU_PROPERTY_1_NEEDED (gold PR 33262)"]
fn pr_33262_gnu_property_1_needed_is_merged() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    let flags = ["-fPIC", "-O2", "-fvisibility=hidden", "-mno-direct-extern-access"];
    let probe = f.command("gcc").args(["-mno-direct-extern-access", "-E", "-x", "c", "/dev/null"]).output().unwrap();
    if !probe.status.success() {
        eprintln!("skipping: gcc lacks -mno-direct-extern-access");
        return;
    }
    let export = "#define EXPORT __attribute__((visibility(\"protected\")))\n";
    f.cc("gcc", "a.c", &format!("{export}EXPORT void my_func() {{}}\n"), &flags);
    f.cc(
        "gcc",
        "b.c",
        &format!(
            "{export}EXPORT void my_func(void);\nstatic void (*vtable[])(void) = {{ &my_func, }};\n\
             void *f() {{ my_func(); return vtable; }}\n"
        ),
        &flags,
    );
    assert!(f.readelf(&["-n"], "a.o").contains("1_needed: indirect external access"));
    let out = f.gold_ok(&["-shared", "a.o", "b.o", "-o", "a.so"]);
    assert!(!stderr(&out).contains("unknown program property"), "{}", stderr(&out));
    let notes = f.readelf(&["-n"], "a.so");
    assert!(notes.contains("1_needed: indirect external access"), "{notes}");
}
