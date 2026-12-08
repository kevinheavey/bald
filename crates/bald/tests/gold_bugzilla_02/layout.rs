//! Output layout: section contents, padding, linker scripts and
//! linker-defined symbols.

use super::*;

/// The `ES` (sh_entsize) column of section `name` in `readelf -S` output.
fn entsize(sections: &str, name: &str) -> Option<u64> {
    sections.lines().find_map(|line| {
        let fields: Vec<&str> = line.split_once(']')?.1.split_whitespace().collect();
        (fields.first() == Some(&name)).then(|| u64::from_str_radix(fields.get(5)?, 16).ok()).flatten()
    })
}

/// Gold PR 10400: when two objects carried the same COMDAT group with
/// different contents, gold kept the `.eh_frame` FDE and the debug
/// references of the discarded copy, pointing them at the kept code. Only
/// the kept copy's FDE may survive, and debug references into the
/// discarded copy must not resolve to the kept code.
#[test]
fn pr_10400_discarded_comdat_copy_keeps_no_fde_or_debug_reference() {
    let Some(f) = Fixture::new(&["as", "readelf"]) else { return };
    let comdat = |body: &str| {
        format!(
            "\t.section .text.f,\"axG\",@progbits,f,comdat\n\t.globl f\n\t.type f,@function\nf:\n.Lf:\n\
             \t.cfi_startproc\n\tpushq %rbp\n\t.cfi_def_cfa_offset 16\n{body}\tpopq %rbp\n\
             \t.cfi_def_cfa_offset 8\n\tret\n\t.cfi_endproc\n\t.size f, .-f\n\
             \t.section .debug_info,\"\",@progbits\n\t.quad .Lf\n"
        )
    };
    f.asm(
        "a",
        &format!(
            "\t.text\n\t.globl _start\n_start:\n\tcall f\n\tmov $60, %eax\n\txor %edi, %edi\n\tsyscall\n{}",
            comdat("")
        ),
    );
    f.asm("b", &comdat("\t.fill 32, 1, 0x90\n"));
    f.gold_ok(&["a.o", "b.o", "-o", "out"]);

    let func = f.symbol("out", "f").expect("f");
    let frames = f.readelf(&["--debug-dump=frames"], "out");
    let fdes: Vec<&str> = frames.lines().filter(|line| line.contains(" FDE ")).collect();
    let ranges: Vec<(u64, u64)> = fdes
        .iter()
        .filter_map(|line| {
            let (start, end) = line.split("pc=").nth(1)?.split_once("..")?;
            Some((u64::from_str_radix(start, 16).ok()?, u64::from_str_radix(end.trim(), 16).ok()?))
        })
        .collect();
    let covering: Vec<_> = ranges.iter().filter(|(start, end)| *start <= func && func < *end).collect();
    assert_eq!(covering, [&(func, func + 3)], "exactly the kept 3-byte f must have an FDE:\n{frames}");

    let debug = f.section_bytes("out", ".debug_info");
    let kept = u64::from_le_bytes(debug[0..8].try_into().unwrap());
    let discarded = u64::from_le_bytes(debug[8..16].try_into().unwrap());
    assert_eq!(kept, func, "a.o's debug reference must point at the kept f");
    assert_ne!(discarded, func, "b.o's debug reference must not be redirected to a.o's different-sized f");
}

/// Gold PR 10419: gold padded x86-64 code with i386 "nops" such as
/// `lea 0(%esi),%esi`, which clobber the upper half of %rsi when executed.
/// Padding inside a code section that execution falls through (as in
/// `.init`, assembled from fragments) must be true no-ops: registers keep
/// their values and the program carries on.
#[test]
#[ignore = "Bald shares gold PR 10419: pads x86-64 .init fragments with int3, so falling through the padding traps"]
fn pr_10419_code_padding_is_executable_nops() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "a",
        "\t.text\n\t.globl _start\n_start:\n\tmovabs $0x123456789abcdef0, %rsi\n\tmov %rsi, %rbx\n\
         \tcall frag\n\tcmp %rsi, %rbx\n\tjne 1f\n\tmov $60, %eax\n\txor %edi, %edi\n\tsyscall\n\
         1:\tmov $60, %eax\n\tmov $1, %edi\n\tsyscall\n\
         \t.section .init,\"ax\",@progbits\n\t.globl frag\nfrag:\n\tnop\n",
    );
    f.asm("b", "\t.section .init,\"ax\",@progbits\n\t.p2align 4\n\tret\n");
    f.gold_ok(&["a.o", "b.o", "-o", "out"]);
    let disasm = f.objdump(&["-d", "-j", ".init"], "out");
    let run = f.exec("out");
    assert_eq!(run.status.code(), Some(0), "falling through .init padding must be harmless:\n{disasm}");
    assert!(!disasm.contains("lea"), "x86-64 padding must not use i386 lea nops:\n{disasm}");
}

/// Gold PR 10450: elfutils' elflint flagged gold output: PT_TLS was not
/// read-only, `.gnu.hash` had a 32-bit entry size on a 64-bit target,
/// `_GLOBAL_OFFSET_TABLE_` was not at the start of `.got.plt`, `.dynsym`
/// had local or hidden symbols past `sh_info`, and writable PT_LOADs held
/// no writable section. None of those may happen.
#[test]
fn pr_10450_output_passes_elflint_style_checks() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "l.c", "int libf(void) { return 7; }\n", &["-fPIC"]);
    f.cc(
        "gcc",
        "h.c",
        "__attribute__((visibility(\"hidden\"))) int hid(void) { return 1; }\n\
         int pub(void) { return hid(); }\n__thread int t1;\nint get(void) { return t1; }\n",
        &["-fPIC"],
    );
    f.cc(
        "gcc",
        "m.c",
        "#include <stdio.h>\n__thread int tv = 3;\nextern int libf(void);\n\
         int main(void) { printf(\"%d %d\\n\", tv, libf()); return 0; }\n",
        &["-fPIE"],
    );
    f.driver_link_ok("gcc", &["-shared", "l.o", "-o", "libl.so", "-Wl,--hash-style=both"]);
    f.driver_link_ok("gcc", &["-shared", "h.o", "-o", "libh.so", "-Wl,--hash-style=both"]);
    f.driver_link_ok("gcc", &["m.o", "-L.", "-ll", "-o", "m", "-Wl,--hash-style=both,-z,relro"]);
    assert_eq!(stdout(&f.exec("m")), "3 7\n");

    for file in ["m", "libl.so", "libh.so"] {
        let headers = f.readelf(&["-l"], file);
        for line in headers.lines().filter(|line| line.trim_start().starts_with("TLS ")) {
            let fields: Vec<&str> = line.split_whitespace().collect();
            assert_eq!(fields[fields.len() - 2], "R", "{file}: PT_TLS must be PF_R only:\n{headers}");
        }
        let sections = f.readelf(&["-S"], file);
        assert_eq!(entsize(&sections, ".gnu.hash"), Some(0), "{file}: 64-bit .gnu.hash entsize:\n{sections}");
        if let Some((got_plt, _, _)) = f.section(file, ".got.plt") {
            let got = f.symbol(file, "_GLOBAL_OFFSET_TABLE_").expect("_GLOBAL_OFFSET_TABLE_");
            assert_eq!(got, got_plt, "{file}: _GLOBAL_OFFSET_TABLE_ must start .got.plt");
        }

        let info: usize = sections
            .lines()
            .find_map(|line| {
                let fields: Vec<&str> = line.split_once(']')?.1.split_whitespace().collect();
                (fields.first() == Some(&".dynsym")).then(|| fields.get(8)?.parse().ok()).flatten()
            })
            .expect(".dynsym sh_info");
        let dynsym = f.readelf(&["--dyn-syms"], file);
        for line in dynsym.lines() {
            let fields: Vec<&str> = line.split_whitespace().collect();
            let Some(index) = fields.first().and_then(|n| n.trim_end_matches(':').parse::<usize>().ok()) else {
                continue;
            };
            if fields.len() < 7 {
                continue;
            }
            assert_eq!(fields[4] == "LOCAL", index < info, "{file}: local/global split at sh_info={info}:\n{line}");
            assert_eq!(fields[5], "DEFAULT", "{file}: non-default visibility in .dynsym:\n{line}");
        }
        assert!(!dynsym.contains(" hid"), "{file}: hidden symbol exported:\n{dynsym}");

        // Every writable PT_LOAD must contain at least one section.
        let mut loads = Vec::new();
        let mut in_headers = false;
        for line in headers.lines() {
            let fields: Vec<&str> = line.split_whitespace().collect();
            if fields.first() == Some(&"Type") {
                in_headers = true;
                continue;
            }
            if in_headers && fields.is_empty() {
                break;
            }
            if in_headers && fields.first().is_some_and(|t| t.chars().all(|c| c.is_ascii_uppercase() || c == '_')) {
                loads.push(fields[0] == "LOAD" && line.contains(" RW"));
            }
        }
        let mapping = headers.split("Segment Sections...").nth(1).expect("segment mapping");
        for (index, writable) in loads.iter().enumerate() {
            if !writable {
                continue;
            }
            let row = mapping
                .lines()
                .find(|line| {
                    line.trim_start().starts_with(&format!("{index:02} ")) || line.trim() == format!("{index:02}")
                })
                .unwrap_or_else(|| panic!("{file}: no mapping row {index}:\n{headers}"));
            assert!(
                row.split_whitespace().count() > 1,
                "{file}: writable PT_LOAD {index} holds no section:\n{headers}"
            );
        }
    }
}

/// Gold PR 10698: gold rejected `. = ...` assignments outside SECTIONS
/// ("invalid assignment to dot outside of SECTIONS") and then hit an
/// internal error on the kernel's script. Such assignments set the
/// location counter as in GNU ld.
#[test]
fn pr_10698_dot_assignment_outside_sections_is_accepted() {
    let Some(f) = Fixture::new(&["as", "readelf"]) else { return };
    f.asm("a", "\t.text\n\t.globl _start\n_start:\n\tret\n\t.data\n\t.long 1\n");
    f.write("before.t", ". = 0x500000;\nSECTIONS {\n  .text : { *(.text) }\n  .data : { *(.data) }\n}\n");
    f.write(
        "between.t",
        "SECTIONS {\n  . = 0x500000;\n  .text : { *(.text) }\n}\n. = ALIGN(0x1000);\n\
         SECTIONS {\n  .data : { *(.data) }\n}\n",
    );
    f.gold_ok(&["-T", "before.t", "a.o", "-o", "before"]);
    assert_eq!(f.section("before", ".text").map(|s| s.0), Some(0x500000));
    f.gold_ok(&["-T", "between.t", "a.o", "-o", "between"]);
    assert_eq!(f.section("between", ".text").map(|s| s.0), Some(0x500000));
    assert_eq!(f.section("between", ".data").map(|s| s.0), Some(0x501000));
}

/// Gold PR 10876: gold defined and exported `end` (an alias of `_end`) in
/// every shared library. `end` may only be defined when something refers
/// to it.
#[test]
fn pr_10876_shared_library_does_not_export_unreferenced_end() {
    let Some(f) = Fixture::new(&["as", "readelf"]) else { return };
    f.asm("l", "\t.text\n\t.globl f\nf:\n\tret\n\t.data\n\t.globl x\nx:\n\t.long 1\n");
    f.gold_ok(&["-shared", "l.o", "-o", "l.so"]);
    let dynsym = f.readelf(&["--dyn-syms"], "l.so");
    assert!(!dynsym.lines().any(|line| line.ends_with(" end")), "unreferenced `end` exported:\n{dynsym}");
    assert_eq!(f.symbol("l.so", "end"), None, "unreferenced `end` defined");

    f.asm("r", "\t.text\n\t.globl g\ng:\n\tmovq end@GOTPCREL(%rip), %rax\n\tret\n");
    f.gold_ok(&["-shared", "r.o", "-o", "r.so"]);
    assert!(f.symbol("r.so", "end").is_some(), "a referenced `end` must still be defined");
}

/// Gold PR 10887: memtest86's shared-object script discards everything it
/// does not name (`/DISCARD/ : { *(*) }`), including `.gnu.version` and the
/// dynamic reloc sections; gold crashed. The link must succeed without
/// dynamic tags pointing at discarded sections.
#[test]
#[ignore = "Bald follows LLD here: ld.lld 18 also rejects `/DISCARD/ : { *(*) }` (discarding .shstrtab is not allowed) (gold PR 10887)"]
fn pr_10887_discard_everything_else_script_links() {
    let Some(f) = Fixture::new(&["as", "readelf"]) else { return };
    f.asm(
        "a",
        "\t.text\n\t.globl startup_32\nstartup_32:\n\tlea ptr(%rip), %rax\n\tret\n\
         \t.data\nptr:\n\t.quad startup_32\n",
    );
    f.write(
        "memtest_shared.lds",
        "ENTRY(startup_32);\nSECTIONS {\n\t. = 0;\n\
         \t.text : { _start = .; *(.text) *(.text.*) *(.plt) _etext = . ; } = 0x9090\n\
         \t.rodata : { *(.rodata) *(.rodata.*) }\n\t.dynsym : { *(.dynsym) }\n\t.dynstr : { *(.dynstr) }\n\
         \t.hash : { *(.hash) }\n\t.gnu.hash : { *(.gnu.hash) }\n\t.dynamic : { *(.dynamic) }\n\
         \t.rel.text : { *(.rel.text .rel.text.*) }\n\t.rel.data : { *(.rel.data .rel.data.*) }\n\
         \t.rel.got : { *(.rel.got .rel.got.*) }\n\t.rel.plt : { *(.rel.plt .rel.plt.*) }\n\
         \t. = ALIGN(4);\n\t.data : { _data = .; *(.data) *(.data.*) }\n\
         \t.got : { *(.got.plt) *(.got) _edata = . ; }\n\t. = ALIGN(4);\n\
         \t.bss : { _bss = .; *(.dynbss) *(.bss) *(.bss.*) *(COMMON) . = ALIGN(4); _ebss = .; }\n\
         \t/DISCARD/ : { *(*) }\n}\n",
    );
    let out = f.gold(&["-shared", "-Bsymbolic", "-T", "memtest_shared.lds", "a.o", "-o", "m.so"]);
    no_crash(&out, "memtest86 script");
    assert!(out.status.success(), "memtest86 script must link:\n{}", stderr(&out));
    let dynamic = f.readelf(&["-d"], "m.so");
    for tag in ["(VERSYM)", "(JMPREL)", "(RELA)"] {
        if let Some(line) = dynamic.lines().find(|line| line.contains(tag)) {
            let value =
                u64::from_str_radix(line.split_whitespace().last().unwrap().trim_start_matches("0x"), 16).unwrap();
            assert!(value != 0 || tag == "(RELA)", "{tag} points at a discarded section:\n{dynamic}");
        }
    }
}

/// Gold PR 10931: gold lacked `--sort-common`. With it, common symbols are
/// laid out by descending alignment (or ascending with
/// `--sort-common=ascending`).
#[test]
#[ignore = "Bald shares gold PR 10931: accepts --sort-common but does not sort common symbols by alignment"]
fn pr_10931_sort_common_orders_commons_by_alignment() {
    let Some(f) = Fixture::new(&["as", "nm"]) else { return };
    f.asm(
        "a",
        "\t.globl _start\n_start:\n\tret\n\t.comm c1,1,1\n\t.comm c4,4,4\n\t.comm c2,2,2\n\
         \t.comm c16,16,16\n\t.comm c8,8,8\n",
    );
    let order = |flag: &str, out: &str| {
        f.gold_ok(&[flag, "a.o", "-o", out]);
        let mut symbols: Vec<(u64, String)> = ["c1", "c2", "c4", "c8", "c16"]
            .iter()
            .map(|name| (f.symbol(out, name).expect(name), name.to_string()))
            .collect();
        symbols.sort();
        symbols.into_iter().map(|(_, name)| name).collect::<Vec<_>>()
    };
    assert_eq!(order("--sort-common", "desc"), ["c16", "c8", "c4", "c2", "c1"]);
    assert_eq!(order("--sort-common=descending", "desc2"), ["c16", "c8", "c4", "c2", "c1"]);
    assert_eq!(order("--sort-common=ascending", "asc"), ["c1", "c2", "c4", "c8", "c16"]);
}

/// Gold PR 10979 (arj): a linker script with a SECTIONS clause passed as an
/// ordinary input file (after crt1.o and friends) crashed gold. GNU ld
/// merges such a script into its default layout; the program must link
/// and run normally.
#[test]
#[ignore = "Bald shares gold PR 10979: an input script with SECTIONS switches to script layout and the program cannot start"]
fn pr_10979_sections_script_as_input_file_links_runnable_program() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "m.c", "#include <stdio.h>\nint main(void) { puts(\"hi\"); return 0; }\n", &[]);
    f.write("stripgcc.lnk", "SECTIONS\n{\n /DISCARD/ : { *(.comment) *(.note) *(.stab) *(.stabstr) }\n}\n");
    f.driver_link_ok("gcc", &["-s", "stripgcc.lnk", "m.o", "-o", "today"]);
    let run = f.exec("today");
    assert_eq!(stdout(&run), "hi\n", "program linked with an input SECTIONS script:\n{}", stderr(&run));
    assert!(f.section("today", ".comment").is_none(), "the script's /DISCARD/ must apply");
}

/// Gold PR 10979 (klibc): with `-Ttext`, gold put the file and program
/// headers into the text segment at the wrong place and hit an internal
/// error. `.text` must land at the requested address and the program run.
#[test]
fn pr_10979_ttext_static_program_runs() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "s",
        "\t.text\n\t.globl _start\n_start:\n\tmov msg(%rip), %edi\n\tmov $60, %eax\n\tsyscall\n\
         \t.data\nmsg:\n\t.long 7\n",
    );
    f.gold_ok(&["-Ttext", "0x10000000", "s.o", "-o", "st"]);
    assert_eq!(f.section("st", ".text").map(|s| s.0), Some(0x10000000));
    assert_eq!(f.exec("st").status.code(), Some(7));
}

/// Gold PR 11072: gold copied input `.gnu_debuglink` sections into the
/// output, so a later `objcopy --add-gnu-debuglink` failed. Input
/// `.gnu_debuglink` sections must be dropped, as GNU ld does.
#[test]
#[ignore = "Bald shares gold PR 11072: copies input .gnu_debuglink sections into the output"]
fn pr_11072_input_gnu_debuglink_is_dropped() {
    let Some(f) = Fixture::new(&["as", "objcopy", "readelf"]) else { return };
    f.asm("a", "\t.text\n\t.globl f\nf:\n\tret\n");
    f.write("a.debug", "debug\n");
    f.run_ok("objcopy", &["--add-gnu-debuglink=a.debug", "a.o", "a2.o"]);
    assert!(f.section("a2.o", ".gnu_debuglink").is_some(), "input needs a .gnu_debuglink");
    f.gold_ok(&["-shared", "a2.o", "-o", "l.so"]);
    assert!(f.section("l.so", ".gnu_debuglink").is_none(), "{}", f.readelf(&["-S"], "l.so"));
    f.write("l.debug", "debug\n");
    let out = f.run_ok("objcopy", &["--add-gnu-debuglink=l.debug", "l.so", "l2.so"]);
    assert!(!stderr(&out).contains("already exists"), "{}", stderr(&out));
}

/// Gold PR 11108: a reference from `.debug_info` to a global symbol defined
/// in a section the linker script discards was an "undefined reference"
/// error (Linux allyesconfig). GNU ld accepts it and resolves the debug
/// reference to 0.
#[test]
fn pr_11108_debug_reference_to_symbol_in_discarded_section_links() {
    let Some(f) = Fixture::new(&["as", "readelf"]) else { return };
    f.asm(
        "a",
        "\t.text\n\t.globl _start\n_start:\n\tret\n\t.section .discard,\"aw\",@progbits\n\
         \t.globl __pcpu_scope_xfsstats\n__pcpu_scope_xfsstats:\n\t.byte 0\n\
         \t.section .debug_info,\"\",@progbits\n\t.quad __pcpu_scope_xfsstats\n\t.quad _start\n",
    );
    f.write(
        "s.t",
        "SECTIONS {\n  . = 0x400000 + SIZEOF_HEADERS;\n  .text : { *(.text) }\n\
         .debug_info 0 : { *(.debug_info) }\n  /DISCARD/ : { *(.discard) }\n}\n",
    );
    f.gold_ok(&["-T", "s.t", "a.o", "-o", "out"]);
    let debug = f.section_bytes("out", ".debug_info");
    assert_eq!(u64::from_le_bytes(debug[0..8].try_into().unwrap()), 0);
    assert_eq!(Some(u64::from_le_bytes(debug[8..16].try_into().unwrap())), f.symbol("out", "_start"));
}
