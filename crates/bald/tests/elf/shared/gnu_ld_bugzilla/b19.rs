//! Batch b19: GNU ld PRs 17553-18355.

use super::*;

/// One section header of a little-endian ELF file.
struct B19Section {
    name: String,
    kind: u32,
    addr: u64,
    offset: u64,
    size: u64,
}

/// A little-endian ELF file's bytes, `e_shoff` and section headers.
struct B19Elf {
    bytes: Vec<u8>,
    shoff: u64,
    sections: Vec<B19Section>,
}

impl B19Elf {
    fn section(&self, name: &str) -> &B19Section {
        self.sections.iter().find(|s| s.name == name).unwrap_or_else(|| panic!("no section {name}"))
    }

    fn contents(&self, name: &str) -> &[u8] {
        let section = self.section(name);
        &self.bytes[section.offset as usize..(section.offset + section.size) as usize]
    }
}

fn b19_read_elf(path: &Path) -> B19Elf {
    let bytes = std::fs::read(path).unwrap();
    assert_eq!(&bytes[..4], b"\x7fELF", "{}", path.display());
    assert_eq!(bytes[5], 1, "{}: expected a little-endian ELF file", path.display());
    let wide = bytes[4] == 2;
    let num = |at: usize, len: usize| bytes[at..at + len].iter().rev().fold(0u64, |v, b| v << 8 | u64::from(*b));
    let (shoff, entsize, count, strndx) = if wide {
        (num(0x28, 8), num(0x3a, 2), num(0x3c, 2), num(0x3e, 2))
    } else {
        (num(0x20, 4), num(0x2e, 2), num(0x30, 2), num(0x32, 2))
    };
    let header = |index: u64| {
        let at = (shoff + index * entsize) as usize;
        let (addr, offset, size) = if wide {
            (num(at + 16, 8), num(at + 24, 8), num(at + 32, 8))
        } else {
            (num(at + 12, 4), num(at + 16, 4), num(at + 20, 4))
        };
        (num(at, 4) as usize, num(at + 4, 4) as u32, addr, offset, size)
    };
    let strtab = header(strndx).3 as usize;
    let sections = (0..count)
        .map(|index| {
            let (name, kind, addr, offset, size) = header(index);
            let start = strtab + name;
            let end = start + bytes[start..].iter().position(|b| *b == 0).unwrap();
            B19Section { name: String::from_utf8_lossy(&bytes[start..end]).into_owned(), kind, addr, offset, size }
        })
        .collect();
    B19Elf { bytes, shoff, sections }
}

/// Does `gcc -m32` link a program (32-bit C library present)?
fn b19_have_m32(t: &TestDir) -> bool {
    let probe = t.path("probe32.c");
    std::fs::write(&probe, "int main (void) { return 0; }\n").unwrap();
    if !link_with(driver(t, "gcc"), &["-m32"], &[&probe], &t.path("probe32")).status.success() {
        eprintln!("skipping: no i386 C library");
        return false;
    }
    true
}

/// PR ld/17553: SH-4 shared libraries built from C++ objects sharing an
/// inline throwing function (a COMDAT with its own FDE) failed with
/// ".eh_frame_hdr table[0] FDE at ... overlaps table[1] FDE".
/// Checks the library links and exceptions thrown from both copies unwind
/// through the `.eh_frame_hdr` search table under qemu.
#[test]
fn pr_17553_sh4_eh_frame_hdr_with_comdat_fdes() {
    if !have(&["sh4-linux-gnu-g++", "qemu-sh4-static"]) {
        return;
    }
    let t = TestDir::new();
    let inline = "class X { public: ~X() {} };\n\
                  inline int xkcd_rand() { X x; throw 4; return 4; }\n";
    let test1 =
        cc(&t, "sh4-linux-gnu-g++", &["-fPIC"], "test1.cpp", &format!("{inline}int f1() {{ return xkcd_rand(); }}\n"));
    let test2 =
        cc(&t, "sh4-linux-gnu-g++", &["-fPIC"], "test2.cpp", &format!("{inline}int f2() {{ return xkcd_rand(); }}\n"));
    let lib = t.path("libtest.so");
    let out = link_with(driver(&t, "sh4-linux-gnu-g++"), &["-shared"], &[&test1, &test2], &lib);
    let stderr = assert_success(&out);
    assert!(!stderr.contains("overlaps"), "{stderr}");
    assert!(readelf_stdout(&["-lW"], &lib).contains("GNU_EH_FRAME"));
    write(
        &t,
        "main.cpp",
        "#include <cstdio>\nint f1(); int f2();\n\
         int main() { int n = 0; try { f1(); } catch (int e) { n += e; }\n\
         try { f2(); } catch (int e) { n += e; } std::printf(\"%d\\n\", n); return 0; }\n",
    );
    let exe = t.path("main");
    let rpath = format!("-Wl,-rpath,{}", t.dir.path().display());
    let out = driver(&t, "sh4-linux-gnu-g++").args(["main.cpp", "libtest.so", &rpath, "-o"]).arg(&exe).output();
    assert_success(&out.unwrap());
    let ran = qemu_run("qemu-sh4-static", "/usr/sh4-linux-gnu", &exe);
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "8\n", "{ran:?}");
}

/// PR ld/17666: `ld -r` could write a relocation section whose entries were
/// not in offset order when inputs' sections came in different orders.
/// Checks the merged `.rela.data` of the PR's two objects is sorted.
#[test]
fn pr_17666_relocatable_link_sorts_relocations() {
    if !elf_x86_64_host() || !have(&["as", "objcopy"]) {
        return;
    }
    let t = TestDir::new();
    let text1 = gas(
        &t,
        "as",
        &["--64"],
        "text1.s",
        " .section \".text1\",\"ax\",%progbits\n.L1:\n .dc.a .L2\n\n .data\n.L2:\n .dc.a .L1\n",
    );
    let text = gas(&t, "as", &["--64"], "text.s", " .text\n.L1:\n .dc.a .L2\n\n .data\n.L2:\n .dc.a .L1\n");
    // Remove the empty sections, as the PR does.
    checked(Command::new("objcopy").args(["-R", ".text", "-R", ".bss"]).arg(&text1));
    checked(Command::new("objcopy").args(["-R", ".bss"]).arg(&text));
    let out = t.path("out.o");
    assert_success(&ld(&["-r"], &[&text1, &text], &out));
    let relocs = objdump(&["-r", "-j", ".data"], &out);
    let offsets: Vec<u64> = relocs
        .lines()
        .filter(|l| l.contains("R_X86_64_64"))
        .map(|l| u64::from_str_radix(l.split_whitespace().next().unwrap(), 16).unwrap())
        .collect();
    assert_eq!(offsets.len(), 2, "{relocs}");
    assert!(offsets.windows(2).all(|w| w[0] < w[1]), "{relocs}");
}

/// PR ld/17739: SH `--gc-sections` decremented GOT reference counts for
/// GOTOFF relocations in collected sections that had never counted them,
/// tripping a BFD assertion.
/// Checks the PR's reduction links without a complaint and the kept
/// `foo@GOT` word indexes a GOT slot that the loader fills with `foo`.
#[test]
fn pr_17739_sh4_gc_sections_with_gotoff_in_dropped_section() {
    if !have(&["sh4-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "sh4-linux-gnu-as",
        &[],
        "pr17739.s",
        "\t.section data.kept,\"aw\"\n\t.globl foo\nfoo:\n\t.long foo@GOT\n\n\
         \t.section data.omitted,\"aw\"\n\t.long foo@GOTOFF\n",
    );
    let lib = t.path("libpr17739.so");
    let stderr = assert_success(&ld(&["--gc-sections", "-shared"], &[&object], &lib));
    assert!(!stderr.contains("assert"), "{stderr}");
    let elf = b19_read_elf(&lib);
    let offset = u64::from(u32::from_le_bytes(elf.contents("data.kept").try_into().unwrap()));
    let symbols = readelf_stdout(&["-sW"], &lib);
    let got = symbols
        .lines()
        .find(|l| l.ends_with(" _GLOBAL_OFFSET_TABLE_"))
        .map(|l| u64::from_str_radix(l.split_whitespace().nth(1).unwrap(), 16).unwrap())
        .unwrap_or_else(|| panic!("{symbols}"));
    let slot = format!("{:08x} ", got + offset);
    let relocs = readelf_stdout(&["-rW"], &lib);
    assert!(
        relocs.lines().any(|l| l.starts_with(&slot) && l.contains("R_SH_GLOB_DAT") && l.contains(" foo")),
        "GOT slot {slot}not filled with foo:\n{relocs}"
    );
}

/// PR ld/17742: with `--as-needed`, ppc64 ld merged an ELFv1 shared
/// library's flags (abiv1) into output started from an object with flags 0
/// and failed: "ABI version 1 is not compatible with ABI version 0 output".
/// Checks the PR's link succeeds, with and without `--as-needed`.
#[test]
fn pr_17742_ppc64_abiv1_library_with_unmarked_object() {
    if !have(&["powerpc64-linux-gnu-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(&t, "powerpc64-linux-gnu-gcc", &["-mabi=elfv1", "-fPIC"], "foo.c", "int x;\n");
    let header = readelf_stdout(&["-h"], &object);
    assert!(header.contains("Flags:                             0x0"), "{header}");
    // A function gives the library an `.opd` and so the abiv1 marking.
    let lib_object =
        cc(&t, "powerpc64-linux-gnu-gcc", &["-mabi=elfv1", "-fPIC"], "lib.c", "int y;\nint f(void) { return y; }\n");
    let lib = t.path("foo.so");
    assert_success(&ld(&["-shared"], &[&lib_object], &lib));
    assert!(readelf_stdout(&["-h"], &lib).contains("abiv1"));
    for flags in [&["-shared", "--eh-frame-hdr"][..], &["-shared", "--eh-frame-hdr", "--as-needed"]] {
        let stderr = assert_success(&ld(flags, &[&object, &lib], &t.path("a.out")));
        assert!(!stderr.contains("not compatible"), "{flags:?}: {stderr}");
    }
}

/// PR ld/17900: in a script pulled in by `INCLUDE`, a memory region
/// attribute list with `!` not followed by a space (`(!rx)`) failed to
/// parse.
/// Checks `(!rx)` and `(w!x)` regions from an included file parse and place
/// `.data` in the RAM region, explicitly and by attributes.
#[test]
fn pr_17900_included_memory_attributes_with_exclamation_mark() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &["--64"], "m.s", ".text\n.globl _start\n_start: ret\n.data\n.long 1\n");
    let cases = [("(!rx)", "> rom", "> ram"), ("(w!x)", "", "")];
    for (attributes, text_region, data_region) in cases {
        write(
            &t,
            "mem.ld",
            &format!(
                "MEMORY\n{{\n  rom (rx) : ORIGIN = 0x400000, LENGTH = 64M\n\
                 \x20 ram {attributes} : ORIGIN = 0x48000000, LENGTH = 32M\n}}\n"
            ),
        );
        write(
            &t,
            "main.ld",
            &format!(
                "INCLUDE mem.ld\nSECTIONS\n{{\n  .text : {{ *(.text) }} {text_region}\n\
                 \x20 .data : {{ *(.data) }} {data_region}\n}}\n"
            ),
        );
        let exe = t.path("m");
        let out = gnu().current_dir(t.dir.path()).args(["-T", "main.ld"]).arg(&object).arg("-o").arg(&exe).output();
        assert_success(&out.unwrap());
        let elf = b19_read_elf(&exe);
        assert_eq!(elf.section(".text").addr, 0x400000, "{attributes}");
        assert_eq!(elf.section(".data").addr, 0x4800_0000, "{attributes}");
    }
}

/// PR ld/17952: when an archive member referenced a symbol only a library's
/// DT_NEEDED dependency defined, ld blamed the library on the command line
/// ("libc2.so: undefined reference to symbol ... DSO missing from command
/// line"), not the member that needed it.
/// Checks the error names the archive member and the symbol.
#[test]
fn pr_17952_archive_member_named_for_symbol_of_indirect_library() {
    if !elf_x86_64_host() || !have(&["gcc", "ar"]) {
        return;
    }
    let t = TestDir::new();
    let r = cc(&t, "gcc", &["-fPIC"], "r.c", "int rfunc(void) { return 1; }\n");
    let c = cc(&t, "gcc", &["-fPIC"], "c.c", "int rfunc(void);\nint cfunc(void) { return rfunc(); }\n");
    let ft = cc(&t, "gcc", &["-fPIC"], "ft.c", "int rfunc(void);\nint ftfunc(void) { return rfunc(); }\n");
    let main = cc(
        &t,
        "gcc",
        &[],
        "m.c",
        "int cfunc(void);\nint ftfunc(void);\nint main(void) { return cfunc() + ftfunc(); }\n",
    );
    assert_success(&link_with(driver(&t, "gcc"), &["-shared"], &[&r], &t.path("libr.so")));
    assert_success(&link_with(driver(&t, "gcc"), &["-shared", "-L.", "-lr"], &[&c], &t.path("libc2.so")));
    checked(Command::new("ar").arg("rcs").arg(t.path("libft.a")).arg(&ft));
    let out = link_with(driver(&t, "gcc"), &["libc2.so", "libft.a", "-Wl,-rpath-link,."], &[&main], &t.path("m"));
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!stderr.contains("panicked"), "{stderr}");
    assert!(stderr.contains("libft.a(ft.o)") && stderr.contains("rfunc"), "{stderr}");
    assert!(!stderr.contains("libc2.so: undefined reference"), "{stderr}");
}

/// PR ld/17973: the STT_FILE symbol of an LTO output object named a
/// temporary file, so LTO executables could not be reproduced exactly.
/// Checks two identical GCC LTO links give the same `.symtab` with no
/// temporary `ltrans` names.
#[test]
fn pr_17973_lto_output_has_no_temporary_file_symbols() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let l1 = cc(
        &t,
        "gcc",
        &["-O2", "-flto"],
        "l1.c",
        "static int __attribute__((noinline)) s(int x) { return x + 1; }\n\
         static int cnt;\nint f(int x) { cnt++; return s(x) + cnt - 1; }\n",
    );
    let l2 = cc(&t, "gcc", &["-O2", "-flto"], "l2.c", "int f(int);\nint main(void) { return f(41) - 42; }\n");
    let mut tables = Vec::new();
    for name in ["lto1", "lto2"] {
        let exe = t.path(name);
        assert_success(&link_with(driver(&t, "gcc"), &["-O2", "-flto"], &[&l1, &l2], &exe));
        assert_eq!(run(&exe).status.code(), Some(0));
        let symbols = readelf_stdout(&["-sW"], &exe);
        let files: Vec<&str> = symbols.lines().filter(|l| l.contains(" FILE ")).collect();
        assert!(files.iter().all(|l| !l.contains("ltrans") && !l.contains("/tmp")), "{symbols}");
        tables.push(symbols);
    }
    assert_eq!(tables[0], tables[1]);
}

/// PR ld/17975: the empty-name STT_FILE symbol that ends the last file's
/// locals was placed after forced-local (hidden) symbols, so those looked
/// like locals of the last input file.
/// Checks a hidden definition from `global.o` follows an empty FILE symbol,
/// not `bar.o`'s.
#[test]
fn pr_17975_forced_local_symbols_follow_null_file_symbol() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let foo = gas(&t, "as", &["--64"], "foo.s", "\t.data\nfoo:\n\t.dc.a bar\n");
    let bar = gas(&t, "as", &["--64"], "bar.s", "\t.data\nfoo:\n\t.dc.a bar\n");
    let global = gas(&t, "as", &["--64"], "global.s", "\t.data\n\t.hidden foo\n\t.global foo\nfoo:\n\t.dc.a bar\n");
    let lib = t.path("hidden.so");
    assert_success(&ld(&["-shared"], &[&foo, &bar, &global], &lib));
    let symbols = readelf_stdout(&["-sW"], &lib);
    let symtab = symbols.split("'.symtab'").nth(1).unwrap_or_else(|| panic!("{symbols}"));
    let mut file = None;
    let mut owners = Vec::new();
    for line in symtab.lines() {
        let fields: Vec<&str> = line.split_whitespace().collect();
        if fields.len() >= 7 && fields[3] == "FILE" {
            file = Some(fields.get(7).copied().unwrap_or(""));
        } else if fields.len() == 8 && fields[7] == "foo" {
            owners.push(file);
        }
    }
    assert_eq!(owners, [Some("foo.o"), Some("bar.o"), Some("")], "{symtab}");
}

/// PR ld/18176: aligning the end of PT_GNU_RELRO with file padding could
/// add up to a whole maximum page (2 MiB here) to the output.
/// Checks upstream's layout ends PT_GNU_RELRO on a common-page boundary and
/// adds no maximum page of padding beyond the one the script's addresses
/// require.
#[test]
fn pr_18176_relro_alignment_does_not_pad_a_max_page() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let sections: [(&str, &str, u32, u32); 18] = [
        (".init", "\"ax\",@progbits", 2, 0x1a),
        (".text", "\"ax\",@progbits", 4, 0x3ab96),
        (".fini", "\"ax\",@progbits", 2, 0x9),
        (".foo_hdr", "\"a\",@progbits", 2, 0xd14),
        (".foo", "\"a\",@progbits", 3, 0x4d5c),
        (".rodata", "\"a\",@progbits", 6, 0xa54d),
        (".xxx", "\"a\",@progbits", 0, 0xf43),
        (".yyy", "\"aw\",@progbits", 0, 0x1),
        (".init_array", "\"aw\",@init_array", 3, 0x10),
        (".fini_array", "\"aw\",@fini_array", 3, 0x8),
        (".tdata", "\"awT\",@progbits", 3, 0x4),
        (".tbss", "\"awT\",@nobits", 3, 0x40),
        (".data.rel.ro", "\"aw\",@progbits", 6, 0x1b60),
        (".jcr", "\"aw\",@progbits", 3, 0x8),
        (".bar", "\"aw\",@progbits", 3, 0x640),
        (".data", "\"aw\",@progbits", 5, 0x70),
        (".bss", "\"aw\",@nobits", 6, 0x8a0),
        ("BUS_ERROR_MAP", "\"aw\",@progbits", 3, 0x230),
    ];
    let source: String = sections
        .iter()
        .map(|(name, flags, align, size)| {
            format!("\t.section {name},{flags}\n\t.p2align {align}\n\t.space {size:#x}\n")
        })
        .collect();
    let object = gas(&t, "as", &["--64"], "pr18176.s", &source);
    write(
        &t,
        "pr18176.t",
        "SECTIONS\n{\n  . = SEGMENT_START(\"text-segment\", 0) + SIZEOF_HEADERS;\n\
         \x20 .hash : { *(.hash) }\n  .gnu.hash : { *(.gnu.hash) }\n  .dynsym : { *(.dynsym) }\n\
         \x20 .dynstr : { *(.dynstr) }\n  .init : { *(.init) }\n  .text : { *(.text) }\n  .fini : { *(.fini) }\n\
         \x20 .rodata : { *(.rodata) }\n  .foo_hdr : { *(.foo_hdr) }\n  .foo : { *(.foo) }\n  .xxx : { *(.xxx) }\n\
         \x20 . = ALIGN (CONSTANT (MAXPAGESIZE)) - ((CONSTANT (MAXPAGESIZE) - .) & (CONSTANT (MAXPAGESIZE) - 1));\n\
         \x20 . = DATA_SEGMENT_ALIGN (CONSTANT (MAXPAGESIZE), CONSTANT (COMMONPAGESIZE));\n\
         \x20 .yyy : { *(.yyy) }\n  .tdata : { *(.tdata) }\n  .tbss : { *(.tbss) }\n\
         \x20 .init_array : { *(.init_array) }\n  .fini_array : { *(.fini_array) }\n  .jcr : { *(.jcr) }\n\
         \x20 .data.rel.ro : { *(.data.rel.ro .data.rel.ro.*) }\n  .dynamic : { *(.dynamic) }\n\
         \x20 .bar : { *(.bar) }\n  . = DATA_SEGMENT_RELRO_END (SIZEOF (.got.plt) >= 24 ? 24 : 0, .);\n\
         \x20 .got.plt : { *(.got.plt) }\n  .data : { *(.data) }\n  __bss_start = .;\n\
         \x20 .bss : { *(.bss) . = ALIGN(. != 0 ? 64 / 8 : 1); }\n  . = ALIGN(64 / 8);\n\
         \x20 _end = .; PROVIDE (end = .);\n  . = DATA_SEGMENT_END (.);\n  /DISCARD/ : { *(*) }\n}\n",
    );
    let lib = t.path("pr18176.so");
    let script = t.path("pr18176.t");
    let page_sizes = ["-z", "max-page-size=0x200000", "-z", "common-page-size=0x1000"];
    let flags = [&["-shared", "-z", "relro", "-T", script.to_str().unwrap()][..], &page_sizes].concat();
    assert_success(&ld(&flags, &[&object], &lib));
    let headers = readelf_stdout(&["-lW"], &lib);
    let relro: Vec<u64> = headers
        .lines()
        .find(|l| l.trim_start().starts_with("GNU_RELRO"))
        .unwrap_or_else(|| panic!("{headers}"))
        .split_whitespace()
        .skip(1)
        .take(5)
        .map(|f| u64::from_str_radix(f.trim_start_matches("0x"), 16).unwrap())
        .collect();
    assert_eq!((relro[1] + relro[4]) % 0x1000, 0, "{headers}");
    let size = std::fs::metadata(&lib).unwrap().len();
    // The script puts the RELRO start near 4 MiB - 0x2300, which needs a
    // file offset near 2 MiB; the unfixed linker wrote 2.3 MiB.
    assert!(size < 0x210000, "{size:#x} bytes:\n{headers}");
}

/// PR ld/18250: ld crashed searching an archive's symbol table when its
/// members were LLVM bitcode claimed by the LTO plugin (a common symbol in
/// one member triggered the check).
/// Checks clang `-flto` objects, two of them in an llvm-ar archive, link
/// and run.
#[test]
fn pr_18250_clang_lto_archive_members_with_common_symbol() {
    if !elf_x86_64_host() || !have(&["clang", "llvm-ar"]) || !clang_llvmgold_available() {
        return;
    }
    let t = TestDir::new();
    let flags = ["-O2", "-flto", "-fcommon"];
    let prog = cc(
        &t,
        "clang",
        &flags,
        "prog.c",
        "extern void set_it();\nextern void show_it();\nint main() { set_it(); show_it(); }\n",
    );
    let test1 = cc(
        &t,
        "clang",
        &flags,
        "test1.c",
        "#include <string.h>\nextern char buf[1000];\n\
         __attribute__((noinline)) void set_it() { strcpy(buf, \"Hello World\\n\"); }\n",
    );
    let test2 = cc(
        &t,
        "clang",
        &flags,
        "test2.c",
        "#include <stdio.h>\nchar buf[1000];\n__attribute__((noinline)) void show_it() { printf(\"%s\", buf); }\n",
    );
    let archive = t.path("libt.a");
    checked(Command::new("llvm-ar").arg("scr").arg(&archive).arg(&test1).arg(&test2));
    let exe = t.path("prog");
    assert_success(&link_with(driver(&t, "clang"), &["-flto"], &[&prog, &archive], &exe));
    assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "Hello World\n");
}

/// PR ld/18270: AArch64 GOT references to local symbols
/// (`R_AARCH64_ADR_GOT_PAGE`/`LD64_GOT_LO12_NC` against a section symbol)
/// got no GOT entry, ending in "relocation truncated to fit".
/// Checks such a reference loads the local's address in PIE, static and
/// shared-library links under qemu.
#[test]
fn pr_18270_aarch64_got_reference_to_local_symbol() {
    if !have(&["aarch64-linux-gnu-gcc", "aarch64-linux-gnu-as", "aarch64-linux-gnu-objdump", "qemu-aarch64-static"]) {
        return;
    }
    let t = TestDir::new();
    let get = gas(
        &t,
        "aarch64-linux-gnu-as",
        &[],
        "get.s",
        "\t.text\n\t.globl get\n\t.type get, %function\nget:\n\tadrp x0, :got:lvar\n\
         \tldr x0, [x0, #:got_lo12:lvar]\n\tret\n\t.size get, .-get\n\
         \t.data\n\t.p2align 3\nlvar:\n\t.quad 0x1234\n\t.section .note.GNU-stack,\"\",%progbits\n",
    );
    let relocs = tool_stdout("aarch64-linux-gnu-objdump", &["-r"], &get);
    assert!(relocs.contains("R_AARCH64_LD64_GOT_LO12_NC  .data"), "{relocs}");
    write(
        &t,
        "m.c",
        "#include <stdio.h>\nlong *get(void);\nint main(void) { printf(\"%lx\\n\", *get()); return 0; }\n",
    );
    let lib = t.path("libget.so");
    assert_success(&link_with(driver(&t, "aarch64-linux-gnu-gcc"), &["-shared"], &[&get], &lib));
    let rpath = format!("-Wl,-rpath,{}", t.dir.path().display());
    let links: [(&str, Vec<&str>); 3] =
        [("pie", vec!["-pie", "get.o"]), ("static", vec!["-static", "get.o"]), ("dso", vec!["libget.so", &rpath])];
    for (name, args) in links {
        let exe = t.path(name);
        let out = driver(&t, "aarch64-linux-gnu-gcc").arg("m.c").args(&args).arg("-o").arg(&exe).output();
        assert_success(&out.unwrap());
        let ran = qemu_run("qemu-aarch64-static", "/usr/aarch64-linux-gnu", &exe);
        assert_eq!(String::from_utf8_lossy(&ran.stdout), "1234\n", "{name}: {ran:?}");
    }
}

/// PR ld/18277: `ld -r --compress-debug-sections=zlib` compressed small
/// debug sections even when the result was larger (`.zdebug_aranges` 0x25
/// bytes for 0x20).
/// Checks no debug section grows while a large compressible one is
/// compressed.
#[test]
fn pr_18277_compression_never_grows_debug_sections() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let small = gas(
        &t,
        "as",
        &["--64"],
        "small.s",
        "\t.text\nfunc:\n\tret\n\t.section .debug_aranges,\"\",@progbits\n\t.long 0x1c\n\t.value 2\n\t.long 0\n\
         \t.byte 8, 0\n\t.value 0, 0\n\t.quad func\n\t.quad 1\n\t.quad 0, 0\n\
         \t.section .debug_abbrev,\"\",@progbits\n\t.byte 1, 0x11, 0, 0, 0\n",
    );
    let strings: String = (0..200).map(|i| format!("\t.asciz \"{}{i}\"\n", "a".repeat(48))).collect();
    let big = gas(&t, "as", &["--64"], "big.s", &format!("\t.section .debug_str,\"MS\",@progbits,1\n{strings}"));
    for style in ["zlib", "zlib-gabi"] {
        let out = t.path(&format!("{style}.o"));
        let option = format!("--compress-debug-sections={style}");
        assert_success(&ld(&["-r", option.as_str()], &[&small, &big], &out));
        let elf = b19_read_elf(&out);
        for (name, size) in [(".debug_aranges", 0x30), (".debug_abbrev", 5)] {
            let section = elf.sections.iter().find(|s| s.name == name || s.name == name.replace(".debug", ".zdebug"));
            let section = section.unwrap_or_else(|| panic!("{style}: no {name}"));
            assert!(section.size <= size, "{style}: {} is {:#x} bytes, was {size:#x}", section.name, section.size);
        }
        let sections = readelf_stdout(&["-SW"], &out);
        let debug_str = sections.lines().find(|l| l.contains("debug_str")).unwrap_or_else(|| panic!("{sections}"));
        assert!(debug_str.contains("zdebug_str") || debug_str.contains(" MSC "), "{style}: {sections}");
    }
}

/// PR ld/18289: an i386 PIE's `@GOTOFF` reference to a C library variable
/// (`optopt`) was refused ("relocation R_386_GOTOFF against undefined
/// symbol ... can not be used when making a shared object") instead of
/// copying the variable into the PIE.
/// Checks the PIE links and the GOTOFF load sees the value `main` stored.
#[test]
fn pr_18289_i386_pie_gotoff_to_library_variable() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    if !b19_have_m32(&t) {
        return;
    }
    let get = gas(
        &t,
        "as",
        &["--32"],
        "get.s",
        "\t.text\n\t.globl get\n\t.type get, @function\nget:\n\tcall __x86.get_pc_thunk.ax\n\
         \taddl $_GLOBAL_OFFSET_TABLE_, %eax\n\tmovl optopt@GOTOFF(%eax), %eax\n\tret\n\
         \t.section .text.__x86.get_pc_thunk.ax,\"axG\",@progbits,__x86.get_pc_thunk.ax,comdat\n\
         \t.globl __x86.get_pc_thunk.ax\n\t.hidden __x86.get_pc_thunk.ax\n\t.type __x86.get_pc_thunk.ax, @function\n\
         __x86.get_pc_thunk.ax:\n\tmovl (%esp), %eax\n\tret\n\t.section .note.GNU-stack,\"\",@progbits\n",
    );
    write(
        &t,
        "m.c",
        "#include <stdio.h>\n#include <unistd.h>\nint get(void);\n\
         int main(void) { optopt = 4; printf(\"%d\\n\", get()); return 0; }\n",
    );
    let exe = t.path("pie");
    let out = driver(&t, "gcc").args(["-m32", "-fPIE", "-pie", "m.c"]).arg(&get).arg("-o").arg(&exe).output();
    assert_success(&out.unwrap());
    assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "4\n");
}

/// PR ld/18344: newlines inside a script's `INPUT(...)` list were echoed to
/// stdout as blank lines (and not counted as lines).
/// Checks linking through multi-line `INPUT`/`GROUP` lists prints nothing
/// to stdout and a later syntax error reports the right line.
#[test]
fn pr_18344_newlines_in_input_lists_are_not_echoed() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    gas(&t, "as", &["--64"], "start.s", "\t.text\n\t.globl _start\n_start:\n\tret\n");
    gas(&t, "as", &["--64"], "v.s", "\t.data\n\t.globl v\nv:\n\t.long 1\n");
    write(&t, "good.t", "INPUT(\nstart.o\n)\nGROUP(\nv.o\n)\n");
    let out = gnu().current_dir(t.dir.path()).args(["-T", "good.t", "-o", "good"]).output().unwrap();
    let stderr = assert_success(&out);
    assert!(out.stdout.is_empty(), "stdout: {:?}", String::from_utf8_lossy(&out.stdout));
    assert!(!stderr.lines().any(|l| l.trim().is_empty()), "{stderr:?}");
    write(&t, "bad.t", "INPUT(\nstart.o\n\n\n)\n.text : { *(.text) }\n");
    let out = gnu().current_dir(t.dir.path()).args(["-T", "bad.t", "-o", "bad"]).output().unwrap();
    let stderr = rejected(&out);
    assert!(out.stdout.is_empty(), "stdout: {:?}", String::from_utf8_lossy(&out.stdout));
    assert!(stderr.contains("line 6") || stderr.contains("bad.t:6"), "{stderr}");
}

/// PR ld/17773: with `-s`, i386 ld left a 4-byte gap between the last
/// section and the section header table.
/// Checks the section headers directly follow `.shstrtab` (4-byte aligned).
#[test]
#[ignore = "Bald has this bug (GNU ld PR 17773): ELF32 e_shoff aligned to 8, leaves gap after .shstrtab (i386) (cosmetic)"]
fn pr_17773_i386_strip_all_leaves_no_gap_before_section_headers() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &["--32"], "gap.s", ".global _start\n_start: hlt\n");
    let exe = t.path("gap");
    assert_success(&ld(&["-m", "elf_i386", "-s"], &[&object], &exe));
    b19_assert_no_gap_before_section_headers(&exe);
}

/// PR ld/17618: x86-64 PLT entries reach `.got.plt` with 32-bit PC-relative
/// displacements, and ld did not check them for overflow, writing a PLT
/// that jumped through the wrong address.
/// Checks a library whose script puts `.got.plt` 2.25 GiB above `.plt` is
/// either refused with a diagnostic or has every PLT displacement land in
/// `.got.plt`.
#[test]
fn pr_17618_plt_displacement_overflow_is_not_silent() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--64"],
        "pr17618.s",
        "\t.text\n\t.globl foo\n\t.type foo, @function\nfoo:\n\tcall bar@PLT\n\tret\n\
         \t.section .note.GNU-stack,\"\",@progbits\n",
    );
    write(
        &t,
        "pr17618.t",
        "SECTIONS {\n  . = 0x1000;\n  .plt : { *(.plt) }\n  .text : { *(.text) }\n  . = 0x90000000;\n\
         \x20 .dynamic : { *(.dynamic) }\n  .got : { *(.got) }\n  .got.plt : { *(.got.plt) }\n}\n",
    );
    let lib = t.path("libpr17618.so");
    let out = ld(&["-shared", "-T", t.path("pr17618.t").to_str().unwrap()], &[&object], &lib);
    if !out.status.success() {
        rejected(&out);
        return;
    }
    let elf = b19_read_elf(&lib);
    let plt = elf.section(".plt");
    let got = elf.section(".got.plt");
    let code = elf.contents(".plt");
    let mut checked_slots = 0;
    for at in 0..code.len().saturating_sub(5) {
        // `jmp *disp(%rip)` and `push disp(%rip)`.
        if code[at] == 0xff && matches!(code[at + 1], 0x25 | 0x35) {
            let disp = i32::from_le_bytes(code[at + 2..at + 6].try_into().unwrap());
            let target = (plt.addr + at as u64 + 6).wrapping_add(disp as i64 as u64);
            assert!(
                (got.addr..got.addr + got.size).contains(&target),
                "PLT+{at:#x} reaches {target:#x}, outside .got.plt {:#x}..{:#x}",
                got.addr,
                got.addr + got.size
            );
            checked_slots += 1;
        }
    }
    assert!(checked_slots > 0, "no RIP-relative PLT operands found");
}

/// PR ld/17842: the PR 17773 gap appeared on ARM as well, after
/// `.shstrtab`.
/// Checks an ARM `-s` link puts the section headers right after the last
/// section (4-byte aligned).
#[test]
#[ignore = "Bald has this bug (GNU ld PR 17842): same on ARM (cosmetic)"]
fn pr_17842_arm_strip_all_leaves_no_gap_before_section_headers() {
    if !have(&["arm-linux-gnueabihf-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "arm-linux-gnueabihf-as", &[], "gap.s", " .text\n .global _start\n_start:\n .long 0\n");
    let exe = t.path("gap");
    assert_success(&ld(&["-s"], &[&object], &exe));
    b19_assert_no_gap_before_section_headers(&exe);
}

/// PR ld/17847: a PIE's PC32 reference to an undefined symbol was reported
/// as undefined and then also as "can not be used when making a shared
/// object; recompile with -fPIC", which is beside the point.
/// Checks the undefined reference is reported without the `-fPIC` advice,
/// also under upstream's `--noinhibit-exec -z notext`.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 17847): -pie --noinhibit-exec -z notext undefined foo: bogus \"undefined weak ... recompile with -fPIC\" and exit 1"]
fn pr_17847_pie_undefined_symbol_has_no_fpic_advice() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &["--64"], "pie1.s", "\t.text\n\t.global _start\n_start:\n\tmovl\tfoo(%rip), %eax\n");
    for flags in [&["-pie"][..], &["-pie", "--noinhibit-exec", "-z", "notext"]] {
        let stderr = no_crash(&ld(flags, &[&object], &t.path("pie1")));
        assert!(stderr.contains("undefined reference to `foo'"), "{flags:?}: {stderr}");
        assert!(!stderr.contains("-fPIC"), "{flags:?}: {stderr}");
    }
}

/// PR ld/17955: on x86-64 PE, a 64-bit difference between labels in
/// different sections (`.quad a - mainCRTStartup`, GNU's R_X86_64_PC64)
/// came out 4 too large.
/// Checks the 64- and 32-bit differences equal the difference of the
/// absolute addresses written for the same two labels.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 17955): PE x86-64 R_X86_64_PC64 (cross-section .quad a-b) rejected as unsupported reloc 0xe"]
fn pr_17955_pe_x86_64_cross_section_quad_difference() {
    if !have(&["x86_64-w64-mingw32-as", "x86_64-w64-mingw32-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "pr17955.s",
        ".text\nc: .quad a - mainCRTStartup\nd: .long a - mainCRTStartup\n.long 0\n\
         e: .quad a\nf: .quad mainCRTStartup\n\
         .def mainCRTStartup\n.scl 2\n.type 32\n.endef\n.globl mainCRTStartup\nmainCRTStartup:\n  ret\n\
         .section .rdata,\"dr\"\n.p2align 3\na: .quad 0\n",
    );
    let relocs = tool_stdout("x86_64-w64-mingw32-objdump", &["-r"], &object);
    assert!(relocs.contains("R_X86_64_PC64"), "{relocs}");
    let exe = t.path("pr17955.exe");
    assert_success(&ld(&["-m", "i386pep", "-e", "mainCRTStartup"], &[&object], &exe));
    let dump = tool_stdout("x86_64-w64-mingw32-objdump", &["-s", "-j", ".text"], &exe);
    let bytes: Vec<u8> = dump
        .lines()
        .filter(|l| l.starts_with(' '))
        .take(2)
        .flat_map(|l| l.split_whitespace().skip(1).take(4).collect::<Vec<_>>())
        .flat_map(|word| {
            (0..word.len()).step_by(2).map(|i| u8::from_str_radix(&word[i..i + 2], 16).unwrap()).collect::<Vec<_>>()
        })
        .collect();
    let quad = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
    let expected = quad(16).wrapping_sub(quad(24));
    assert_eq!(quad(0), expected, "{dump}");
    assert_eq!(u64::from(u32::from_le_bytes(bytes[8..12].try_into().unwrap())), expected & 0xffff_ffff, "{dump}");
}

/// The section header table of an ELF32 file follows its last section
/// directly, padded only to the table's 4-byte alignment.
#[track_caller]
fn b19_assert_no_gap_before_section_headers(image: &Path) {
    let elf = b19_read_elf(image);
    // SHT_NULL is 0 and SHT_NOBITS 8: neither occupies file space.
    let end = elf.sections.iter().filter(|s| s.kind != 0 && s.kind != 8).map(|s| s.offset + s.size).max().unwrap();
    assert!(
        elf.shoff >= end && elf.shoff - end < 4 && elf.shoff % 4 == 0,
        "sections end at {end:#x} but the section headers start at {:#x}:\n{}",
        elf.shoff,
        readelf_stdout(&["-hSW"], image)
    );
}
