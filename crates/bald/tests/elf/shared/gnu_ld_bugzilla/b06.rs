//! Batch b06: GNU ld PRs 4437-5652.

use super::*;

/// `(type, address, size)` of section `name` in `image`, from `readelf -SW`.
fn b06_section(image: &Path, name: &str) -> (String, u64, u64) {
    let sections = readelf_stdout(&["-SW"], image);
    for line in sections.lines() {
        let fields: Vec<&str> = line.split_whitespace().collect();
        if let Some(at) = fields.iter().position(|field| *field == name) {
            if fields.len() > at + 4 && fields[at - 1].ends_with(']') {
                let hex = |i: usize| u64::from_str_radix(fields[i], 16).unwrap();
                return (fields[at + 1].to_string(), hex(at + 2), hex(at + 4));
            }
        }
    }
    panic!("no section {name}:\n{sections}");
}

/// Program headers of type `kind` in `image` as
/// `(offset, vaddr, filesz, memsz, flags, align)`, from `readelf -lW`.
fn b06_segments(image: &Path, kind: &str) -> Vec<(u64, u64, u64, u64, String, u64)> {
    let headers = readelf_stdout(&["-lW"], image);
    let hex = |field: &str| u64::from_str_radix(field.trim_start_matches("0x"), 16).unwrap();
    headers
        .lines()
        .map(|line| line.split_whitespace().collect::<Vec<_>>())
        .filter(|fields| fields.len() >= 8 && fields[0] == kind)
        .map(|fields| {
            let flags = fields[6..fields.len() - 1].concat();
            (hex(fields[1]), hex(fields[2]), hex(fields[4]), hex(fields[5]), flags, hex(fields[fields.len() - 1]))
        })
        .collect()
}

/// The value of `symbol` in `image`, from `nm`.
fn b06_symbol(image: &Path, symbol: &str) -> u64 {
    let symbols = nm(&[], image);
    let line = symbols
        .lines()
        .find(|line| line.split_whitespace().nth(2) == Some(symbol))
        .unwrap_or_else(|| panic!("no {symbol}:\n{symbols}"));
    u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
}

/// The `len` bytes of `image` at virtual address `addr`, read with
/// `objdump -s`.
fn b06_bytes_at(image: &Path, addr: u64, len: u64) -> Vec<u8> {
    let start = format!("--start-address={addr:#x}");
    let stop = format!("--stop-address={:#x}", addr + len);
    let dump = objdump(&["-s", &start, &stop], image);
    let mut hex = String::new();
    for line in dump.lines().filter(|line| line.starts_with(' ')) {
        let columns = line.split("  ").next().unwrap_or("");
        for group in columns.split_whitespace().skip(1) {
            hex.push_str(group);
        }
    }
    (0..hex.len() / 2).map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap()).collect()
}

/// The contents of section `name` in `image`, read with `objdump -s -j`.
fn b06_section_bytes(image: &Path, name: &str) -> Vec<u8> {
    let dump = objdump(&["-s", "-j", name], image);
    let mut hex = String::new();
    for line in dump.lines().filter(|line| line.starts_with(' ')) {
        let columns = line.split("  ").next().unwrap_or("");
        for group in columns.split_whitespace().skip(1) {
            hex.push_str(group);
        }
    }
    (0..hex.len() / 2).map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap()).collect()
}

fn b06_u32le(bytes: &[u8]) -> u32 {
    u32::from_le_bytes(bytes[..4].try_into().unwrap())
}

fn b06_str(path: &Path) -> &str {
    path.to_str().unwrap()
}

/// PR ld/4643: symbols defined before `MEMORY` could not be used in a
/// region's ORIGIN or LENGTH ("nonconstant expression for origin").
/// Checks regions built from such symbols place sections and give the right
/// ORIGIN/LENGTH.
#[test]
fn pr_4643_memory_regions_from_script_symbols() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "a.s", ".text\n.globl _start\n_start: nop\n.data\n.long 1\n");
    write(
        &t,
        "m.t",
        "FLASH_START = 0x10000;\nFLASH_END = 0x20000;\nRAM_START = 0x80000;\nRAM_END = 0x90000;\n\
         MEMORY {\n  FLASH : ORIGIN = FLASH_START, LENGTH = FLASH_END - FLASH_START\n\
           RAM : ORIGIN = RAM_START, LENGTH = RAM_END - RAM_START\n}\n\
         SECTIONS {\n  .text : { *(.text) } > FLASH\n  .data : { *(.data) } > RAM\n\
           flash_top = ORIGIN(FLASH) + LENGTH(FLASH);\n  ram_top = ORIGIN(RAM) + LENGTH(RAM);\n}\n",
    );
    let out = t.path("out");
    assert_success(&ld(&["-T", b06_str(&t.path("m.t"))], &[&object], &out));
    assert_eq!(b06_section(&out, ".text").1, 0x10000);
    assert_eq!(b06_section(&out, ".data").1, 0x80000);
    assert_eq!(b06_symbol(&out, "flash_top"), 0x20000);
    assert_eq!(b06_symbol(&out, "ram_top"), 0x90000);
}

/// PR ld/4701: a script moving a shared library's `.bss` to its own page
/// produced a zero-file-size LOAD whose offset was not congruent with its
/// address, and ld.so refused the library.
/// Checks every LOAD is congruent and a program using the library runs.
#[test]
fn pr_4701_bss_only_segment_is_loadable() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "bss.t",
        "SECTIONS\n{\n  . = 0 + SIZEOF_HEADERS;\n  .hash : { *(.hash) }\n  .gnu.hash : { *(.gnu.hash) }\n\
           .dynsym : { *(.dynsym) }\n  .dynstr : { *(.dynstr) }\n  .plt : { *(.plt) }\n\
           .text : { *(.text .stub .text.* .gnu.linkonce.t.*) }\n  .dynamic : { *(.dynamic) }\n\
           .got : { *(.got) }\n  .got.plt : { *(.got.plt) }\n  .data : { *(.data .data.*) }\n\
           . = ALIGN (0x10000);\n  .bss : { *(.dynbss) *(.bss .bss.*) *(COMMON) }\n\
           /DISCARD/ : { *(.*) }\n}\n",
    );
    let bss = cc(&t, "gcc", &["-fPIC"], "bss.c", "int foo;\n");
    let lib = t.path("libbss.so");
    assert_success(&ld(&["-shared", "-T", b06_str(&t.path("bss.t"))], &[&bss], &lib));
    for (offset, vaddr, _, _, _, align) in b06_segments(&lib, "LOAD") {
        assert_eq!(offset % align, vaddr % align, "LOAD at {vaddr:#x} has offset {offset:#x}");
    }
    let main = cc(
        &t,
        "gcc",
        &["-fPIE"],
        "x.c",
        "#include <stdio.h>\nextern int foo;\n\
         int main(void) { printf(\"foo: %d\\n\", foo); return 0; }\n",
    );
    let exe = t.path("x");
    assert_success(&driver(&t, "gcc").arg("-pie").arg(&main).arg(&lib).arg("-o").arg(&exe).output().unwrap());
    let out = run(&exe);
    assert_eq!(String::from_utf8_lossy(&out.stdout), "foo: 0\n", "{out:?}");
}

/// PR ld/4782: `.text SIZEOF (.text) : { ... }`, a section whose address is
/// its own size, crashed ld.
/// Checks the link succeeds and places `.text` at its size.
#[test]
fn pr_4782_sizeof_own_section_as_address() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "sz.s", ".text\n.globl _start\n_start: .fill 0x20,1,0x90\n");
    write(&t, "sz.t", "SECTIONS\n{\n    .text SIZEOF (.text) :\n    {\n        *(.text)\n    }\n}\n");
    let out = t.path("out");
    no_crash(&ld(&["-T", b06_str(&t.path("sz.t"))], &[&object], &out));
    let (_, addr, size) = b06_section(&out, ".text");
    assert_eq!((addr, size), (0x20, 0x20));
}

/// PR ld/4844: auto-imported data referenced from `const` data (which
/// GCC puts in `.rdata`) was not fixed up for PE targets.
/// Checks a pointer in `.rdata` to DLL data gets a pseudo-relocation entry
/// naming the import slot and the `.rdata` site, with the addend kept.
#[test]
fn pr_4844_auto_import_from_read_only_data() {
    if !have(&["x86_64-w64-mingw32-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let provider = cc(&t, "x86_64-w64-mingw32-gcc", &["-O1"], "p.c", "int values[2] = {7, 42};\n");
    let dll = t.path("prov.dll");
    let implib = t.path("libprov.dll.a");
    let out = ld(
        &["-m", "i386pep", "--shared", "--export-all-symbols", "--out-implib", b06_str(&implib)],
        &[&provider],
        &dll,
    );
    assert_success(&out);
    let main = cc(
        &t,
        "x86_64-w64-mingw32-gcc",
        &["-O1"],
        "m.c",
        "#include <stdio.h>\nextern int values[];\nstatic const int *const tbl[] = { values + 1 };\n\
         int main(void) { const int *const *volatile t = tbl; printf(\"%d\\n\", **t); return 0; }\n",
    );
    let exe = t.path("m.exe");
    assert_success(&mingw_link(&t, "x86_64-w64-mingw32-gcc", &[b06_str(&main), b06_str(&implib)], &exe));
    let headers = objdump(&["-p"], &exe);
    let base = headers
        .lines()
        .find_map(|line| line.strip_prefix("ImageBase"))
        .map(|value| u64::from_str_radix(value.trim(), 16).unwrap())
        .unwrap_or_else(|| panic!("{headers}"));
    let start = b06_symbol(&exe, "__RUNTIME_PSEUDO_RELOC_LIST__");
    let end = b06_symbol(&exe, "__RUNTIME_PSEUDO_RELOC_LIST_END__");
    let list = b06_bytes_at(&exe, start, end - start);
    assert_eq!(list.len(), 24, "one v2 entry expected: {list:x?}");
    assert_eq!([b06_u32le(&list[0..]), b06_u32le(&list[4..]), b06_u32le(&list[8..])], [0, 0, 1]);
    let slot = b06_symbol(&exe, "__imp_values");
    let (sym, site, bits) = (b06_u32le(&list[12..]), b06_u32le(&list[16..]), b06_u32le(&list[20..]));
    assert_eq!((u64::from(sym), bits), (slot - base, 64));
    let sections = objdump(&["-h"], &exe);
    let rdata = sections
        .lines()
        .map(|line| line.split_whitespace().collect::<Vec<_>>())
        .find(|fields| fields.len() > 3 && fields[1] == ".rdata")
        .unwrap_or_else(|| panic!("{sections}"));
    let (size, vma) = (u64::from_str_radix(rdata[2], 16).unwrap(), u64::from_str_radix(rdata[3], 16).unwrap());
    let site = base + u64::from(site);
    assert!((vma..vma + size).contains(&site), "site {site:#x} outside .rdata:\n{sections}");
    let stored = u64::from_le_bytes(b06_bytes_at(&exe, site, 8).try_into().unwrap());
    assert_eq!(stored, slot + 4, "the site must hold the import slot plus the addend");
}

/// PR ld/4918: the x86-64 GD->LE TLS transition asserted when the
/// `__tls_get_addr` call used a plain PC32 relocation rather than PLT32.
/// Checks a GD sequence with `R_X86_64_PC32` on the call links and runs as
/// non-PIE, PIE and against a library defining the variable.
#[test]
fn pr_4918_tls_gd_call_without_plt_relocation() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let gd = gas(
        &t,
        "as",
        &[],
        "gd.s",
        "\t.text\n\t.globl get_foo\n\t.type get_foo,@function\nget_foo:\n\tpushq %rbx\n\t.byte 0x66\n\
         \tleaq foo@tlsgd(%rip), %rdi\n\t.byte 0x66, 0x66, 0x48, 0xe8\n\
         \t.reloc ., R_X86_64_PC32, __tls_get_addr - 4\n\t.long 0\n\tmovl (%rax), %eax\n\tpopq %rbx\n\tret\n\
         \t.section .note.GNU-stack,\"\",@progbits\n",
    );
    let relocs = readelf_stdout(&["-rW"], &gd);
    assert!(relocs.contains("R_X86_64_PC32") && relocs.contains("__tls_get_addr"), "{relocs}");
    let foo = gas(
        &t,
        "as",
        &[],
        "foo.s",
        "\t.section .tdata,\"awT\",@progbits\n\t.globl foo\n\t.align 4\n\t.type foo,@object\n\t.size foo,4\n\
         foo:\t.long 100\n\t.section .note.GNU-stack,\"\",@progbits\n",
    );
    let main = cc(
        &t,
        "gcc",
        &[],
        "gm.c",
        "#include <stdio.h>\nint get_foo(void);\n\
         int main(void) { printf(\"foo: %d\\n\", get_foo()); return 0; }\n",
    );
    let lib = t.path("libfoo.so");
    assert_success(&ld(&["-shared"], &[&foo], &lib));
    for (name, provider) in [("no-pie", &foo), ("pie", &foo), ("lib", &lib)] {
        let exe = t.path(name);
        let mut command = driver(&t, "gcc");
        command.arg(if name == "pie" { "-pie" } else { "-no-pie" }).args([&main, &gd, provider]).arg("-o").arg(&exe);
        assert_success(&command.output().unwrap());
        let out = run(&exe);
        assert_eq!(String::from_utf8_lossy(&out.stdout), "foo: 100\n", "{name}: {out:?}");
    }
}

/// PR ld/4923: `--build-id` crashed ld when the output format was
/// `binary`, which has no note section to fill in.
/// Checks the binary image is written with the code and data in place.
#[test]
fn pr_4923_build_id_with_binary_output() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--32"],
        "b.s",
        ".text\n.globl _start\n_start: movl $0x11223344, %eax\n.data\n.long 0xaabbccdd\n",
    );
    write(
        &t,
        "bootstrap.lds",
        "OUTPUT_FORMAT(binary)\nSECTIONS\n{\n    . = 0;\n    stext = .;\n    .text : { *(.init) *(.text) }\n\
             . = ALIGN(4K);\n    .data : { *(.data) }\n    . = ALIGN(16);\n    .bss : { *(.bss) }\n\
             . = ALIGN(4K);\n    edata = .;\n}\n",
    );
    let out = t.path("bootstrap");
    let script = t.path("bootstrap.lds");
    let args = [
        "--eh-frame-hdr",
        "--build-id",
        "-m",
        "elf_i386",
        "--hash-style=gnu",
        "-dynamic-linker",
        "/lib/ld-linux.so.2",
        "-T",
        b06_str(&script),
    ];
    assert_success(&ld(&args, &[&object], &out));
    let image = std::fs::read(&out).unwrap();
    assert_eq!(image.len(), 0x1004, "{image:x?}");
    assert_eq!(image[..5], [0xb8, 0x44, 0x33, 0x22, 0x11]);
    assert_eq!(image[0x1000..], [0xdd, 0xcc, 0xbb, 0xaa]);
}

/// PR ld/4986: two `.loc` rows at one address (as GCC 3.4 emitted) made the
/// undefined-reference diagnostic cite the first, stale line.
/// Checks the reference is reported at the last row's line.
#[test]
fn pr_4986_undefined_reference_uses_last_row_at_address() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "u.s",
        "\t.file \"undefined.c\"\n\t.text\n\t.globl function\n\t.type function, @function\nfunction:\n\
         \t.file 1 \"undefined.c\"\n\t.loc 1 8 0\n\t.loc 1 9 0\n\txorl %eax, %eax\n\
         \tjmp this_function_is_not_defined\n\t.size function, .-function\n\
         \t.section .note.GNU-stack,\"\",@progbits\n",
    );
    let stderr = rejected(&ld(&["-e", "function"], &[&object], &t.path("out")));
    assert!(stderr.contains("this_function_is_not_defined"), "{stderr}");
    assert!(stderr.contains("undefined.c:9:") && !stderr.contains("undefined.c:8:"), "{stderr}");
}

/// PR ld/4992: with stdout and stderr sent to one file, `--verbose` output
/// was split mid-line by `--print-gc-sections` messages.
/// Checks every "attempt to open" and "removing unused section" line is whole.
#[test]
fn pr_4992_verbose_and_print_gc_sections_lines_stay_whole() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let sections = ".section .text.dead1,\"ax\"\nret\n.section .text.dead2,\"ax\"\nret\n\
                    .section .note.GNU-stack,\"\",@progbits\n";
    let first_source = format!(".section .text.used,\"ax\"\n.globl _start\n_start: ret\n{sections}");
    let first = gas(&t, "as", &[], "g1.s", &first_source);
    let second = gas(&t, "as", &[], "g2.s", &format!(".section .text.other,\"ax\"\nret\n{sections}"));
    let log = t.path("log");
    let file = std::fs::File::create(&log).unwrap();
    let status = gnu()
        .args(["--verbose", "--gc-sections", "--print-gc-sections"])
        .arg(&first)
        .arg(&second)
        .arg("-o")
        .arg(t.path("out"))
        .stdout(file.try_clone().unwrap())
        .stderr(file)
        .status()
        .unwrap();
    let text = std::fs::read_to_string(&log).unwrap();
    assert!(status.success(), "{text}");
    let opens: Vec<&str> = text.lines().filter(|line| line.contains("attempt to open")).collect();
    assert!(opens.iter().any(|line| line.contains("g2.o")), "{text}");
    for line in opens {
        assert!(line.ends_with("succeeded") || line.ends_with("failed"), "split line {line:?}:\n{text}");
    }
    let removed: Vec<&str> =
        text.lines().filter(|line| line.to_lowercase().contains("removing unused section")).collect();
    assert!(removed.len() >= 4, "{text}");
    for line in removed {
        assert!(line.ends_with('\'') && line.contains("in file"), "split line {line:?}:\n{text}");
    }
}

/// PR ld/5006: a PROGBITS input section placed in `.bss` left the output
/// `.bss` NOBITS while its alignment padding was still written, overwriting
/// other file contents (the kernel's `__ksymtab` entries went missing).
/// Checks the PROGBITS bytes and every neighbouring section and symbol
/// survive.
#[test]
fn pr_5006_progbits_input_in_bss_keeps_neighbours() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "k.s",
        "\t.text\n\t.globl _start\n_start:\tnop\n\t.data\n\t.globl dval\ndval:\t.quad 0x1122334455667788\n\
         \t.bss\n\t.globl b1\nb1:\t.zero 3\n\t.section .bss_page_aligned,\"aw\",@progbits\n\t.balign 4096\n\
         \t.globl stack\nstack:\t.fill 16,1,0x5a\n\t.section __ksymtab,\"a\",@progbits\n\t.globl ks\n\
         ks:\t.quad 0xdeadbeefcafef00d\n",
    );
    write(
        &t,
        "k.t",
        "SECTIONS\n{\n  . = 0x400000 + SIZEOF_HEADERS;\n  .text : { *(.text) }\n  . = ALIGN(4096);\n\
           .data : { *(.data) }\n  __ksymtab : { KEEP(*(__ksymtab)) }\n\
           .bss : { *(.bss) *(.bss_page_aligned) }\n}\n",
    );
    let out = t.path("out");
    assert_success(&ld(&["-T", b06_str(&t.path("k.t"))], &[&object], &out));
    for symbol in ["_start", "dval", "b1", "stack", "ks"] {
        b06_symbol(&out, symbol);
    }
    assert_eq!(b06_bytes_at(&out, b06_symbol(&out, "stack"), 16), [0x5a; 16]);
    assert_eq!(b06_bytes_at(&out, b06_symbol(&out, "ks"), 8), 0xdeadbeefcafef00du64.to_le_bytes());
    assert_eq!(b06_bytes_at(&out, b06_symbol(&out, "dval"), 8), 0x1122334455667788u64.to_le_bytes());
}

/// PR ld/5025: `--build-id` with a script that discards
/// `.note.gnu.build-id` crashed ld.
/// Checks the link succeeds and writes no build-id note.
#[test]
fn pr_5025_build_id_note_discarded_by_script() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "a.s", ".text\n.globl _start\n_start: nop\n.data\n.long 1\n");
    write(
        &t,
        "d.t",
        "SECTIONS\n{\n  . = 0x400000 + SIZEOF_HEADERS;\n  /DISCARD/ : { *(.note.gnu.build-id) }\n\
           .text : { *(.text) }\n  .data : { *(.data) }\n}\n",
    );
    for option in ["--build-id", "--build-id=sha1"] {
        let out = t.path("out");
        assert_success(&ld(&[option, "-T", b06_str(&t.path("d.t"))], &[&object], &out));
        let sections = readelf_stdout(&["-SW"], &out);
        assert!(!sections.contains("build-id"), "{option}:\n{sections}");
    }
}

/// PR ld/5149: on SPARC the PT_GNU_RELRO segment copied PF_X from the
/// PT_LOAD it shares with the executable (WAX) `.plt`, though no executable
/// section lies inside it.
/// Checks a sparc64 library's GNU_RELRO is not executable and ends before
/// `.plt`.
#[test]
fn pr_5149_sparc64_gnu_relro_is_not_executable() {
    if !have(&["sparc64-linux-gnu-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "sparc64-linux-gnu-gcc",
        &["-fPIC", "-O2"],
        "r.c",
        "extern int ext(int);\nint (*fp)(int) = ext;\nconst char *const tbl[] = {\"a\", \"b\"};\n\
         int call(int x) { return ext(x) + tbl[x][0]; }\n",
    );
    let lib = t.path("libr.so");
    let mut command = driver(&t, "sparc64-linux-gnu-gcc");
    command.args(["-shared", "-Wl,-z,relro"]).arg(&object).arg("-o").arg(&lib);
    assert_success(&command.output().unwrap());
    let (kind, plt, _) = b06_section(&lib, ".plt");
    assert_eq!(kind, "PROGBITS");
    let relro = b06_segments(&lib, "GNU_RELRO");
    assert_eq!(relro.len(), 1, "{}", readelf_stdout(&["-lW"], &lib));
    let (_, vaddr, _, memsz, flags, _) = &relro[0];
    assert!(!flags.contains('E'), "GNU_RELRO flags {flags}");
    assert!(vaddr + memsz <= plt, "GNU_RELRO {vaddr:#x}+{memsz:#x} covers .plt at {plt:#x}");
}

/// PR ld/5205: U-Boot's script, with `.resetvec` at 0xfffffffc listed before
/// `.bootpg` at 0xfffff000, failed with "section `.bootpg' can't be
/// allocated in segment".
/// Checks the ppc32 link succeeds, both sections land at their addresses in
/// a LOAD, and the reset vector branches to `.bootpg`.
#[test]
fn pr_5205_ppc_sections_at_top_of_address_space() {
    if !have(&["powerpc-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let start = gas(
        &t,
        "powerpc-linux-gnu-as",
        &[],
        "start.s",
        "\t.section .bootpg,\"ax\",@progbits\n\t.globl _start_e500\n_start_e500:\n\tli 3,1\n\tb _start\n\
         \t.text\n\t.globl _start\n_start:\tli 4,2\n\tblr\n\t.data\n\t.long 0x12345678\n",
    );
    let resetvec =
        gas(&t, "powerpc-linux-gnu-as", &[], "resetvec.s", "\t.section .resetvec,\"ax\",@progbits\n\tb _start_e500\n");
    write(
        &t,
        "u-boot.lds",
        "SECTIONS\n{\n  .resetvec 0xFFFFFFFC : { *(.resetvec) } = 0xffff\n\
           .bootpg 0xFFFFF000 : { *(.bootpg) } = 0xffff\n  . = + SIZEOF_HEADERS;\n  .text : { *(.text) }\n\
           . = (. + 0x00FF) & 0xFFFFFF00;\n  .data : { *(.data) }\n  .bss : { *(.bss) }\n}\n",
    );
    let out = t.path("u-boot");
    let script = t.path("u-boot.lds");
    let args = ["-m", "elf32ppc", "-Bstatic", "-T", b06_str(&script), "-Ttext", "0xfffc0000", "-n"];
    assert_success(&ld(&args, &[&start, &resetvec], &out));
    assert_eq!(b06_section(&out, ".resetvec").1, 0xffff_fffc);
    assert_eq!(b06_section(&out, ".bootpg").1, 0xffff_f000);
    assert_eq!(b06_section(&out, ".text").1, 0xfffc_0000);
    let loads = b06_segments(&out, "LOAD");
    for addr in [0xffff_f000u64, 0xffff_fffc, 0xfffc_0000] {
        assert!(loads.iter().any(|load| (load.1..load.1 + load.2).contains(&addr)), "{addr:#x}: {loads:?}");
    }
    // `b .-0xffc` (0x4bfff004) from 0xfffffffc to 0xfffff000, big-endian.
    assert_eq!(b06_bytes_at(&out, 0xffff_fffc, 4), [0x4b, 0xff, 0xf0, 0x04]);
}

/// PR ld/5398: linking with nothing but an ARM shared library as input hit
/// an assertion looking for the interworking glue owner.
/// Checks the link completes and writes an executable.
#[test]
fn pr_5398_arm_link_with_only_a_shared_library() {
    if !have(&["arm-linux-gnueabihf-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(&t, "arm-linux-gnueabihf-gcc", &["-fPIC"], "sq.c", "int sq(int x) { return x * x; }\n");
    let lib = t.path("libsq.so");
    assert_success(&ld(&["-m", "armelf_linux_eabi", "-shared"], &[&object], &lib));
    let out = t.path("out");
    let stderr = assert_success(&ld(&["-m", "armelf_linux_eabi"], &[&lib], &out));
    assert!(!stderr.contains("assert"), "{stderr}");
    assert!(readelf_stdout(&["-hW"], &out).contains("EXEC"));
}

/// PR ld/5522: a NOLOAD output section holding PROGBITS input was written
/// out anyway at a file offset it did not own, zeroing the start of
/// `.bs.server.name`.
/// Checks the preceding sections keep their bytes and the NOLOAD contents
/// reach the file nowhere.
#[test]
fn pr_5522_noload_progbits_does_not_overwrite_file() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--32"],
        "n.s",
        "\t.text\n\t.globl _start\n_start:\tret\n\t.section .bs.required,\"\",@progbits\n\t.long 0x01020304\n\
         \t.section .bs.server.name,\"aw\",@progbits\n\t.asciz \"AttentionSign\"\n\
         \t.section .bs.server.service,\"aw\",@progbits\n\t.asciz \"ServiceNameString\"\n\
         \t.section .rodata,\"a\",@progbits\n\t.byte 1,2,3\n\t.section .data.server,\"aw\",@progbits\n\
         \t.long 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa\n",
    );
    write(
        &t,
        "n.t",
        "SECTIONS {\n  .text 0x400090 : { *(.text*) }\n  .bs.required ALIGN(0x4) : { *(.bs.required) }\n\
           .bs.server.name : { *(.bs.server.name) }\n  .bs.server.service : { *(.bs.server.service) }\n\
           .rodata : { *(.rodata) }\n  .trampoline ALIGN(0x1000) (NOLOAD) : { . = . + 0x4c0; }\n\
           .data.server (NOLOAD) : { *(.data.server) }\n}\n",
    );
    let out = t.path("out");
    assert_success(&ld(&["-m", "elf_i386", "-T", b06_str(&t.path("n.t"))], &[&object], &out));
    assert_eq!(b06_section_bytes(&out, ".bs.server.name"), b"AttentionSign\0");
    assert_eq!(b06_section_bytes(&out, ".bs.server.service"), b"ServiceNameString\0");
    assert_eq!(b06_section_bytes(&out, ".rodata"), [1, 2, 3]);
    assert_eq!(b06_section_bytes(&out, ".bs.required"), [4, 3, 2, 1]);
    let image = std::fs::read(&out).unwrap();
    assert!(!image.windows(8).any(|window| *window == [0xaa; 8]), "NOLOAD contents were written to the file");
}

/// PR ld/5604: `--gc-sections` on powerpc64 crashed while parsing
/// `.eh_frame`, because the ELFv1 mark hook used `.opd` data that had
/// already been edited.
/// Checks a static ELFv1 C++ program with exceptions links with
/// `--gc-sections`, drops the unused thrower and still catches.
#[test]
fn pr_5604_ppc64_gc_sections_with_exceptions() {
    if !have(&["powerpc64-linux-gnu-g++", "qemu-ppc64-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "powerpc64-linux-gnu-g++",
        &["-O1", "-ffunction-sections", "-fdata-sections"],
        "ex.cc",
        "#include <cstdio>\n__attribute__((noinline)) void unused_thrower(int x) { if (x) throw x + 1; }\n\
         __attribute__((noinline)) void thrower(int x) { if (x) throw x; }\n\
         int main(int argc, char **) {\n  try { thrower(argc + 41); }\n\
           catch (int v) { std::printf(\"caught %d\\n\", v); return 0; }\n  return 1;\n}\n",
    );
    let exe = t.path("ex");
    let mut command = driver(&t, "powerpc64-linux-gnu-g++");
    command.args(["-static", "-Wl,--gc-sections"]).arg(&object).arg("-o").arg(&exe);
    assert_success(&command.output().unwrap());
    assert!(!nm(&[], &exe).contains("unused_thrower"));
    let out = qemu_run("qemu-ppc64-static", "/usr/powerpc64-linux-gnu", &exe);
    assert_eq!(String::from_utf8_lossy(&out.stdout), "caught 42\n", "{out:?}");
}

/// PR ld/5646: powerpc64 TLS optimisation dereferenced a null
/// `__tls_get_addr` entry when GD/LD relocations appeared without any
/// reference to `__tls_get_addr`.
/// Checks such an object links and its GOT-addressing code is kept.
#[test]
fn pr_5646_ppc64_tls_relocations_without_tls_get_addr() {
    if !have(&["powerpc64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "powerpc64-linux-gnu-as",
        &["-a64"],
        "p.s",
        "\t.section .tbss,\"awT\",@nobits\n\t.align 2\nx:\t.space 4\n\t.globl _start\n\
         \t.section .opd,\"aw\"\n\t.align 3\n_start:\t.quad .L_start, .TOC.@tocbase, 0\n\t.text\n.L_start:\n\
         \taddi 3,2,x@got@tlsgd\n\taddi 4,2,x@got@tlsld\n\tblr\n",
    );
    let out = t.path("out");
    assert_success(&ld(&["-m", "elf64ppc"], &[&object], &out));
    let text = objdump(&["-s", "-j", ".text"], &out);
    assert!(text.contains("3862") && text.contains("3882"), "{text}");
}

/// PR ld/4437: ld stopped at the first missing object file or library, so
/// only one of several missing inputs was ever reported.
/// Checks every missing `-l` library and object file is named before the
/// link fails.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 4437): stops at the first missing input; GNU names every missing -l library/object"]
fn pr_4437_reports_every_missing_input() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "a.s", ".text\n.globl _start\n_start: nop\n");
    let missing = t.path("missing.o");
    let out = ld(&[b06_str(&object), "-lb06_missing_a", b06_str(&missing), "-lb06_missing_b"], &[], &t.path("out"));
    let stderr = rejected(&out);
    for name in ["-lb06_missing_a", "missing.o", "-lb06_missing_b"] {
        assert!(stderr.contains(name), "{name} not reported:\n{stderr}");
    }
}

/// PR ld/5533: `-e SYMBOL` naming a missing symbol was silently ignored for
/// `-shared` links, though the option came from the command line.
/// Checks the link warns about the missing entry symbol.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 5533): -shared -e <missing> gives no \"cannot find entry symbol\" warning"]
fn pr_5533_shared_warns_about_missing_command_line_entry() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(&t, "gcc", &["-fPIC"], "sq.c", "int sq(int x) { return x * x; }\n");
    let stderr = assert_success(&ld(&["-shared", "-e", "b06_no_such_entry"], &[&object], &t.path("libsq.so")));
    assert!(stderr.contains("b06_no_such_entry"), "no warning about the missing entry symbol:\n{stderr}");
}
