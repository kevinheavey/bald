//! Batch b29: GNU ld bugzilla PRs 24689-25294 (scripts, TLS, LTO, ARM/AArch64/RISC-V stubs and layout, PE headers).

use super::*;

/// `(address, size)` of section `name` according to `readelf -SW`.
fn b29_section(file: &Path, name: &str) -> Option<(u64, u64)> {
    let listing = readelf_stdout(&["-SW"], file);
    listing.lines().find_map(|line| {
        let rest = line.split_once("] ")?.1;
        let fields: Vec<&str> = rest.split_whitespace().collect();
        if fields.first() != Some(&name) {
            return None;
        }
        Some((b29_hex(fields[2]), b29_hex(fields[4])))
    })
}

/// File offset of section `name` according to `readelf -SW`.
fn b29_section_offset(file: &Path, name: &str) -> u64 {
    let listing = readelf_stdout(&["-SW"], file);
    listing
        .lines()
        .find_map(|line| {
            let fields: Vec<&str> = line.split_once("] ")?.1.split_whitespace().collect();
            (fields.first() == Some(&name)).then(|| b29_hex(fields[3]))
        })
        .unwrap_or_else(|| panic!("no section {name}:\n{listing}"))
}

fn b29_hex(text: &str) -> u64 {
    u64::from_str_radix(text.trim_start_matches("0x"), 16).unwrap_or_else(|_| panic!("not hex: {text}"))
}

/// Address of `symbol` according to `nm`.
fn b29_nm_address(file: &Path, symbol: &str) -> u64 {
    let listing = nm(&[], file);
    let line = listing
        .lines()
        .find(|line| line.split_whitespace().nth(2) == Some(symbol))
        .unwrap_or_else(|| panic!("{symbol} not in nm output:\n{listing}"));
    b29_hex(line.split_whitespace().next().unwrap())
}

/// The little-endian word at virtual address `address`, inside section `section`.
fn b29_word_at(file: &Path, section: &str, address: u64) -> u32 {
    let (base, size) = b29_section(file, section).unwrap_or_else(|| panic!("no {section}"));
    assert!(address >= base && address + 4 <= base + size, "{address:#x} outside {section}");
    let offset = (b29_section_offset(file, section) + address - base) as usize;
    let data = std::fs::read(file).unwrap();
    u32::from_le_bytes(data[offset..offset + 4].try_into().unwrap())
}

/// The disassembly lines of `function` (up to the next blank line) in `objdump -d` output.
fn b29_function_lines<'a>(disassembly: &'a str, function: &str) -> Vec<&'a str> {
    let header = format!("<{function}>:");
    disassembly
        .lines()
        .skip_while(|line| !line.ends_with(&header))
        .skip(1)
        .take_while(|line| !line.trim().is_empty())
        .collect()
}

/// PR ld/24730: `REGION_ALIAS("alias",region)` without a space after the
/// comma was a syntax error when the script came in through `INCLUDE`.
/// Checks both comma spacings in an included script assign the regions.
#[test]
fn pr_24730_region_alias_without_space_in_included_script() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "a.s", ".globl _start\n.text\n_start: ret\n.data\n.long 1\n");
    write(&t, "inc.ld", "REGION_ALIAS(\"text_r\" ,rom);\nREGION_ALIAS(\"data_r\",ram);\n");
    write(
        &t,
        "main.ld",
        &format!(
            "MEMORY\n{{\n  rom : ORIGIN = 0x100000, LENGTH = 0x1000\n  ram : ORIGIN = 0x200000, LENGTH = 0x1000\n}}\n\
             INCLUDE {}\n\
             SECTIONS\n{{\n  .text : {{ *(.text) }} > text_r\n  .data : {{ *(.data) }} > data_r\n  \
             /DISCARD/ : {{ *(.note.*) }}\n}}\n",
            t.path("inc.ld").display()
        ),
    );
    let out = t.path("a.out");
    let script = t.path("main.ld");
    assert_success(&ld(&["-T", script.to_str().unwrap()], &[&object], &out));
    assert_eq!(b29_section(&out, ".text").map(|s| s.0), Some(0x100000));
    assert_eq!(b29_section(&out, ".data").map(|s| s.0), Some(0x200000));
}

/// PR ld/24784: the TLS GD sequence using `call *__tls_get_addr@GOTPCREL(%rip)`
/// (`-fno-plt` with `-mrelax-relocations=no`, i.e. R_X86_64_GOTPCREL rather
/// than GOTPCRELX) was rejected: "TLS transition from R_X86_64_TLSGD ... failed".
/// Checks the executable and PIE link and read both TLS variables.
#[test]
fn pr_24784_tls_gd_with_gotpcrel_indirect_call() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &["-O0", "-fno-plt", "-fpic", "-Wa,-mrelax-relocations=no"],
        "tls.c",
        "#include <stdio.h>\n__thread int a = 42;\nstatic __thread int b = 7;\n\
         int get_a(void) { return a; }\nint get_b(void) { return b; }\n\
         int main(void) { printf(\"%d %d\\n\", get_a(), get_b()); return 0; }\n",
    );
    let relocs = readelf_stdout(&["-rW"], &object);
    assert!(relocs.contains("R_X86_64_GOTPCREL ") && relocs.contains("R_X86_64_TLSGD"), "{relocs}");
    for (name, flags) in [("exe", &["-no-pie"][..]), ("pie", &["-pie"][..])] {
        let exe = t.path(name);
        assert_success(&driver(&t, "gcc").args(flags).arg(&object).arg("-o").arg(&exe).output().unwrap());
        let out = run(&exe);
        assert_eq!(String::from_utf8_lossy(&out.stdout), "42 7\n", "{name}");
    }
}

/// PR ld/24786: in an `OVERLAY` whose first section matched no input, the
/// next section got the wrong LMA (0x4 instead of the `AT(0x400000)` base).
/// Checks the overlay members load from the `AT` address on.
#[test]
fn pr_24786_overlay_leading_empty_section_lma() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "start.s",
        "\t.text\n\t.global _start\n_start:\n\t.long __load_start_over_content\n\t.long __load_start_over_tail\n\
         .section .content, \"ax\"\n\t.space 0x4\n.section .tail, \"ax\"\n\t.space 0x8\n",
    );
    write(
        &t,
        "over.ld",
        "ENTRY(_start)\nSECTIONS\n{\n\t.text : { *(.text) }\n\
         \tOVERLAY : NOCROSSREFS AT(0x400000) SUBALIGN(4)\n\t{\n\
         \t\t.over_empty   { *(.noexists) }\n\t\t.over_content { *(.content) }\n\t\t.over_tail { *(.tail) }\n\t}\n\
         \t/DISCARD/ : { *(.note.*) }\n}\n",
    );
    let out = t.path("s1.elf");
    let script = t.path("over.ld");
    assert_success(&ld(&["-T", script.to_str().unwrap()], &[&object], &out));
    assert_eq!(b29_nm_address(&out, "__load_start_over_content"), 0x400000);
    assert_eq!(b29_nm_address(&out, "__load_start_over_tail"), 0x400004);
    let headers = objdump(&["-h"], &out);
    let lma = |name: &str| {
        let line = headers
            .lines()
            .find(|line| line.split_whitespace().nth(1) == Some(name))
            .unwrap_or_else(|| panic!("{name} missing:\n{headers}"));
        b29_hex(line.split_whitespace().nth(4).unwrap())
    };
    assert_eq!(lma(".over_content"), 0x400000, "{headers}");
    assert_eq!(lma(".over_tail"), 0x400004, "{headers}");
}

/// PR ld/24806: a `-T` script with `INSERT AFTER` given inside an unclosed
/// `--start-group` was not inserted: its section landed at address 0 and the
/// program broke. Checks the table lands after `.data` and the program walks it.
#[test]
fn pr_24806_insert_script_inside_unclosed_group() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &["-O1"],
        "tools.c",
        "#include <stdio.h>\nstruct tool { const char *name; int id; };\nextern struct tool tool_entries[];\n\
         __attribute__((section(\".tools\"), used)) static struct tool t1 = { \"one\", 1 };\n\
         __attribute__((section(\".tools\"), used)) static struct tool t2 = { \"two\", 2 };\n\
         int main(void) { int n = 0; for (struct tool *t = tool_entries; t->name; t++) n += t->id;\n\
         printf(\"%d\\n\", n); return n != 3; }\n",
    );
    write(
        &t,
        "init.ld",
        "SECTIONS\n{\n\t.tools :\n\t{\n\t\ttool_entries = .;\n\t\tKEEP(*(.tools))\n\t\tQUAD(0)\n\t\tQUAD(0)\n\t}\n}\n\
         INSERT AFTER .data;\n",
    );
    let script = format!("-Wl,-T,{}", t.path("init.ld").display());
    for (name, close) in [("open", None), ("closed", Some("-Wl,--end-group"))] {
        let exe = t.path(name);
        let mut command = driver(&t, "gcc");
        command.arg(&object).arg("-Wl,--start-group").arg(&script).args(close).arg("-o").arg(&exe);
        assert_success(&command.output().unwrap());
        let out = run(&exe);
        assert_eq!(String::from_utf8_lossy(&out.stdout), "3\n", "{name}");
        let data = b29_section(&exe, ".data").expect(".data");
        let tools = b29_section(&exe, ".tools").expect(".tools");
        assert!(tools.0 >= data.0 + data.1, "{name}: .tools {tools:x?} not after .data {data:x?}");
    }
}

/// Turn the `.dynsym` entry `symbol` of the little-endian ELF64 `file` into
/// a LOCAL symbol, leaving the symbol table's sh_info alone.
fn b29_make_dynsym_local(file: &Path, symbol: &str) {
    let mut data = std::fs::read(file).unwrap();
    let rd = |data: &[u8], off: usize, width: usize| {
        let mut value = 0u64;
        for i in (0..width).rev() {
            value = (value << 8) | u64::from(data[off + i]);
        }
        value as usize
    };
    assert_eq!(&data[..6], b"\x7fELF\x02\x01", "not a little-endian ELF64 file");
    let (shoff, shentsize, shnum) = (rd(&data, 0x28, 8), rd(&data, 0x3a, 2), rd(&data, 0x3c, 2));
    let mut patched = false;
    for i in 0..shnum {
        let h = shoff + i * shentsize;
        if rd(&data, h + 4, 4) != 11 {
            continue;
        }
        let (offset, size, link, entsize) = (rd(&data, h + 24, 8), rd(&data, h + 32, 8), rd(&data, h + 40, 4), 24);
        let strtab = rd(&data, shoff + link * shentsize + 24, 8);
        for j in 1..size / entsize {
            let sym = offset + j * entsize;
            let name = strtab + rd(&data, sym, 4);
            let end = data[name..].iter().position(|&b| b == 0).unwrap();
            if &data[name..name + end] == symbol.as_bytes() {
                data[sym + 4] &= 0x0f;
                patched = true;
            }
        }
    }
    assert!(patched, "{symbol} not in .dynsym");
    std::fs::write(file, data).unwrap();
}

/// PR ld/24857: a shared library whose `.dynsym` has LOCAL symbols past
/// sh_info (as some linkers wrote) failed with "error adding symbols: bad
/// value"; the fix allows them in dynamic objects. Checks a program links
/// against such a library and runs.
#[test]
fn pr_24857_dynsym_local_past_sh_info_in_shared_library() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object =
        cc(&t, "gcc", &["-fPIC"], "l.c", "int used_fn(void) { return 7; }\nint unused_fn(void) { return 8; }\n");
    let lib = t.path("libl.so");
    assert_success(&driver(&t, "gcc").arg("-shared").arg(&object).arg("-o").arg(&lib).output().unwrap());
    b29_make_dynsym_local(&lib, "unused_fn");
    let symbols = readelf_stdout(&["--dyn-syms", "-W"], &lib);
    assert!(symbols.lines().any(|l| l.contains("LOCAL") && l.ends_with(" unused_fn")), "{symbols}");
    write(&t, "m.c", "int used_fn(void);\nint main(void) { return used_fn() == 7 ? 0 : 1; }\n");
    let exe = t.path("m");
    assert_success(&driver(&t, "gcc").arg("m.c").arg(&lib).arg("-o").arg(&exe).output().unwrap());
    assert_eq!(run(&exe).status.code(), Some(0));
}

/// PR ld/24881 (WONTFIX upstream): with `--oformat binary`, GNU ld neither
/// relaxed `mov f@GOTPCREL(%rip)` / `call *f@GOTPCREL(%rip)` nor emitted a
/// GOT, so both loaded code bytes as the pointer.
/// Checks each instruction yields `f`, either relaxed or through a GOT slot in the image.
#[test]
fn pr_24881_gotpcrelx_in_binary_output() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "m.s",
        "\t.globl main\n\t.type main, @function\nmain:\n\tmovq f@GOTPCREL(%rip), %rax\n\
         \tcallq *f@GOTPCREL(%rip)\n\txorl %edi, %edi\n\tmovl $60, %eax\n\tsyscall\n\t.size main, . - main\nf:\tret\n",
    );
    let out = t.path("m.bin");
    assert_success(&ld(&["-e", "main", "-Ttext", "0x400000", "--oformat", "binary"], &[&object], &out));
    let image = std::fs::read(&out).unwrap();
    let base = 0x400000u64;
    let f = base + 0x16;
    assert_eq!(image.get(0x16), Some(&0xc3), "f is not at its expected place: {image:02x?}");
    let rel32 = |at: usize| i64::from(i32::from_le_bytes(image[at..at + 4].try_into().unwrap()));
    let slot = |address: i64| {
        let at = (address - base as i64) as usize;
        assert!(at + 8 <= image.len(), "GOT slot {address:#x} is outside the image: {image:02x?}");
        u64::from_le_bytes(image[at..at + 8].try_into().unwrap())
    };
    // movq f@GOTPCREL(%rip), %rax at 0x400000 (7 bytes).
    let mov = match image[..3] {
        [0x48, 0xc7, 0xc0] => rel32(3) as u64,
        [0x48, 0x8b, 0x05] => slot(0x400007 + rel32(3)),
        [0x48, 0x8d, 0x05] => (0x400007 + rel32(3)) as u64,
        _ => panic!("unexpected mov encoding: {image:02x?}"),
    };
    assert_eq!(mov, f, "mov does not load f: {image:02x?}");
    // callq *f@GOTPCREL(%rip) at 0x400007 (6 bytes).
    let call = match image[7..9] {
        [0x67, 0xe8] => (0x40000d + rel32(9)) as u64,
        [0xe8, _] => (0x40000c + rel32(8)) as u64,
        [0xff, 0x15] => slot(0x40000d + rel32(9)),
        _ => panic!("unexpected call encoding: {image:02x?}"),
    };
    assert_eq!(call, f, "call does not reach f: {image:02x?}");
}

/// PR ld/24912: linking objects produced from `-flto` (an `-r` link of LTO
/// objects, as GCC's `g++.dg/lto/pr90990` does) failed with "plugin needed
/// to handle lto object". Checks `-flto -r` (IR and `nolto-rel`) outputs
/// link into a working program, as does `-flto-partition=none`.
#[test]
fn pr_24912_lto_relocatable_link_then_final_link() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    for opt in ["-O0", "-O2"] {
        let helper = cc(&t, "gcc", &[opt, "-flto"], "h.c", "int helper(int x) { return x * 6; }\n");
        let main = cc(
            &t,
            "gcc",
            &[opt, "-flto"],
            "hm.c",
            "#include <stdio.h>\nint helper(int);\nint main(void) { printf(\"%d\\n\", helper(7)); return 0; }\n",
        );
        for (name, extra) in [("ir", None), ("nolto", Some("-flinker-output=nolto-rel"))] {
            let partial = t.path(&format!("r-{name}{opt}.o"));
            let mut command = driver(&t, "gcc");
            command.args([opt, "-flto", "-r", "-nostdlib"]).args(extra).arg(&helper).arg(&main).arg("-o").arg(&partial);
            assert_success(&command.output().unwrap());
            let exe = t.path(&format!("r-{name}{opt}"));
            assert_success(&driver(&t, "gcc").args([opt, "-flto"]).arg(&partial).arg("-o").arg(&exe).output().unwrap());
            assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "42\n", "{name} {opt}");
        }
        let exe = t.path(&format!("none{opt}"));
        let mut command = driver(&t, "gcc");
        command.args([opt, "-flto", "-flto-partition=none"]).arg(&helper).arg(&main).arg("-o").arg(&exe);
        assert_success(&command.output().unwrap());
        assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "42\n", "partition=none {opt}");
    }
}

/// PR ld/24951: members of a thin archive did not get their compressed
/// sections decompressed. Checks a `-gz=zlib` member of a thin archive links,
/// runs, and contributes readable DWARF.
#[test]
fn pr_24951_thin_archive_with_compressed_debug_sections() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let member = cc(&t, "gcc", &["-g", "-gz=zlib"], "thinmember.c", "int lib_value(void) { return 42; }\n");
    let sections = readelf_stdout(&["-SW"], &member);
    assert!(sections.lines().any(|l| l.contains(".debug_info") && l.contains(" C ")), "{sections}");
    let main = cc(
        &t,
        "gcc",
        &["-g", "-gz=zlib"],
        "main.c",
        "#include <stdio.h>\nint lib_value(void);\nint main(void) { printf(\"%d\\n\", lib_value()); return 0; }\n",
    );
    let archive = t.path("libthin.a");
    checked(Command::new("ar").arg("rcT").arg(&archive).arg(&member));
    let exe = t.path("th");
    let dir = format!("-L{}", t.dir.path().display());
    assert_success(&driver(&t, "gcc").arg(&main).arg(&dir).arg("-lthin").arg("-o").arg(&exe).output().unwrap());
    assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "42\n");
    let info = readelf_stdout(&["--debug-dump=info"], &exe);
    assert!(info.contains("thinmember.c"), "the member's DWARF is missing:\n{info}");
}

/// PR ld/25021: `--gc-sections` kept non-SHF_ALLOC SHF_LINK_ORDER sections
/// (`.stack_sizes`) whose linked-to text section was collected.
/// Checks only the live function's one-byte entry remains.
#[test]
fn pr_25021_gc_drops_non_alloc_link_order_of_dead_section() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "pr25021.s",
        "\t.section .text.live,\"ax\",%progbits\n\t.globl live\nlive:\n\t.byte 0\n\
         \t.section .stack_sizes,\"o\",%progbits,.text.live,unique,0\n\t.byte 1\n\
         \t.section .text.dead,\"ax\",%progbits\n\t.globl dead\ndead:\n\t.byte 1\n\
         \t.section .stack_sizes,\"o\",%progbits,.text.dead,unique,1\n\t.byte 2\n\
         \t.section .text.main,\"ax\",%progbits\n\t.globl _start\n_start:\n\t.byte 0\n\
         \t.section .note,\"\",%note\n\t.dc.a live\n",
    );
    let out = t.path("pr25021");
    assert_success(&ld(&["--gc-sections", "-e", "_start"], &[&object], &out));
    assert_eq!(b29_section(&out, ".stack_sizes").map(|s| s.1), Some(1));
    let dump = readelf_stdout(&["-x", ".stack_sizes"], &out);
    assert!(dump.contains(" 01 "), "the live entry is lost:\n{dump}");
}

/// PR ld/25022: `/DISCARD/` of a section failed the link ("sh_link of
/// section `.bar' points to discarded section `.foo'") instead of also
/// discarding the SHF_LINK_ORDER sections that depend on it, transitively.
/// Checks the link succeeds and `.bar`, `.zed` and `.moo` are gone.
#[test]
fn pr_25022_discard_drops_dependent_link_order_sections() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "pr25022.s",
        "\t.section .foo,\"a\"\n\t.dc.a 0\n\t.section .moo,\"ao\",%progbits,.zed\n\t.dc.a 0\n\
         \t.section .bar,\"ao\",%progbits,.foo\n\t.dc.a 0\n\t.section .zed,\"ao\",%progbits,.foo\n\t.dc.a 0\n",
    );
    write(&t, "pr25022.t", "SECTIONS { /DISCARD/ : { *(.foo) } }\n");
    let out = t.path("pr25022");
    let script = t.path("pr25022.t");
    assert_success(&ld(&["-T", script.to_str().unwrap()], &[&object], &out));
    for name in [".foo", ".bar", ".zed", ".moo"] {
        assert_eq!(b29_section(&out, name), None, "{name} must be discarded");
    }
}

/// PR ld/25029: a PE image with `.data` but no `.rdata` input got a
/// SizeOfHeaders that swallowed the empty `.rdata` padding and a
/// SizeOfImage too small for its sections, so Windows refused it.
/// Checks both header fields against the section table.
#[test]
fn pr_25029_pe_header_sizes_without_rdata_input() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "t.s",
        "\t.data\ncaption: .asciz \"64-bit hello!\"\nmessage: .asciz \"Hello World!\"\n\
         \t.text\n\t.globl _main\n_main:\n\tlea message(%rip), %rdx\n\tlea caption(%rip), %r8\n\tret\n",
    );
    let out = t.path("t.exe");
    assert_success(&ld(&["-m", "i386pep", "-e", "_main"], &[&object], &out));
    let data = std::fs::read(&out).unwrap();
    let u16_at = |at: usize| u64::from(u16::from_le_bytes(data[at..at + 2].try_into().unwrap()));
    let u32_at = |at: usize| u64::from(u32::from_le_bytes(data[at..at + 4].try_into().unwrap()));
    let up = |value: u64, align: u64| value.div_ceil(align) * align;
    let pe = u32_at(0x3c) as usize;
    assert_eq!(&data[pe..pe + 4], b"PE\0\0");
    let sections = u16_at(pe + 6) as usize;
    let optional = pe + 24;
    let table = optional + u16_at(pe + 20) as usize;
    let (section_align, file_align) = (u32_at(optional + 32), u32_at(optional + 36));
    let (size_of_image, size_of_headers) = (u32_at(optional + 56), u32_at(optional + 60));
    let mut image_end = 0;
    let mut first_raw = u64::MAX;
    for i in 0..sections {
        let header = table + 40 * i;
        let (virtual_size, address) = (u32_at(header + 8), u32_at(header + 12));
        let (raw_size, raw_pointer) = (u32_at(header + 16), u32_at(header + 20));
        image_end = image_end.max(up(address + virtual_size.max(raw_size), section_align));
        if raw_size != 0 {
            first_raw = first_raw.min(raw_pointer);
        }
    }
    assert_eq!(size_of_image, image_end, "SizeOfImage does not cover the sections exactly");
    assert_eq!(size_of_headers, up((table + 40 * sections) as u64, file_align), "SizeOfHeaders");
    assert!(size_of_headers <= first_raw, "SizeOfHeaders {size_of_headers:#x} overlaps section data");
}

/// PR ld/25056: ARM PIE kept dynamic TLS relocations (R_ARM_TLS_DTPMOD32)
/// for TLS symbols defined in the executable itself.
/// Checks a `-pie` link of GD/LD and TLS-descriptor code has no dynamic TLS
/// relocations and runs.
#[test]
fn pr_25056_arm_pie_local_tls_needs_no_dynamic_relocs() {
    if !have(&["arm-linux-gnueabihf-gcc", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    for (name, dialect) in [("gnu", "-mtls-dialect=gnu"), ("gnu2", "-mtls-dialect=gnu2")] {
        let object = cc(
            &t,
            "arm-linux-gnueabihf-gcc",
            &["-O1", "-fPIC", dialect],
            &format!("tls-{name}.c"),
            "#include <stdio.h>\n__thread int tv = 5;\nstatic __thread int sv = 37;\n\
             __attribute__((noinline)) int *get_tv(void) { return &tv; }\n\
             __attribute__((noinline)) int *get_sv(void) { return &sv; }\n\
             int main(void) { printf(\"%d\\n\", *get_tv() + *get_sv()); return 0; }\n",
        );
        let exe = t.path(&format!("tls-{name}"));
        let out = driver(&t, "arm-linux-gnueabihf-gcc").arg("-pie").arg(&object).arg("-o").arg(&exe).output();
        assert_success(&out.unwrap());
        let relocs = readelf_stdout(&["-rW"], &exe);
        assert!(!relocs.contains("R_ARM_TLS"), "{name}: dynamic TLS relocations remain:\n{relocs}");
        let out = qemu_run("qemu-arm-static", "/usr/arm-linux-gnueabihf", &exe);
        assert_eq!(String::from_utf8_lossy(&out.stdout), "42\n", "{name}");
    }
}

/// PR ld/25062: a negative addend on R_ARM_TLS_GOTDESC was not sign-extended
/// on 64-bit hosts and crashed ld (upstream `tls-gdesc-neg`).
/// Checks, for ARM and Thumb callers, that the literal plus the call's return
/// address names the descriptor's GOT slot.
#[test]
fn pr_25062_arm_tls_gotdesc_negative_addend() {
    if !have(&["arm-linux-gnueabihf-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "gdesc.s",
        "\t.text\n\t.arm\n\t.globl foo\n\t.type foo, %function\nfoo:\n\tldr\tr0, 1f\n\tb\t2f\n\
         1:\n\t.word\ttlsdata(tlsdesc) + (. - 2f + 0)\n2:\n\tblx\ttlsdata(tlscall)\n\
         \t.thumb\n\t.globl bar\n\t.type bar, %function\nbar:\n\tldr\tr0, 1f\n\tb\t2f\n\
         1:\n\t.word\ttlsdata(tlsdesc) + (. - 2f + 1)\n2:\n\tblx\ttlsdata(tlscall)\n\
         \t.section .tdata,\"awT\"\n\t.global tlsdata\ntlsdata:\n\t.space\t4\n",
    );
    let out = t.path("gdesc.so");
    assert_success(&ld(&["-m", "armelf_linux_eabi", "-shared"], &[&object], &out));
    let relocs = readelf_stdout(&["-rW"], &out);
    let descs: Vec<u64> = relocs
        .lines()
        .filter(|line| line.contains("R_ARM_TLS_DESC"))
        .map(|line| b29_hex(line.split_whitespace().next().unwrap()))
        .collect();
    assert_eq!(descs.len(), 1, "{relocs}");
    // `bar` is a Thumb function: its symbol value has bit 0 set.
    let (foo, bar) = (b29_nm_address(&out, "foo"), b29_nm_address(&out, "bar") & !1);
    // ARM: the literal is at foo+8 and `blx` at foo+12 returns to foo+16.
    let arm = b29_word_at(&out, ".text", foo + 8).wrapping_add((foo + 16) as u32);
    // Thumb: the literal is at bar+4 and `blx` at bar+8 returns to (bar+12)|1.
    let thumb = b29_word_at(&out, ".text", bar + 4).wrapping_add((bar + 13) as u32);
    assert_eq!(u64::from(arm), descs[0], "ARM caller\n{relocs}");
    assert_eq!(u64::from(thumb), descs[0], "Thumb caller\n{relocs}");
}

/// PR ld/25081: an empty output section with `. = ALIGN(16)` moved its VMA
/// but not its LMA, and the following sections' LMAs drifted until `.data`
/// overlapped `.sec3` ("section .data LMA ... overlaps section .sec3 LMA").
/// Checks the link succeeds, FLASH sections keep LMA == VMA and `.data` loads
/// after `.sec3`.
#[test]
fn pr_25081_empty_aligned_section_keeps_lma_with_vma() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "a.s",
        "\t.text\n\t.globl main\nmain:\n\tmovl g(%rip), %eax\n\tret\n\t.data\n\t.globl g\ng:\t.long 4\n",
    );
    write(
        &t,
        "s.ld",
        "MEMORY\n{\n  FLASH (rx) : ORIGIN = 0, LENGTH = 0x10000000\n\
         RAM (rwx) : ORIGIN = 0x10000000, LENGTH = 0x10000000\n}\n\
         ENTRY(main)\nSECTIONS\n{\n\
         .text : { *(.text*) . = ALIGN(16); LONG(0) LONG(0) LONG(0) } > FLASH\n\
         .sec1 : ALIGN(16) { *(.section_noexist) . = ALIGN(16); __some_symbol = .; } > FLASH\n\
         .sec2 : { *(.bss*) } > FLASH\n\
         .sec3 : { LONG(0) LONG(0) } > FLASH\n\
         .data : { *(.data*) } > RAM AT> FLASH\n\
         .bss : { *(COMMON) } > RAM\n\
         /DISCARD/ : { *(.note.*) }\n}\n",
    );
    let out = t.path("a.out");
    let script = t.path("s.ld");
    assert_success(&ld(&["-T", script.to_str().unwrap()], &[&object], &out));
    let headers = objdump(&["-h"], &out);
    let rows: Vec<(String, u64, u64, u64)> = headers
        .lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            (fields.len() >= 7 && fields[0].parse::<u32>().is_ok())
                .then(|| (fields[1].to_string(), b29_hex(fields[2]), b29_hex(fields[3]), b29_hex(fields[4])))
        })
        .collect();
    for (name, _, vma, lma) in &rows {
        if *vma < 0x10000000 {
            assert_eq!(vma, lma, "{name} LMA differs from its VMA:\n{headers}");
        }
    }
    let row = |name: &str| rows.iter().find(|row| row.0 == name).unwrap_or_else(|| panic!("{name}:\n{headers}"));
    let (sec3, data) = (row(".sec3"), row(".data"));
    assert_eq!(data.2, 0x10000000, "{headers}");
    assert!(data.3 >= sec3.3 + sec3.1, ".data LMA overlaps .sec3:\n{headers}");
}

/// PR ld/25205: on RISC-V, a `call` to an undefined weak function in a
/// non-PIC executable linked with `--export-dynamic` was relaxed against its
/// PLT entry but then resolved to 0: "relocation truncated to fit: R_RISCV_JAL".
/// Checks the link succeeds with text far from 0 and the guarded call runs.
#[test]
fn pr_25205_riscv_weak_undefined_call_export_dynamic() {
    if !have(&["riscv64-linux-gnu-gcc", "qemu-riscv64-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "riscv64-linux-gnu-gcc",
        &["-O1", "-fno-pie"],
        "w.c",
        "#include <stdio.h>\nextern void maybe_missing(void) __attribute__((weak));\n\
         int main(void) {\n  if (maybe_missing) maybe_missing();\n  puts(maybe_missing ? \"present\" : \"absent\");\n\
           return 0;\n}\n",
    );
    for (name, extra) in [("near", None), ("far", Some("-Wl,-Ttext-segment=0x40000000"))] {
        let exe = t.path(name);
        let mut command = driver(&t, "riscv64-linux-gnu-gcc");
        command.args(["-no-pie", "-Wl,--export-dynamic"]).args(extra).arg(&object).arg("-o").arg(&exe);
        assert_success(&command.output().unwrap());
        let out = qemu_run("qemu-riscv64-static", "/usr/riscv64-linux-gnu", &exe);
        assert_eq!(String::from_utf8_lossy(&out.stdout), "absent\n", "{name}");
    }
}

/// PR ld/25210 (also PR ld/24753 on AArch64): `--fix-cortex-a53-835769`
/// together with `--fix-cortex-a53-843419=full` failed with "can not size
/// stub section: invalid operation". Checks the combination links, moves the
/// multiply-accumulate into a veneer and the program computes the right value.
#[test]
fn pr_25210_aarch64_both_cortex_a53_fixes() {
    if !have(&["aarch64-linux-gnu-gcc", "qemu-aarch64-static"]) {
        return;
    }
    let t = TestDir::new();
    let erratum = gas(
        &t,
        "aarch64-linux-gnu-as",
        &[],
        "e.s",
        "\t.text\n\t.align 2\n\t.global a1ldr\n\t.type a1ldr, %function\na1ldr:\n\
         \tldr w7, [x4,8]!\n\tmul w6, w0, w1\n\tldr x4, [x4]\n\tmadd x5, x2, x3, x6\n\tmov x0, x5\n\tret\n\
         \t.size a1ldr, .-a1ldr\n\t.section .note.GNU-stack,\"\",%progbits\n",
    );
    write(
        &t,
        "m.c",
        "#include <stdio.h>\nlong a1ldr(long, long, long, long, long *);\n\
         int main(void) { long buf[2] = {0, 0}; printf(\"%ld\\n\", a1ldr(3, 5, 6, 7, buf)); return 0; }\n",
    );
    let exe = t.path("em");
    let mut command = driver(&t, "aarch64-linux-gnu-gcc");
    command.args(["-Wl,--fix-cortex-a53-835769", "-Wl,--fix-cortex-a53-843419=full", "m.c"]);
    assert_success(&command.arg(&erratum).arg("-o").arg(&exe).output().unwrap());
    let disassembly = tool_stdout("aarch64-linux-gnu-objdump", &["-d"], &exe);
    let body = b29_function_lines(&disassembly, "a1ldr");
    assert!(body.len() >= 4 && !body[3].contains("madd"), "erratum 835769 sequence not patched:\n{body:#?}");
    assert!(body[3].contains("\tb\t"), "expected a branch to a veneer:\n{body:#?}");
    let out = qemu_run("qemu-aarch64-static", "/usr/aarch64-linux-gnu", &exe);
    assert_eq!(String::from_utf8_lossy(&out.stdout), "57\n");
}

/// PR ld/24753: building any ARM shared library that needed a stub failed
/// with "section size (...) is larger than file size (...), can not size stub
/// section" because the stub section was charged to the small first input
/// (`crti.o`). Checks a shared library with an ARM-to-Thumb branch stub links
/// and works.
#[test]
fn pr_24753_arm_shared_library_with_interworking_stub() {
    if !have(&["arm-linux-gnueabihf-gcc", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "lib.s",
        "\t.syntax unified\n\t.arm\n\t.text\n\t.globl entry\n\t.type entry, %function\nentry:\n\tb thumb_impl\n\
         \t.size entry, .-entry\n\t.thumb\n\t.thumb_func\n\t.type thumb_impl, %function\nthumb_impl:\n\
         \tmovs r0, #42\n\tbx lr\n\t.size thumb_impl, .-thumb_impl\n\t.section .note.GNU-stack,\"\",%progbits\n",
    );
    let lib = t.path("libl.so");
    let out = driver(&t, "arm-linux-gnueabihf-gcc").arg("-shared").arg(&object).arg("-o").arg(&lib).output();
    assert_success(&out.unwrap());
    write(
        &t,
        "main.c",
        "#include <stdio.h>\nint entry(void);\nint main(void) { printf(\"%d\\n\", entry()); return 0; }\n",
    );
    let exe = t.path("mainl");
    let out = driver(&t, "arm-linux-gnueabihf-gcc").arg("main.c").arg(&lib).arg("-o").arg(&exe).output();
    assert_success(&out.unwrap());
    let out = qemu_run("qemu-arm-static", "/usr/arm-linux-gnueabihf", &exe);
    assert_eq!(String::from_utf8_lossy(&out.stdout), "42\n");
}

/// PR ld/24709: a CMSE secure gateway placed too far from its entry function
/// (`--section-start=.gnu.sgstubs=0x20400000`) crashed ld with an assertion
/// failure in the far-call stub code. Checks the link does not crash; if it
/// succeeds, `foo` is `sg` + `b.w` and the branch reaches `__acle_se_foo`
/// (directly or through a movw/movt veneer).
#[test]
fn pr_24709_arm_cmse_far_secure_gateway() {
    if !have(&["arm-linux-gnueabihf-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "arm-linux-gnueabihf-gcc",
        &["-mcmse", "-march=armv8-m.main", "-mthumb", "-mfloat-abi=soft", "-O1"],
        "cmse.c",
        "int __attribute__((cmse_nonsecure_entry)) foo(int x) { return x + 1; }\nint main(void) { return foo(1); }\n",
    );
    let out = t.path("cmse.out");
    let args = ["-m", "armelf_linux_eabi", "-e", "main", "--section-start=.gnu.sgstubs=0x20400000"];
    let result = ld(&args, &[&object], &out);
    no_crash(&result);
    if !result.status.success() {
        return;
    }
    let target = b29_nm_address(&out, "__acle_se_foo") | 1;
    let disassembly = tool_stdout("arm-linux-gnueabihf-objdump", &["-d"], &out);
    let gateway = b29_function_lines(&disassembly, "foo");
    assert!(gateway.len() >= 2 && gateway[0].contains("\tsg"), "{disassembly}");
    assert!(gateway[1].contains("\tb.w\t"), "{disassembly}");
    let branch = b29_hex(gateway[1].split('\t').nth(3).unwrap().split_whitespace().next().unwrap());
    if branch | 1 == target {
        return;
    }
    // A veneer at the branch target must build the address and branch to it.
    let key = format!("{branch:x}");
    let veneer: Vec<&str> = disassembly
        .lines()
        .skip_while(|line| line.split(':').next().map(str::trim) != Some(key.as_str()))
        .take(4)
        .collect();
    let immediate = |mnemonic: &str| {
        veneer
            .iter()
            .find(|line| line.contains(mnemonic))
            .and_then(|line| line.split('#').nth(1))
            .and_then(|text| text.split_whitespace().next())
            .map(|text| text.parse::<u64>().unwrap())
    };
    let (Some(low), Some(high)) = (immediate("\tmovw"), immediate("\tmovt")) else {
        panic!("the gateway branch does not reach __acle_se_foo:\n{disassembly}");
    };
    assert_eq!((high << 16) | low, target, "{disassembly}");
    assert!(veneer.iter().any(|line| line.contains("\tbx\t")), "{disassembly}");
}

/// PR ld/24769 (RISC-V): partial RELRO left `.got` outside PT_GNU_RELRO.
/// Checks `.got` lies wholly inside PT_GNU_RELRO with `-z relro` (lazy and
/// now) and the program runs.
#[test]
fn pr_24769_riscv_got_inside_relro() {
    if !have(&["riscv64-linux-gnu-gcc", "qemu-riscv64-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "riscv64-linux-gnu-gcc",
        &["-fPIC"],
        "a.c",
        "#include <stdio.h>\nextern int x;\nint *p = &x;\nint x = 3;\n\
         int main(void) { printf(\"%d\\n\", *p); return 0; }\n",
    );
    for (name, binding) in [("lazy", "-Wl,-z,lazy"), ("now", "-Wl,-z,now")] {
        let exe = t.path(name);
        let mut command = driver(&t, "riscv64-linux-gnu-gcc");
        command.args(["-pie", "-Wl,-z,relro", binding]).arg(&object).arg("-o").arg(&exe);
        assert_success(&command.output().unwrap());
        let segments = readelf_stdout(&["-lW"], &exe);
        let relro = segments
            .lines()
            .find(|line| line.trim_start().starts_with("GNU_RELRO"))
            .unwrap_or_else(|| panic!("{name}: no PT_GNU_RELRO:\n{segments}"));
        let fields: Vec<&str> = relro.split_whitespace().collect();
        let (start, size) = (b29_hex(fields[2]), b29_hex(fields[5]));
        let (got, got_size) = b29_section(&exe, ".got").expect(".got");
        assert!(got >= start && got + got_size <= start + size, "{name}: .got outside RELRO:\n{segments}");
        let out = qemu_run("qemu-riscv64-static", "/usr/riscv64-linux-gnu", &exe);
        assert_eq!(String::from_utf8_lossy(&out.stdout), "3\n", "{name}");
    }
}

/// PR ld/25243: with a `.ARM.extab` whose size is not a multiple of 4,
/// `__exidx_start` was defined at the end of `.ARM.extab`, before the aligned
/// start of `.ARM.exidx`, and statically linked C++ exceptions aborted.
/// Checks `__exidx_start` is the start of `.ARM.exidx` and a throw is caught.
#[test]
fn pr_25243_arm_exidx_start_after_unaligned_extab() {
    if !have(&["arm-linux-gnueabihf-g++", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "arm-linux-gnueabihf-g++",
        &["-O1"],
        "ex.cc",
        "#include <exception>\n#include <iostream>\nint main() {\n\
           try { throw int(42); } catch (int v) { std::cout << \"caught \" << v << std::endl; return 0; }\n\
           return 1;\n}\n",
    );
    let odd = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "odd.s",
        "\t.section .ARM.extab,\"a\",%progbits\n\t.p2align 0\n\t.byte 1, 2, 3\n\
         \t.section .note.GNU-stack,\"\",%progbits\n",
    );
    let exe = t.path("ex");
    let out = driver(&t, "arm-linux-gnueabihf-g++").arg("-static").arg(&object).arg(&odd).arg("-o").arg(&exe).output();
    assert_success(&out.unwrap());
    let (exidx, _) = b29_section(&exe, ".ARM.exidx").expect(".ARM.exidx");
    assert_eq!(b29_nm_address(&exe, "__exidx_start"), exidx);
    let out = qemu_run("qemu-arm-static", "/usr/arm-linux-gnueabihf", &exe);
    assert_eq!(String::from_utf8_lossy(&out.stdout), "caught 42\n");
    assert_eq!(out.status.code(), Some(0));
}

/// PR ld/25244: `--print-memory-usage` divided by zero for a MEMORY region of
/// length 0 and printed a NaN percentage. Checks the zero-length region gets
/// its own line with no percentage and no NaN/inf.
#[test]
fn pr_25244_print_memory_usage_zero_length_region() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "a.s", ".globl _start\n.text\n_start: ret\n");
    write(
        &t,
        "pm.ld",
        "MEMORY\n{\n  rom : ORIGIN = 0x100000, LENGTH = 0x1000\n  empty : ORIGIN = 0x300000, LENGTH = 0\n}\n\
         SECTIONS\n{\n  .text : { *(.text) } > rom\n  /DISCARD/ : { *(.note.*) }\n}\n",
    );
    let out = t.path("pm");
    let script = t.path("pm.ld");
    let result = ld(&["-T", script.to_str().unwrap(), "--print-memory-usage"], &[&object], &out);
    assert_success(&result);
    let stdout = String::from_utf8_lossy(&result.stdout).into_owned();
    let lower = stdout.to_lowercase();
    assert!(!lower.contains("nan") && !lower.contains("inf"), "{stdout}");
    let rom = stdout.lines().find(|line| line.trim_start().starts_with("rom:")).expect(&stdout);
    assert!(rom.contains('%'), "{stdout}");
    let empty = stdout.lines().find(|line| line.trim_start().starts_with("empty:")).expect(&stdout);
    assert!(!empty.contains('%') && !empty.contains("rom"), "{stdout}");
}

/// PR ld/25294: the linker plugin was told `foo@VERS_1` / `foo@@VERS_2`
/// definitions were PREVAILING_DEF_IRONLY although they are exported, so LTO
/// could drop them from a shared library. Checks an `-flto` shared library
/// exports both versions and each resolves to its own definition.
#[test]
fn pr_25294_lto_shared_library_keeps_symver_definitions() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &["-O2", "-flto", "-fPIC"],
        "v.c",
        "__attribute__((symver(\"foo@VERS_1\"))) int foo_v1(void) { return 1; }\n\
         __attribute__((symver(\"foo@@VERS_2\"))) int foo_v2(void) { return 2; }\n",
    );
    write(&t, "v.map", "VERS_1 { global: foo; local: *; };\nVERS_2 { global: foo; } VERS_1;\n");
    let lib = t.path("libv.so");
    let mut command = driver(&t, "gcc");
    command.args(["-O2", "-flto", "-shared", "-Wl,--version-script=v.map"]).arg(&object).arg("-o").arg(&lib);
    assert_success(&command.output().unwrap());
    let symbols = readelf_stdout(&["--dyn-syms", "-W"], &lib);
    for name in ["foo@VERS_1", "foo@@VERS_2"] {
        assert!(symbols.lines().any(|l| l.contains(" FUNC ") && l.ends_with(name)), "{name}:\n{symbols}");
    }
    write(
        &t,
        "m.c",
        "#define _GNU_SOURCE\n#include <dlfcn.h>\n#include <stdio.h>\nint foo(void);\n\
         int main(int argc, char **argv) {\n  void *h = dlopen(argv[1], RTLD_NOW);\n  if (!h) return 9;\n\
           int (*v1)(void) = (int (*)(void))dlvsym(h, \"foo\", \"VERS_1\");\n\
           int (*v2)(void) = (int (*)(void))dlvsym(h, \"foo\", \"VERS_2\");\n\
           printf(\"%d %d %d\\n\", foo(), v1 ? v1() : -1, v2 ? v2() : -1);\n  return 0;\n}\n",
    );
    let exe = t.path("m");
    let out = driver(&t, "gcc").arg("m.c").arg(&lib).arg("-ldl").arg("-o").arg(&exe).output();
    assert_success(&out.unwrap());
    let out = Command::new(&exe).arg(&lib).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&out.stdout), "2 1 2\n");
}

/// PR ld/25151: `--oformat binary -Ttext 0xFFFFFFFFFF840000` left the
/// default-placed `.note.gnu.property` near the usual base, so the raw image
/// had to span almost the whole address space. Checks the link fails with a
/// diagnostic naming the sections whose load addresses are that far apart.
#[test]
fn pr_25151_far_raw_image_names_the_spanning_sections() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "far.s",
        ".text\n.globl _start\n_start: ret\n.section .note.gnu.property,\"a\",@note\n.p2align 3\n\
         .long 4, 16, 5\n.string \"GNU\"\n.long 0xc0000002, 4, 3\n.p2align 3\n",
    );
    let out = ld(&["--oformat", "binary", "-Ttext", "0xFFFFFFFFFF840000"], &[&object], &t.path("far.bin"));
    let stderr = rejected(&out);
    assert!(stderr.contains(".text") && stderr.contains(".note.gnu.property"), "{stderr}");
}
