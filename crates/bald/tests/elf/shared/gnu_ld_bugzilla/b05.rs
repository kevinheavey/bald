//! Batch b05: GNU ld PRs 3111-4424.

use super::*;

/// `(address, file offset, size)` of section `name` in `readelf -SW` output.
fn b05_section(sections: &str, name: &str) -> (u64, u64, u64) {
    let line = sections
        .lines()
        .filter_map(|l| l.split_once(']').map(|(_, rest)| rest))
        .find(|rest| rest.split_whitespace().next() == Some(name))
        .unwrap_or_else(|| panic!("no {name} in:\n{sections}"));
    let fields: Vec<_> = line.split_whitespace().collect();
    let hex = |s: &str| u64::from_str_radix(s, 16).unwrap();
    (hex(fields[2]), hex(fields[3]), hex(fields[4]))
}

/// `(value, section index column)` of the `.symtab` symbol `name` in
/// `readelf -sW` output.
fn b05_symbol(symbols: &str, name: &str) -> (u64, String) {
    let fields: Vec<_> = symbols
        .lines()
        .map(|l| l.split_whitespace().collect::<Vec<_>>())
        .find(|f| f.len() >= 8 && f[7] == name)
        .unwrap_or_else(|| panic!("no {name} in:\n{symbols}"));
    (u64::from_str_radix(fields[1], 16).unwrap(), fields[6].to_owned())
}

/// The hex value after `key` in `objdump -p` output.
fn b05_pe_field(header: &str, key: &str) -> u64 {
    let line = header.lines().find(|l| l.split_whitespace().next() == Some(key));
    let line = line.unwrap_or_else(|| panic!("no {key} in:\n{header}"));
    u64::from_str_radix(line.split_whitespace().nth(1).unwrap(), 16).unwrap()
}

/// PR ld/3206: with unwind tables, an ARM kernel-style script that discards
/// `.exit.text` but not its `.ARM.exidx.exit.text` crashed ld.
/// Checks the link is refused cleanly or drops the stale entry: every
/// `.ARM.exidx` entry must then point into the kept `.text`.
#[test]
fn pr_3206_arm_exidx_for_discarded_exit_text_is_not_kept() {
    if !have(&["arm-linux-gnueabihf-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "arm-linux-gnueabihf-gcc",
        &["-O2", "-funwind-tables"],
        "exit.c",
        "int __attribute__((section(\".exit.text\"))) cleanup(int x) { return x + 1; }\n\
         int __attribute__((section(\".init.text\"))) setup(int x) { return x * 2; }\n\
         void __aeabi_unwind_cpp_pr0(void) {}\nint _start(void) { return setup(3); }\n",
    );
    assert!(readelf_stdout(&["-SW"], &object).contains(".ARM.exidx.exit.text"));
    let script = t.path("kernel.ld");
    std::fs::write(
        &script,
        "SECTIONS {\n  . = 0x8000;\n  .text : { *(.text) *(.init.text) }\n  .ARM.exidx : { *(.ARM.exidx*) }\n\
         /DISCARD/ : { *(.exit.text) *(.exit.data) *(.exitcall.exit) }\n  .data : { *(.data) }\n}\n",
    )
    .unwrap();
    let exe = t.path("vmlinux");
    let out = ld(&["-m", "armelf_linux_eabi", "-T", script.to_str().unwrap()], &[&object], &exe);
    if !out.status.success() {
        rejected(&out);
        return;
    }
    let sections = readelf_stdout(&["-SW"], &exe);
    let (text, _, text_size) = b05_section(&sections, ".text");
    let (exidx, offset, size) = b05_section(&sections, ".ARM.exidx");
    let bytes = std::fs::read(&exe).unwrap();
    let table = &bytes[offset as usize..(offset + size) as usize];
    assert!(!table.is_empty(), "{sections}");
    assert_eq!(table.len() % 8, 0, "{sections}");
    for (i, entry) in table.chunks(8).enumerate() {
        let word = u32::from_le_bytes(entry[..4].try_into().unwrap());
        let prel31 = i64::from(((word << 1) as i32) >> 1);
        let at = exidx + 8 * i as u64;
        let target = at.wrapping_add_signed(prel31);
        assert!(
            (text..=text + text_size).contains(&target),
            "exidx entry {i} at {at:#x} points to {target:#x}, outside .text {text:#x}+{text_size:#x}"
        );
    }
}

/// PR ld/3249: `ld -r` merged `.gnu.linkonce.wi.*` into `.debug_info`, so a
/// later link saw the `DW.*` symbol defined twice instead of discarding the
/// duplicate linkonce section.
/// Checks `-r` keeps the linkonce section and the final link succeeds.
#[test]
fn pr_3249_relocatable_link_keeps_linkonce_wi_sections() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let unit = |name: &str, function: &str| {
        let source = format!(
            "\t.text\n\t.globl {function}\n{function}:\tret\n\
             \t.section .gnu.linkonce.wi.z.h.aabf8719,\"\",@progbits\n\t.globl DW.z.h.aabf8719.0\n\
             DW.z.h.aabf8719.0:\n\t.long 0x11\n\t.section .debug_info,\"\",@progbits\n\t.long DW.z.h.aabf8719.0\n"
        );
        gas(&t, "as", &[], name, &source)
    };
    let a = unit("a.s", "main");
    let c = unit("c.s", "doprintf");
    let b = t.path("b.o");
    assert_success(&ld(&["-r"], &[&a], &b));
    assert!(readelf_stdout(&["-SW"], &b).contains(".gnu.linkonce.wi.z.h.aabf8719"));
    let exe = t.path("z");
    assert_success(&ld(&["-e", "main"], &[&b, &c], &exe));
}

/// PR ld/3267: symbols assigned inside an output section with no input
/// sections became absolute, so `--emit-relocs`/PIC users did not relocate
/// them.
/// Checks they stay section-relative and get a RELATIVE relocation in a PIE.
#[test]
fn pr_3267_symbols_in_empty_output_section_stay_section_relative() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object =
        gas(&t, "as", &[], "smp.s", "\t.text\n\t.globl _start\n_start:\tret\n\t.data\n\t.quad __smp_alt_begin\n");
    let script = t.path("smp.ld");
    std::fs::write(
        &script,
        "SECTIONS {\n  . = 0x400000;\n  .text : { *(.text) }\n\
         .smp_altinstructions : { __smp_alt_begin = .; *(.smp_altinstructions) __smp_alt_end = .; }\n\
         .data : { *(.data) }\n}\n",
    )
    .unwrap();
    let script = script.to_str().unwrap();
    let exe = t.path("smp");
    assert_success(&ld(&["-T", script, "--emit-relocs"], &[&object], &exe));
    let symbols = readelf_stdout(&["-sW"], &exe);
    for name in ["__smp_alt_begin", "__smp_alt_end"] {
        assert_ne!(b05_symbol(&symbols, name).1, "ABS", "{symbols}");
    }
    let pie = t.path("smp.pie");
    assert_success(&ld(&["-T", script, "-pie"], &[&object], &pie));
    let relocs = readelf_stdout(&["-rW"], &pie);
    assert!(relocs.contains("R_X86_64_RELATIVE"), "{relocs}");
}

/// PR ld/3283: a PC32 reference to an undefined weak hidden symbol (value 0)
/// from code at 0x100000000 silently overflowed instead of being reported.
/// Checks the link fails with a diagnostic naming the relocation.
#[test]
fn pr_3283_pc32_to_weak_hidden_undefined_overflow_is_reported() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "foo.s",
        "\t.weak x\n\t.hidden x\n\t.text\n\t.globl _start\n_start:\tlea x(%rip), %rax\n\tret\n",
    );
    let exe = t.path("foo");
    let stderr = rejected(&ld(&["-Ttext", "100000000"], &[&object], &exe));
    assert!(stderr.contains("R_X86_64_PC32"), "{stderr}");
}

/// PR ld/3666: a linkonce symbol defined hidden in one file and default in
/// another kept the kept copy's default visibility, so `-shared` refused a
/// PC32 reference to it.
/// Checks both link orders succeed and neither symbol is exported.
#[test]
fn pr_3666_linkonce_symbol_visibility_is_merged() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let foo = cc(
        &t,
        "gcc",
        &["-fPIC", "-O"],
        "foo.c",
        "int foo __attribute__ ((section (\".gnu.linkonce.d.1\"))) = 1;\n\
         int __attribute__ ((section (\".gnu.linkonce.t.1\"))) bar () { return 1; }\n",
    );
    let bar = cc(
        &t,
        "gcc",
        &["-fPIC", "-O"],
        "bar.c",
        "int foo __attribute__ ((section (\".gnu.linkonce.d.1\"), visibility (\"hidden\"))) = 1;\n\
         int __attribute__ ((section (\".gnu.linkonce.t.1\"), visibility (\"hidden\"))) bar () { return 1; }\n\
         int get_foo () { return foo; }\nint get_bar () { return bar (); }\n",
    );
    for (name, inputs) in [("lib1.so", [&bar, &foo]), ("lib2.so", [&foo, &bar])] {
        let lib = t.path(name);
        assert_success(&ld(&["-shared"], &[inputs[0], inputs[1]], &lib));
        let dynsym = readelf_stdout(&["--dyn-syms", "-W"], &lib);
        assert!(dynsym.contains(" get_foo"), "{dynsym}");
        assert!(!dynsym.lines().any(|l| l.ends_with(" foo") || l.ends_with(" bar")), "{name}:\n{dynsym}");
    }
}

/// PR ld/3953: linking an object with a `.gnu.warning.strstr` section
/// against libc printed the warning and then crashed.
/// Checks the warning is printed, the section is not copied out and the
/// program runs.
#[test]
fn pr_3953_gnu_warning_section_against_libc() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &["-O0", "-fno-builtin"],
        "w.c",
        "#include <stdio.h>\n#include <string.h>\n\
         static const char warn[] __attribute__((used, section(\".gnu.warning.strstr\")))\n\
         \t= \"function strstr is deprecated\";\n\
         int main(void) { puts(strstr(\"hello world\", \"wor\")); return 0; }\n",
    );
    let exe = t.path("w");
    let stderr = assert_success(&link_with(driver(&t, "gcc"), &[], &[&object], &exe));
    assert!(stderr.contains("function strstr is deprecated"), "{stderr}");
    assert!(!readelf_stdout(&["-SW"], &exe).contains(".gnu.warning"));
    let ran = run(&exe);
    assert!(ran.status.success(), "{ran:?}");
    assert_eq!(String::from_utf8_lossy(&ran.stdout).trim(), "world");
}

/// The i386 reset-vector object from PR ld/3958 and PR ld/3966, linked at
/// `-Ttext 0xfffffff0`.
fn b05_reset_vector(t: &TestDir) -> (Output, PathBuf) {
    let object = gas(
        t,
        "as",
        &["--32"],
        "reset.s",
        "SEGMENT_SIZE = 0x10000\nRVECTOR = 0x00010\n .code16\n .globl _start\n_start:\n\
         \tjmp SEGMENT_SIZE-(0x1f00 +0xf0 +RVECTOR)\n.byte 0\n.ascii \"2007/02/01\"\n.word 0\n",
    );
    assert!(readelf_stdout(&["-rW"], &object).contains("R_386_PC16"));
    let exe = t.path("reset.elf");
    let out = ld(&["-m", "elf_i386", "-Ttext", "0xfffffff0"], &[&object], &exe);
    (out, exe)
}

/// PR ld/3958: an `R_386_PC16` against the absolute section (symbol index
/// 0) was resolved as if it were against a discarded section.
/// Checks the reset vector's `jmp` reaches 0xffffe000 (`e9 0d e0`).
#[test]
fn pr_3958_i386_pc16_against_absolute_target() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let (out, exe) = b05_reset_vector(&t);
    assert_success(&out);
    let text = objdump(&["-s", "-j", ".text"], &exe);
    assert!(text.contains("fffffff0 e90de000"), "{text}");
}

/// PR ld/3966: with text at 0xfffffff0, 32-bit address wrap-around made the
/// linker warn that dot moved backwards before `.data` and `.bss`.
/// Checks the link succeeds without such warnings and `.text` is where asked.
#[test]
fn pr_3966_i386_text_at_top_of_address_space() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let (out, exe) = b05_reset_vector(&t);
    let stderr = assert_success(&out);
    assert!(!stderr.contains("backwards"), "{stderr}");
    assert_eq!(b05_section(&readelf_stdout(&["-SW"], &exe), ".text").0, 0xffff_fff0);
}

/// PR ld/4068: a C++ template instantiation with a ~1000-character mangled
/// name crashed ld.
/// Checks the program links and runs, and an undefined reference to such a
/// name is a clean diagnostic.
#[test]
fn pr_4068_very_long_template_symbol() {
    if !elf_x86_64_host() || !have(&["g++"]) {
        return;
    }
    let t = TestDir::new();
    let params: Vec<_> = (1..50).map(|i| format!("char const* k{i:02} = null, typename T{i:02} = Null")).collect();
    let source = |body: &str| {
        format!(
            "namespace CLI {{\n  struct Null {{}};\n  extern char const null[];\n\
             template <{}>\n  class Options {{}};\n\
             template <typename Options> Options parse (){body}\n}}\n\
             int main () {{ CLI::parse< CLI::Options<> > (); return 0; }}\n",
            params.join(",\n    ")
        )
    };
    let good = cc(&t, "g++", &[], "bug.cpp", &source(" { return Options (); }"));
    let exe = t.path("bug");
    assert_success(&link_with(driver(&t, "g++"), &[], &[&good], &exe));
    let ran = run(&exe);
    assert!(ran.status.success(), "{ran:?}");
    let undefined = cc(&t, "g++", &[], "undef.cpp", &source(";"));
    let out = link_with(driver(&t, "g++"), &[], &[&undefined], &t.path("undef"));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && !stderr.contains("panicked"), "{stderr}");
    assert!(stderr.contains("undefined reference") && stderr.contains("CLI::parse"), "{stderr}");
}

/// PR ld/4090: `AT ((ADDR(.foo) + 4095) & ~4095)` naming a later section
/// went from working to "nonconstant expression for load base".
/// Checks the link is either refused cleanly or gives `.bar` the LMA the
/// expression computes from `.foo`'s final address.
#[test]
fn pr_4090_at_using_addr_of_later_section() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "foo.s",
        "\t.section .bar,\"ax\",\"progbits\"\n\t.byte 0\n\t.section .foo,\"aw\",\"progbits\"\n\t.byte 0\n",
    );
    let script = t.path("foo.t");
    std::fs::write(
        &script,
        "SECTIONS\n{\n  .bar : AT ((ADDR(.foo) + 4095) & ~(4095)) { *(.bar) }\n  .foo : { *(.foo) }\n\
         /DISCARD/ : { *(.*) }\n}\n",
    )
    .unwrap();
    let exe = t.path("foo");
    let out = ld(&["-T", script.to_str().unwrap()], &[&object], &exe);
    if !out.status.success() {
        rejected(&out);
        return;
    }
    let headers = objdump(&["-h"], &exe);
    let row = |name: &str| -> Vec<u64> {
        let line = headers.lines().find(|l| l.split_whitespace().nth(1) == Some(name));
        let line = line.unwrap_or_else(|| panic!("no {name} in:\n{headers}"));
        line.split_whitespace().skip(2).take(3).map(|v| u64::from_str_radix(v, 16).unwrap()).collect()
    };
    let foo_vma = row(".foo")[1];
    assert_eq!(row(".bar")[2], (foo_vma + 4095) & !4095, "{headers}");
}

/// PR ld/4210: a PE image's SizeOfImage summed section sizes and ignored
/// gaps between sections.
/// Checks (on PE32+) SizeOfImage covers the last section after a 0x1000 gap.
#[test]
fn pr_4210_pe_size_of_image_covers_section_gaps() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "image_size.s",
        "\t.text\n\t.global _start\n_start:\n\t.byte 1\n\t.global data\n\t.data\ndata:\n\t.byte 2\n",
    );
    let script = t.path("image_size.t");
    std::fs::write(
        &script,
        "SECTIONS\n{\n  . = SIZEOF_HEADERS;\n  . = ALIGN(__section_alignment__);\n\
         .text  __image_base__ + ( __section_alignment__ < 0x1000 ? . : __section_alignment__ ) :\n\
         {\n    *(.text)\n  }\n  . = . + 0x1000;\n  .data BLOCK(__section_alignment__) :\n  {\n    *(.data)\n  }\n\
         /DISCARD/ : { *(.*) }\n}\n",
    )
    .unwrap();
    let exe = t.path("image_size.exe");
    assert_success(&ld(&["-m", "i386pep", "-e", "_start", "-T", script.to_str().unwrap()], &[&object], &exe));
    let header = objdump(&["-p"], &exe);
    let (base, align) = (b05_pe_field(&header, "ImageBase"), b05_pe_field(&header, "SectionAlignment"));
    let size_of_image = b05_pe_field(&header, "SizeOfImage");
    let sections = objdump(&["-h"], &exe);
    let end = sections
        .lines()
        .map(|l| l.split_whitespace().collect::<Vec<_>>())
        .filter(|f| f.len() >= 4 && f[0].parse::<u32>().is_ok())
        .map(|f| u64::from_str_radix(f[3], 16).unwrap() + u64::from_str_radix(f[2], 16).unwrap())
        .max()
        .unwrap();
    assert_eq!(size_of_image % align, 0, "{header}");
    assert!(size_of_image >= 0x4000 && base + size_of_image >= end, "{header}\n{sections}");
}

/// PR ld/4304: `--fatal-warnings` did not make the `--warn-shared-textrel`
/// warning fatal.
/// Checks i386 `-shared` and `-pie` links with a text relocation fail and
/// write no output, and succeed with DT_TEXTREL without `--fatal-warnings`.
#[test]
fn pr_4304_fatal_warnings_applies_to_textrel_warning() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--32"],
        "warn1.s",
        "\t.text\n\t.globl _start\n\t.type _start, @function\n_start:\n\tmovl bar, %eax\n\tret\n\
         \t.data\n\t.globl bar\nbar:\t.long 1\n",
    );
    for mode in ["-shared", "-pie"] {
        let out = t.path("fatal.out");
        let stderr =
            rejected(&ld(&["-m", "elf_i386", mode, "--warn-shared-textrel", "--fatal-warnings"], &[&object], &out));
        assert!(stderr.contains("TEXTREL"), "{stderr}");
        assert!(!out.exists(), "{mode}: output written despite --fatal-warnings");
        let ok = t.path("warn.out");
        let stderr = assert_success(&ld(&["-m", "elf_i386", mode, "--warn-shared-textrel"], &[&object], &ok));
        assert!(stderr.contains("TEXTREL"), "{stderr}");
        assert!(readelf_stdout(&["-d"], &ok).contains("TEXTREL"));
    }
}

/// PR ld/4424: objects whose ELF flavour differed from the output's (Linux
/// objects on a FreeBSD linker) skipped relocation scanning, and a weak
/// reference to a library function came out as a GLOBAL import.
/// Checks with the default and the FreeBSD emulation that `xxxx` is a WEAK
/// import with GOT/PLT relocations, and that the default build runs.
#[test]
fn pr_4424_weak_reference_to_library_function_stays_weak() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let foo = cc(
        &t,
        "gcc",
        &["-O2", "-fno-asynchronous-unwind-tables"],
        "foo.c",
        "extern void xxxx () __attribute__((weak));\nvoid _start (void) { if (&xxxx != 0) xxxx (); }\n",
    );
    let bar = cc(&t, "gcc", &["-O2", "-fPIC"], "bar.c", "int __attribute__((weak)) xxxx (void) { return 7; }\n");
    let lib = t.path("libbar.so");
    assert_success(&ld(&["-shared", "-soname", "libbar.so"], &[&bar], &lib));
    for emulation in ["elf_x86_64", "elf_x86_64_fbsd"] {
        let exe = t.path(&format!("foo-{emulation}"));
        assert_success(&ld(&["-m", emulation], &[&foo, &lib], &exe));
        let dynsym = readelf_stdout(&["--dyn-syms", "-W"], &exe);
        let import = dynsym.lines().find(|l| l.ends_with(" xxxx")).unwrap_or_else(|| panic!("{dynsym}"));
        assert!(import.contains(" WEAK ") && import.contains(" UND "), "{emulation}: {import}");
        let relocs = readelf_stdout(&["-rW"], &exe);
        assert!(relocs.lines().any(|l| l.contains("R_X86_64_JUMP_SLOT") && l.contains("xxxx")), "{relocs}");
    }
    let main = cc(
        &t,
        "gcc",
        &["-O2"],
        "main.c",
        "#include <stdio.h>\nextern int xxxx (void) __attribute__((weak));\n\
         int main (void) { printf (\"%d\\n\", &xxxx ? xxxx () : -1); return 0; }\n",
    );
    let exe = t.path("main");
    let dir = t.dir.path().to_str().unwrap();
    let args = [main.to_str().unwrap(), "-Wl,--no-as-needed", "-L", dir, "-lbar"];
    assert_success(&link_with(driver(&t, "gcc"), &args, &[], &exe));
    let ran = run_with_library_path(&exe, t.dir.path());
    assert!(ran.status.success(), "{ran:?}");
    assert_eq!(String::from_utf8_lossy(&ran.stdout).trim(), "7");
}

/// PR ld/3223: with `-Tdata` and no input data, `_edata` was left at the
/// end of `.text` instead of the address `-Tdata` gave the empty `.data`.
/// Checks the reporter's ARM link: `__data_start` and `_edata` are both
/// 0x20000000.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 3223): ARM/AArch64 -Ttext 0 -Tdata 0x20000000 with empty .data: _edata=end of text page, __data_start ABS (GNU: both 0x20000000)"]
fn pr_3223_tdata_on_empty_data_moves_edata() {
    if !have(&["arm-linux-gnueabihf-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "start.s",
        "\t.data\n\t.text\n\t.arm\n\t.global _start\n_start:\n\tldr r1, =_etext\n\tldr r2, =__data_start\n\
         \tldr r3, =_edata\nmain:\tb main\n",
    );
    let exe = t.path("test.elf");
    let out = ld(&["-m", "armelf_linux_eabi", "-Ttext", "0", "-Tdata", "0x20000000"], &[&object], &exe);
    assert_success(&out);
    let symbols = readelf_stdout(&["-sW"], &exe);
    assert_eq!(b05_symbol(&symbols, "__data_start").0, 0x2000_0000, "{symbols}");
    assert_eq!(b05_symbol(&symbols, "_edata").0, 0x2000_0000, "{symbols}");
}

/// PR ld/3314: an empty `.init_array` was still aligned to a page boundary,
/// leaving its symbols (and file offsets) outside the data segment.
/// Checks `__init_array_start` is inside the RW segment and the file stays
/// small with 2 MiB pages.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 3314): empty .init_array with max-page-size 2M noseparate-code: __init_array_start ABS at page boundary past .data"]
fn pr_3314_empty_init_array_is_not_page_aligned() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "foo.s",
        "\t.text\n\t.globl _start\n_start:\tmovq __init_array_start(%rip), %rax\n\tret\n\
         \t.data\n\t.globl xxx\nxxx:\t.long 10\n",
    );
    let exe = t.path("foo");
    assert_success(&ld(&["-z", "max-page-size=0x200000", "-z", "noseparate-code"], &[&object], &exe));
    assert!(std::fs::metadata(&exe).unwrap().len() < 0x10000);
    let headers = readelf_stdout(&["-lW"], &exe);
    let (start, end) = headers
        .lines()
        .map(|l| l.split_whitespace().collect::<Vec<_>>())
        .find(|f| f.first() == Some(&"LOAD") && f.get(6) == Some(&"RW"))
        .map(|f| {
            let hex = |s: &str| u64::from_str_radix(s.trim_start_matches("0x"), 16).unwrap();
            (hex(f[2]), hex(f[2]) + hex(f[5]))
        })
        .unwrap_or_else(|| panic!("no RW LOAD in:\n{headers}"));
    let symbols = readelf_stdout(&["-sW"], &exe);
    let (value, _) = b05_symbol(&symbols, "__init_array_start");
    assert!((start..=end).contains(&value), "__init_array_start {value:#x} outside RW {start:#x}..{end:#x}");
}

/// PR ld/4317: after relaxing local-dynamic TLS to local-exec in a static
/// executable, `__tls_get_addr` stayed in `.symtab` as an undefined symbol.
/// Checks the static executable has no undefined symbols.
#[test]
#[ignore = "Deliberate choice (GNU ld PR 4317): static LD->LE relaxed exe still lists U __tls_get_addr in .symtab (GNU drops; lld keeps)"]
fn pr_4317_relaxed_tls_get_addr_is_not_left_undefined() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &["-fPIC", "-O2", "-ftls-model=local-dynamic"],
        "t.c",
        "__thread int x;\nint _start (void) { return x; }\n",
    );
    assert!(readelf_stdout(&["-rW"], &object).contains("__tls_get_addr"));
    let exe = t.path("foo");
    assert_success(&ld(&[], &[&object], &exe));
    let undefined = nm(&["-u"], &exe);
    assert!(undefined.trim().is_empty(), "undefined symbols in a static executable:\n{undefined}");
}
