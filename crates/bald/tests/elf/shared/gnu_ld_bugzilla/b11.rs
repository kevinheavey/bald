//! Batch b11: GNU ld PRs 12001-12451.

use super::*;

/// The address and contents of section `name` in the ELF file `path` (any
/// class and byte order).
fn b11_section(path: &Path, name: &str) -> (u64, Vec<u8>) {
    let data = std::fs::read(path).unwrap();
    let is64 = data[4] == 2;
    let little = data[5] == 1;
    let read = |offset: u64, size: usize| -> u64 {
        let bytes = &data[offset as usize..offset as usize + size];
        let mut value = 0u64;
        for i in 0..size {
            let byte = if little { bytes[size - 1 - i] } else { bytes[i] };
            value = (value << 8) | u64::from(byte);
        }
        value
    };
    let (shoff, shentsize, shnum, shstrndx) = if is64 {
        (read(0x28, 8), read(0x3a, 2), read(0x3c, 2), read(0x3e, 2))
    } else {
        (read(0x20, 4), read(0x2e, 2), read(0x30, 2), read(0x32, 2))
    };
    // (name offset, address, file offset, size)
    let header = |index: u64| -> (u64, u64, u64, u64) {
        let base = shoff + index * shentsize;
        if is64 {
            (read(base, 4), read(base + 0x10, 8), read(base + 0x18, 8), read(base + 0x20, 8))
        } else {
            (read(base, 4), read(base + 0x0c, 4), read(base + 0x10, 4), read(base + 0x14, 4))
        }
    };
    let strtab = header(shstrndx).2 as usize;
    for index in 0..shnum {
        let (name_offset, address, offset, size) = header(index);
        let start = strtab + name_offset as usize;
        let end = start + data[start..].iter().position(|&byte| byte == 0).unwrap();
        if &data[start..end] == name.as_bytes() {
            return (address, data[offset as usize..(offset + size) as usize].to_vec());
        }
    }
    panic!("no section {name} in {}", path.display());
}

/// The value of symbol `name` as `nm` prints it.
#[track_caller]
fn b11_sym(file: &Path, name: &str) -> u64 {
    let symbols = nm(&[], file);
    let line = symbols
        .lines()
        .find(|line| line.split_whitespace().nth(2) == Some(name))
        .unwrap_or_else(|| panic!("no {name} in\n{symbols}"));
    u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
}

/// `ar cr <archive> <members>`.
fn b11_archive(t: &TestDir, name: &str, members: &[&Path]) -> PathBuf {
    let archive = t.path(name);
    checked(Command::new("ar").arg("cr").arg(&archive).args(members));
    archive
}

/// `gcc <args> <inputs> -o <out>` linking through Bald.
fn b11_gcc(t: &TestDir, args: &[&str], inputs: &[&Path], out: &Path) -> Output {
    link_with(driver(t, "gcc"), args, inputs, out)
}

/// Does `gcc -m32` link a program (32-bit C library present)?
fn b11_have_m32(t: &TestDir) -> bool {
    let probe = t.path("probe32.c");
    std::fs::write(&probe, "int main (void) { return 0; }\n").unwrap();
    if !b11_gcc(t, &["-m32"], &[&probe], &t.path("probe32")).status.success() {
        eprintln!("skipping: no i386 C library");
        return false;
    }
    true
}

/// PR ld/12001: an archive member was extracted for a symbol that
/// `--defsym` had already defined, and `--defsym` did not count as defined
/// for `DEFINED()` in the script.
/// Checks `--defsym=f=4 -lf` keeps `f` at 4 without pulling the member, and
/// that `_START = DEFINED(_START) ? _START : 0x900` keeps the `--defsym`
/// value.
#[test]
fn pr_12001_defsym_definition_stops_archive_extraction() {
    if !elf_x86_64_host() || !have(&["gcc", "ar"]) {
        return;
    }
    let t = TestDir::new();
    let f = cc(&t, "gcc", &[], "f.c", "int f_marker = 1;\nvoid f (void) {}\n");
    let lib = b11_archive(&t, "libf.a", &[&f]);
    let main =
        cc(&t, "gcc", &[], "main.c", "extern void f (void);\nvoid (*p) (void) = f;\nint main (void) { return 0; }\n");
    let exe = t.path("a.out");
    assert_success(&b11_gcc(&t, &["-Wl,--defsym=f=4"], &[&main, &lib], &exe));
    let symbols = nm(&[], &exe);
    assert!(symbols.lines().any(|line| line.ends_with(" A f")), "{symbols}");
    assert_eq!(b11_sym(&exe, "f"), 4);
    assert!(!symbols.contains("f_marker"), "archive member was extracted:\n{symbols}");

    let text = gas(&t, "as", &[], "text.s", "\t.text\n\t.global text\ntext:\n\t.long 0\n");
    write(
        &t,
        "default.t",
        "_START = DEFINED(_START) ? _START : 0x900;\nSECTIONS\n{\n  . = _START;\n  .text : {*(.text)}\n  \
         .data : {*(.data)}\n  .bss : {*(.bss)}\n  /DISCARD/ : {*(*)}\n}\n",
    );
    let out = t.path("script.out");
    assert_success(&ld(&["-T", t.path("default.t").to_str().unwrap(), "--defsym", "_START=0x800"], &[&text], &out));
    assert_eq!(b11_sym(&out, "_START"), 0x800);
}

/// PR ld/12066: `. = (0x6803 - code16_start)` inside an output section placed
/// at `code16_start` (SeaBIOS' generated scripts) was evaluated as an
/// absolute address, giving "cannot move location counter backwards".
/// Checks the assignments are section-relative and place each input section
/// at the intended address.
#[test]
fn pr_12066_absolute_dot_assignments_inside_output_section_are_relative() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--32"],
        "code16.s",
        "\t.section .text.a,\"ax\",@progbits\n\t.globl entry_a\nentry_a: .byte 0x90\n\
         \t.section .text.b,\"ax\",@progbits\n\t.globl entry_b\nentry_b: .byte 0x90\n\
         \t.section .fixedaddr.0xfff0,\"ax\",@progbits\n\t.globl fixed\nfixed: .byte 0xc3\n",
    );
    write(
        &t,
        "rom16.lds",
        "SECTIONS\n{\n    code16_start = 0x67f0 ;\n    .text16 code16_start : {\n\
         . = ( 0x67f0 - code16_start ) ;\n*(.text.a)\n\
         . = ( 0x6803 - code16_start ) ;\n*(.text.b)\n\
         . = ( 0xfff0 - code16_start ) ;\n*(.fixedaddr.0xfff0)\n    }\n\
         /DISCARD/ : { *(.text*) *(.data*) *(.bss*) *(.note*) }\n}\n",
    );
    let out = t.path("rom16");
    let script = t.path("rom16.lds");
    assert_success(&ld(&["-m", "elf_i386", "-T", script.to_str().unwrap()], &[&object], &out));
    assert_eq!(b11_sym(&out, "entry_a"), 0x67f0);
    assert_eq!(b11_sym(&out, "entry_b"), 0x6803);
    assert_eq!(b11_sym(&out, "fixed"), 0xfff0);
}

/// PR ld/12131: on ARM, `.word _GLOBAL_OFFSET_TABLE_-(here+8)` and the same
/// expression through `movw`/`movt` gave different values when `.got` was
/// not at the start of its output section.
/// Checks both resolve to `_GLOBAL_OFFSET_TABLE_ - (here + 8)` with 1000
/// bytes of `.jcr` ahead of the GOT.
#[test]
fn pr_12131_arm_got_relative_word_and_movw_movt_agree() {
    if !have(&["arm-linux-gnueabihf-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "gottest.s",
        "\t.text\n\t.global _start\n_start:\n\
         \tmovw r0, :lower16:_GLOBAL_OFFSET_TABLE_-(here+8)\n\
         \tmovt r0, :upper16:_GLOBAL_OFFSET_TABLE_-(here+8)\n\
         \tldr r1, littab\nhere:\nlittab:\n\t.word _GLOBAL_OFFSET_TABLE_-(here+8)\n\
         \t.section .jcr, \"aw\"\n\t.space 1000\n",
    );
    write(
        &t,
        "gottest.ld",
        "ENTRY(_start)\nSECTIONS\n{\n .text : { *(.text) }\n .data : ALIGN (8)\n {\n    KEEP (*(.jcr))\n\
             *(.got.plt) *(.got)\n    *(.data)\n }\n}\n",
    );
    let out = t.path("gottest");
    let script = t.path("gottest.ld");
    assert_success(&ld(&["-T", script.to_str().unwrap()], &[&object], &out));
    let expected = b11_sym(&out, "_GLOBAL_OFFSET_TABLE_").wrapping_sub(b11_sym(&out, "here") + 8) & 0xffff_ffff;
    let (_, text) = b11_section(&out, ".text");
    let word = |index: usize| u32::from_le_bytes(text[index * 4..index * 4 + 4].try_into().unwrap());
    let imm16 = |insn: u32| ((insn >> 4) & 0xf000) | (insn & 0xfff);
    let movw_movt = (imm16(word(1)) << 16) | imm16(word(0));
    assert_eq!(u64::from(word(3)), expected, ".word value");
    assert_eq!(u64::from(movw_movt), expected, "movw/movt value");
}

/// PR ld/12246: IR-only common symbols from the linker plugin got a 16-byte
/// alignment, so i386 LTO links warned "alignment 4 of symbol ... is smaller
/// than 16 in ....ironly".
/// Checks `-m32` LTO links of common arrays, with and without a regular
/// object defining the same commons, give no alignment warning and run.
#[test]
fn pr_12246_lto_common_symbols_give_no_alignment_warning() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    if !b11_have_m32(&t) {
        return;
    }
    let a_source = "int dconst0[6];\nint dconst1[6];\n";
    let b_source = "extern int dconst0[6];\nint dconst1[6];\n\
                    int main (void) { dconst0[1] = 3; dconst1[2] = 4; return dconst0[1] + dconst1[2] - 7; }\n";
    let a_ir = cc(&t, "gcc", &["-m32", "-O2", "-fcommon", "-flto"], "a_ir.c", a_source);
    let a_regular = cc(&t, "gcc", &["-m32", "-O2", "-fcommon"], "a_regular.c", a_source);
    let b_ir = cc(&t, "gcc", &["-m32", "-O2", "-fcommon", "-flto"], "b_ir.c", b_source);
    for (name, inputs) in [("all_ir", [&a_ir, &b_ir]), ("mixed", [&a_regular, &b_ir]), ("mixed2", [&b_ir, &a_regular])]
    {
        let exe = t.path(name);
        let out = b11_gcc(&t, &["-m32", "-O2", "-flto"], &[inputs[0], inputs[1]], &exe);
        assert_success(&out);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!stderr.contains("alignment"), "{name}: {stderr}");
        assert_eq!(run(&exe).status.code(), Some(0), "{name}");
    }
}

/// PR ld/12247: a `-plugin` that could not be loaded (a 32-bit plugin in a
/// 64-bit linker) only gave "bad -plugin option".
/// Checks loading a non-ELF file and, when possible, a 32-bit library as the
/// plugin fails cleanly with a diagnostic naming the plugin.
#[test]
fn pr_12247_unloadable_plugin_is_named_in_the_diagnostic() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(&t, "gcc", &["-flto"], "m.c", "int main (void) { return 0; }\n");
    write(&t, "textplug.so", "not a shared library\n");
    let mut plugins = vec![t.path("textplug.so")];
    let lib32 = t.path("plug32.so");
    let source = t.path("e.c");
    std::fs::write(&source, "int x;\n").unwrap();
    let built = Command::new("gcc").args(["-m32", "-shared"]).arg(&source).arg("-o").arg(&lib32).output().unwrap();
    if built.status.success() {
        plugins.push(lib32);
    } else {
        eprintln!("skipping the 32-bit plugin: gcc -m32 -shared failed");
    }
    for plugin in plugins {
        let stderr = rejected(&ld(&["-plugin", plugin.to_str().unwrap()], &[&object], &t.path("out")));
        let name = plugin.file_name().unwrap().to_str().unwrap();
        assert!(stderr.contains(name) && stderr.contains("plugin"), "{stderr}");
        assert!(!stderr.contains("bad -plugin option"), "{stderr}");
    }
}

/// PR ld/12253: `.eh_frame_hdr`'s search table was not sorted when FDEs used
/// different pointer encodings (datarel and pcrel on i386), breaking the
/// unwinder's binary search.
/// Checks a link mixing an absptr-encoded FDE with pcrel ones, where code
/// order differs from `.eh_frame` order, gets a sorted table covering every
/// function.
#[test]
fn pr_12253_eh_frame_hdr_sorted_with_mixed_fde_encodings() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let absptr = gas(
        &t,
        "as",
        &[],
        "absptr.s",
        "\t.section .text.a,\"ax\",@progbits\n\t.globl fa\nfa:\tret\n\
         \t.section .eh_frame,\"a\",@progbits\n.Lcie:\n\t.long .Lcie_end-.Lcie_start\n.Lcie_start:\n\
         \t.long 0\n\t.byte 1\n\t.string \"zR\"\n\t.uleb128 1\n\t.sleb128 -8\n\t.uleb128 16\n\t.uleb128 1\n\
         \t.byte 0x00\n\t.byte 0x0c,7,8\n\t.byte 0x90,1\n\t.balign 8\n.Lcie_end:\n\
         \t.long .Lfde_end-.Lfde_start\n.Lfde_start:\n\t.long .Lfde_start-.Lcie\n\t.quad fa\n\t.quad 1\n\
         \t.uleb128 0\n\t.balign 8\n.Lfde_end:\n",
    );
    let pcrel = gas(
        &t,
        "as",
        &[],
        "pcrel.s",
        "\t.section .text.unlikely,\"ax\",@progbits\n\t.globl fb\nfb:\t.cfi_startproc\n\tret\n\t.cfi_endproc\n\
         \t.text\n\t.globl _start\n_start:\t.cfi_startproc\n\tcall fb\n\tcall fa\n\tmov $60,%eax\n\
         \txor %edi,%edi\n\tsyscall\n\t.cfi_endproc\n",
    );
    let exe = t.path("t");
    assert_success(&ld(&["--eh-frame-hdr"], &[&absptr, &pcrel], &exe));
    assert_eq!(run(&exe).status.code(), Some(0));
    let (hdr_address, hdr) = b11_section(&exe, ".eh_frame_hdr");
    assert_eq!((hdr[0], hdr[2], hdr[3]), (1, 0x03, 0x3b), "{hdr:x?}");
    let word = |offset: usize| i32::from_le_bytes(hdr[offset..offset + 4].try_into().unwrap());
    let count = word(8) as usize;
    let table: Vec<u64> = (0..count).map(|i| hdr_address.wrapping_add_signed(i64::from(word(12 + 8 * i)))).collect();
    let mut functions = vec![b11_sym(&exe, "fa"), b11_sym(&exe, "fb"), b11_sym(&exe, "_start")];
    functions.sort_unstable();
    assert_eq!(table, functions, "search table must list every FDE in address order");
}

/// PR ld/12277: with LTO, a hidden `__const__` function whose only call was
/// optimized away was still reported as "hidden symbol `bar' isn't defined"
/// and the link failed with "Nonrepresentable section on output".
/// Checks hidden, protected and internal variants link and run.
#[test]
fn pr_12277_lto_removed_reference_to_hidden_undefined_symbol() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let main = cc(
        &t,
        "gcc",
        &[],
        "main.c",
        "void foo (char);\nvoid baz (int i) { }\nint main (void) { foo (42); return 0; }\n",
    );
    for visibility in ["hidden", "protected", "internal"] {
        let source = format!(
            "extern int bar (void) __attribute__ ((__visibility__ (\"{visibility}\"), __const__));\n\
             extern void baz (int);\n\
             void foo (char c) {{ int i; if (bar ()) i = c; else i = c; baz (i); }}\n"
        );
        let foo = cc(&t, "gcc", &["-O1", "-flto"], &format!("foo_{visibility}.c"), &source);
        let exe = t.path(&format!("prog_{visibility}"));
        assert_success(&b11_gcc(&t, &["-O1", "-flto"], &[&foo, &main], &exe));
        assert_eq!(run(&exe).status.code(), Some(0), "{visibility}");
    }
}

/// PR ld/12289: when an LTO link failed, the plugin's cleanup hook did not
/// run and its temporary files were left in the temporary directory.
/// Checks failing LTO links (duplicate `main`, undefined reference after
/// code generation) leave `TMPDIR` empty.
#[test]
fn pr_12289_failed_lto_link_leaves_no_temporary_files() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let one = cc(&t, "gcc", &["-flto"], "1.c", "int main (void) { return 0; }\n");
    let two = cc(&t, "gcc", &["-flto"], "2.c", "int main;\n");
    let three = cc(&t, "gcc", &["-flto"], "3.c", "extern int nosuch (void);\nint main (void) { return nosuch (); }\n");
    for (name, inputs) in [("dup", vec![one.as_path(), two.as_path()]), ("undef", vec![three.as_path()])] {
        let tmp = t.path(&format!("tmp_{name}"));
        std::fs::create_dir(&tmp).unwrap();
        let mut command = driver(&t, "gcc");
        command.env("TMPDIR", &tmp);
        rejected(&link_with(command, &["-flto", "-fuse-linker-plugin"], &inputs, &t.path(name)));
        let left: Vec<_> = std::fs::read_dir(&tmp).unwrap().map(|entry| entry.unwrap().file_name()).collect();
        assert!(left.is_empty(), "{name}: temporary files left behind: {left:?}");
    }
}

/// PR ld/12291: `ld -r` of an LTO object and a regular object, then an LTO
/// link of the result, lost the regular code: "undefined reference to
/// `foo'".
/// Checks Bald's `ld -r` output links with `-flto` and runs.
#[test]
fn pr_12291_relocatable_link_of_ir_main_and_regular_foo() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let main =
        cc(&t, "gcc", &["-O", "-flto"], "main.c", "extern int foo (void);\nint main (void) { return foo (); }\n");
    let foo = cc(&t, "gcc", &["-O"], "foo.c", "int foo (void) { return 9; }\n");
    let partial = t.path("prog.o");
    assert_success(&ld(&["-r"], &[&main, &foo], &partial));
    let exe = t.path("prog");
    assert_success(&b11_gcc(&t, &["-flto", "-fuse-linker-plugin"], &[&partial], &exe));
    assert_eq!(run(&exe).status.code(), Some(9));
}

/// PR ld/12293: LTO did not work when every IR object came from a static
/// archive; `main` was compiled from the regular code.
/// Checks an archive holding IR `main`/`foo` and a regular `bar` links with
/// `-flto` and both functions run.
#[test]
fn pr_12293_lto_with_all_ir_objects_in_an_archive() {
    if !elf_x86_64_host() || !have(&["gcc", "ar"]) {
        return;
    }
    let t = TestDir::new();
    let print = |name: &str| {
        format!(
            "extern int printf (const char *, ...);\n\
             void {name} (void) {{ printf (\"Hello from %s!\\n\", __FUNCTION__); }}\n"
        )
    };
    let main = cc(
        &t,
        "gcc",
        &["-O", "-flto"],
        "main.c",
        "extern void foo (void);\nextern void bar (void);\nint main (void) { foo (); bar (); return 0; }\n",
    );
    let foo = cc(&t, "gcc", &["-O", "-flto"], "foo.c", &print("foo"));
    let bar = cc(&t, "gcc", &["-O"], "bar.c", &print("bar"));
    let archive = b11_archive(&t, "prog.a", &[&main, &foo, &bar]);
    let exe = t.path("prog");
    assert_success(&b11_gcc(&t, &["-O", "-flto", "-fuse-linker-plugin"], &[&archive], &exe));
    let result = run(&exe);
    assert_eq!(String::from_utf8_lossy(&result.stdout), "Hello from foo!\nHello from bar!\n");
}

/// PR ld/12295: an IR `main` pulled in with `--whole-archive` was reported as
/// a multiple definition of `main` and an undefined reference to `foo`.
/// Checks the link succeeds and the program returns `foo`'s value.
#[test]
fn pr_12295_lto_whole_archive_member_with_main() {
    if !elf_x86_64_host() || !have(&["gcc", "ar"]) {
        return;
    }
    let t = TestDir::new();
    let foo = cc(&t, "gcc", &["-O", "-flto"], "foo.c", "int foo (void) { return 7; }\n");
    let main =
        cc(&t, "gcc", &["-O", "-flto"], "main.c", "extern int foo (void);\nint main (void) { return foo (); }\n");
    let archive = b11_archive(&t, "main.a", &[&main]);
    let exe = t.path("prog");
    let archive = archive.to_str().unwrap();
    let args = ["-O", "-flto", "-Wl,--whole-archive", archive, "-Wl,--no-whole-archive"];
    assert_success(&b11_gcc(&t, &args, &[&foo], &exe));
    assert_eq!(run(&exe).status.code(), Some(7));
}

/// PR ld/12314: an IR archive member was not extracted for a reference that
/// only appears after the archive on the command line, yet the link
/// succeeded by silently using non-IR code; it must be an undefined
/// reference, as without LTO.
/// Checks `main.o -lbar foo.o` (slim LTO objects) fails naming `bar`.
#[test]
fn pr_12314_ir_archive_before_its_only_reference_stays_unused() {
    if !elf_x86_64_host() || !have(&["gcc", "ar"]) {
        return;
    }
    let t = TestDir::new();
    let flags = ["-O", "-flto", "-fno-fat-lto-objects"];
    let main = cc(&t, "gcc", &flags, "main.c", "extern int foo (void);\nint main (void) { return foo (); }\n");
    let foo = cc(&t, "gcc", &flags, "foo.c", "extern int bar (void);\nint foo (void) { return bar (); }\n");
    let bar = cc(&t, "gcc", &flags, "bar.c", "int bar (void) { return 0; }\n");
    b11_archive(&t, "libbar.a", &[&bar]);
    let mut command = driver(&t, "gcc");
    command.args(["-O", "-flto", "-L."]).arg(&main).arg("-lbar").arg(&foo);
    let stderr = rejected(&command.arg("-o").arg(t.path("prog")).output().unwrap());
    assert!(stderr.contains("bar"), "{stderr}");
}

/// PR ld/12319: an IR archive linked with `--whole-archive` (defining a
/// common variable too) left "undefined reference to `bar'" after LTO.
/// Checks the link succeeds and the program returns the stored value.
#[test]
fn pr_12319_lto_whole_archive_with_common_variable() {
    if !elf_x86_64_host() || !have(&["gcc", "ar"]) {
        return;
    }
    let t = TestDir::new();
    let bar = cc(&t, "gcc", &["-flto", "-fcommon"], "bar.c", "int i;\nint bar (void) { return 5; }\n");
    let archive = b11_archive(&t, "libbar.a", &[&bar]);
    let main = cc(
        &t,
        "gcc",
        &["-flto"],
        "main.c",
        "extern void foo (void);\nextern int i;\nint main (void) { foo (); return i; }\n",
    );
    let foo =
        cc(&t, "gcc", &["-flto"], "foo.c", "extern int bar (void);\nextern int i;\nvoid foo (void) { i = bar (); }\n");
    let exe = t.path("prog");
    let archive = archive.to_str().unwrap();
    let main = main.to_str().unwrap();
    let args = ["-flto", main, "-Wl,--whole-archive", archive, "-Wl,--no-whole-archive"];
    assert_success(&b11_gcc(&t, &args, &[&foo], &exe));
    assert_eq!(run(&exe).status.code(), Some(5));
}

/// PR ld/12323 (OBSOLETE): a TLS variable defined in an IR object was
/// reported as "TLS reference ... mismatches non-TLS definition in
/// ....ironly" (plugin symbols carry no type).
/// Checks an IR TLS definition used by regular and IR objects links in
/// several orders and reads the value.
#[test]
fn pr_12323_lto_tls_definition_used_by_regular_object() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let foo = cc(&t, "gcc", &["-O2", "-flto"], "foo.c", "__thread int foo = 7;\n");
    let bar = cc(&t, "gcc", &["-O2"], "bar.c", "extern __thread int foo;\nint bar (void) { return foo; }\n");
    let main = cc(
        &t,
        "gcc",
        &["-O2", "-flto"],
        "main.c",
        "extern int bar (void);\nextern __thread int foo;\nint main (void) { return bar () + foo; }\n",
    );
    for (name, inputs) in [("p1", [&main, &foo, &bar]), ("p2", [&bar, &main, &foo]), ("p3", [&main, &bar, &foo])] {
        let exe = t.path(name);
        assert_success(&b11_gcc(&t, &["-O2", "-flto"], &[inputs[0], inputs[1], inputs[2]], &exe));
        assert_eq!(run(&exe).status.code(), Some(14), "{name}");
    }
}

/// Build the PR 12339 ARM program: `main` calls `func` and `other` from a
/// shared library whose `.gnu.warning.func` section marks `func`. Returns
/// the executable and the link's stderr, or `None` when tools are missing.
fn b11_arm_warning_program(t: &TestDir) -> Option<(PathBuf, String)> {
    if !have(&["arm-linux-gnueabihf-gcc", "qemu-arm-static"]) {
        return None;
    }
    let gcc = "arm-linux-gnueabihf-gcc";
    let lib = cc(
        t,
        gcc,
        &["-fPIC"],
        "lib.c",
        "int func (int x) { return x + 1; }\nint other (int x) { return x * 2; }\n\
         __asm__ (\".section .gnu.warning.func\\n\\t.string \\\"func is deprecated\\\"\\n\\t.previous\");\n",
    );
    let main = cc(
        t,
        gcc,
        &[],
        "main.c",
        "#include <stdio.h>\nint func (int);\nint other (int);\n\
         int main (void) { printf (\"%d %d\\n\", other (20), func (41)); return 0; }\n",
    );
    let so = t.path("libw.so");
    assert_success(&link_with(driver(t, gcc), &["-shared"], &[&lib], &so));
    let exe = t.path("m");
    let out = link_with(driver(t, gcc), &[], &[&main, &so], &exe);
    assert_success(&out);
    Some((exe, String::from_utf8_lossy(&out.stderr).into_owned()))
}

/// PR ld/12339: on ARM, a PLT call to a function that is also a warning
/// symbol got a corrupt `.rel.plt` entry (the warning hash entry was used
/// instead of the real one), so the program crashed.
/// Checks the program calling `func` and `other` through the PLT prints the
/// right values under qemu and has a JUMP_SLOT for `func`.
#[test]
fn pr_12339_arm_plt_call_to_warning_symbol_runs() {
    let t = TestDir::new();
    let Some((exe, _)) = b11_arm_warning_program(&t) else { return };
    let relocs = readelf_ok(&["-rW"], &exe);
    assert!(relocs.lines().any(|line| line.contains("R_ARM_JUMP_SLOT") && line.contains(" func")), "{relocs}");
    let result = Command::new("qemu-arm-static")
        .args(["-L", "/usr/arm-linux-gnueabihf", "-E"])
        .arg(format!("LD_LIBRARY_PATH={}", t.dir.path().display()))
        .arg(&exe)
        .output()
        .unwrap();
    assert_eq!(String::from_utf8_lossy(&result.stdout), "40 42\n", "{result:?}");
}

/// PR ld/12356: `defined = addr1;` in a script, with `defined` also defined
/// by an object, became a hard "multiple definition of `defined'" error
/// (the Linux kernel failed to link).
/// Checks the link succeeds and the script's value wins (upstream
/// ld-scripts/defined5).
#[test]
fn pr_12356_script_assignment_overrides_object_definition() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object =
        gas(&t, "as", &[], "defined5.s", "\t.globl\tdefined\n\t.data\n\t.byte 0\n\t.text\n\t.byte 0\ndefined:\n");
    write(
        &t,
        "defined5.t",
        "defined = addr1;\nSECTIONS {\n\t.text : { *(.text .pr) }\n\t. = ALIGN (0x1000);\n\
         \t.data : { *(.data .rw) }\n\taddr1  = ADDR (.data);\n}\n",
    );
    let out = t.path("defined5");
    let script = t.path("defined5.t");
    let stderr = no_crash(&ld(&["-T", script.to_str().unwrap(), "--no-error-rwx-segments"], &[&object], &out));
    assert!(out.exists(), "{stderr}");
    let (data, _) = b11_section(&out, ".data");
    assert_eq!(b11_sym(&out, "addr1"), data);
    assert_eq!(b11_sym(&out, "defined"), data);
}

/// PR ld/12364: an LTO program referring to the linker-defined `_etext`
/// crashed the linker in the plugin's `get_symbols`.
/// Checks the link succeeds, defines `_etext`, and the program runs.
#[test]
fn pr_12364_lto_reference_to_linker_defined_etext() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(&t, "gcc", &["-flto"], "1.c", "extern char _etext[];\nint main (void) { return _etext[0]; }\n");
    let exe = t.path("prog");
    assert_success(&b11_gcc(&t, &["-flto", "-fuse-linker-plugin"], &[&object], &exe));
    b11_sym(&exe, "_etext");
    assert!(run(&exe).status.code().is_some());
}

/// PR ld/12365: undefined references in the plugin's generated objects were
/// silently ignored, producing a program that called address 0.
/// Checks a call hidden from the IR symbol table in inline asm is reported
/// as an undefined reference after code generation.
#[test]
fn pr_12365_undefined_reference_from_lto_output_is_reported() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &["-O2", "-flto"],
        "m.c",
        "int main (void) { __asm__ volatile (\"call nosuch_fn\"); return 0; }\n",
    );
    let stderr = rejected(&b11_gcc(&t, &["-O2", "-flto"], &[&object], &t.path("m")));
    assert!(stderr.contains("nosuch_fn"), "{stderr}");
}

/// PR ld/12366: on x86-64, a data pointer to a hidden IFUNC defined in a
/// later object of a `-shared` link hit an internal error in
/// `elf_x86_64_relocate_section`.
/// Checks the library links with an IRELATIVE relocation and the pointer
/// calls the resolved function.
#[test]
fn pr_12366_shared_pointer_to_hidden_ifunc_in_later_object() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let foo = cc(
        &t,
        "gcc",
        &["-fPIC"],
        "foo.c",
        "extern void foo (void);\nvoid (*f) (void) = &foo;\nint run (void) { f (); return 0; }\n",
    );
    let bar = cc(
        &t,
        "gcc",
        &["-fPIC"],
        "bar.c",
        "#include <stdio.h>\nvoid doit (void) { printf (\"Hello, world!\\n\"); }\n\
         void (*get_foo (void)) (void) { return &doit; }\n\
         void __attribute__ ((ifunc (\"get_foo\"), visibility (\"hidden\"))) foo (void);\n",
    );
    let lib = t.path("libx.so");
    assert_success(&ld(&["-shared"], &[&foo, &bar], &lib));
    let relocs = readelf_ok(&["-rW"], &lib);
    assert!(relocs.contains("R_X86_64_IRELATIVE"), "{relocs}");
    let main = cc(&t, "gcc", &[], "m.c", "int run (void);\nint main (void) { return run (); }\n");
    let exe = t.path("m");
    assert_success(&b11_gcc(&t, &[], &[&main, &lib], &exe));
    let result = run_with_library_path(&exe, t.dir.path());
    assert_eq!(String::from_utf8_lossy(&result.stdout), "Hello, world!\n", "{result:?}");
}

/// PR ld/12369: symbols the plugin resolved as PREVAILING_DEF_IRONLY and LTO
/// then optimized out still appeared in the output's symbol table.
/// Checks a C++ LTO program whose class is optimized away has no symbols of
/// that class (upstream "LTO 9 symbol").
#[test]
fn pr_12369_lto_optimized_out_ir_symbols_are_not_in_symtab() {
    if !elf_x86_64_host() || !have(&["g++"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "g++",
        &["-O2", "-flto"],
        "lto-9.cc",
        "struct Foooo {\n  virtual ~Foooo () { }\n};\nint main (void)\n{\n  Foooo t;\n  return 0;\n}\n",
    );
    let exe = t.path("lto-9");
    assert_success(&link_with(driver(&t, "g++"), &["-O2", "-flto"], &[&object], &exe));
    let symbols = nm(&["-C"], &exe);
    assert!(!symbols.contains("Foooo"), "{symbols}");
    assert_eq!(run(&exe).status.code(), Some(0));
}

/// PR ld/12380: a failed linker script `ASSERT` printed its message twice.
/// Checks a failing top-level `ASSERT` and one inside an output section are
/// each reported exactly once.
#[test]
fn pr_12380_failed_script_assert_is_reported_once() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "x.s", "\t.text\n\tnop\n");
    write(&t, "top.lds", "ASSERT(2 * 2 == 5, \"violation of the fundamental laws\");\n");
    write(&t, "inner.lds", "SECTIONS { .text : { *(.text) ASSERT(. == 99, \"dot is not 99\"); } }\n");
    for (script, message) in [("top.lds", "violation of the fundamental laws"), ("inner.lds", "dot is not 99")] {
        let path = t.path(script);
        let stderr = rejected(&ld(&["-T", path.to_str().unwrap()], &[&object], &t.path("x")));
        assert_eq!(stderr.matches(message).count(), 1, "{script}: {stderr}");
    }
}

/// PR ld/12430: `ld -r` of a regular `main` and an LTO `foo`, then an LTO
/// link of the result, gave "undefined reference to `main'" or `foo'.
/// Checks Bald's `ld -r` output links with `-flto` and runs.
#[test]
fn pr_12430_relocatable_link_of_regular_main_and_ir_foo() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let main = cc(&t, "gcc", &[], "main.c", "extern int foo (void);\nint main (void) { return foo (); }\n");
    let foo = cc(&t, "gcc", &["-flto"], "foo.c", "int foo (void) { return 9; }\n");
    let partial = t.path("prog.o");
    assert_success(&ld(&["-r"], &[&main, &foo], &partial));
    let exe = t.path("prog");
    assert_success(&b11_gcc(&t, &["-flto", "-fuse-linker-plugin"], &[&partial], &exe));
    assert_eq!(run(&exe).status.code(), Some(9));
}

/// PR ld/12439: an LTO link of `main.o libfoo.a bar.o` (regular `foo` in the
/// archive between IR objects) failed with an undefined reference, and
/// `--cref` then reported symbols "missing from main hash table".
/// Checks the link runs and `--cref` lists `foo` from the archive member.
#[test]
fn pr_12439_regular_archive_between_ir_objects() {
    if !elf_x86_64_host() || !have(&["gcc", "ar"]) {
        return;
    }
    let t = TestDir::new();
    let main = cc(
        &t,
        "gcc",
        &["-flto"],
        "main.c",
        "extern int foo (void);\nextern int bar (void);\nint main (void) { return foo () + bar (); }\n",
    );
    let foo = cc(&t, "gcc", &[], "foo.c", "int foo (void) { return 2; }\n");
    let bar = cc(&t, "gcc", &["-flto"], "bar.c", "int bar (void) { return 3; }\n");
    let archive = b11_archive(&t, "libfoo.a", &[&foo]);
    let exe = t.path("prog");
    let out = b11_gcc(&t, &["-flto", "-Wl,--cref"], &[&main, &archive, &bar], &exe);
    assert_success(&out);
    assert_eq!(run(&exe).status.code(), Some(5));
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!stderr.contains("missing from main hash table"), "{stderr}");
    assert!(stdout.lines().any(|line| line.starts_with("foo ") && line.contains("libfoo.a(foo.o)")), "{stdout}");
}

/// PR ld/12451: `--build-id` hashed only the ELF, program and section
/// headers, not section contents, so different programs got the same ID.
/// Checks outputs differing only in `.data` contents, or only in a symbol
/// name, get different IDs (sha1 and md5), and identical links the same ID.
#[test]
fn pr_12451_build_id_covers_section_contents() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let build_id = |object: &Path, style: &str, name: &str| -> String {
        let out = t.path(name);
        assert_success(&ld(&[format!("--build-id={style}").as_str()], &[object], &out));
        let notes = readelf_ok(&["-n"], &out);
        let line = notes.lines().find(|line| line.contains("Build ID:")).unwrap_or_else(|| panic!("{notes}"));
        line.split_whitespace().last().unwrap().to_owned()
    };
    let program = |name: &str, data: u32| {
        gas(
            &t,
            "as",
            &[],
            &format!("{name}_{data}.s"),
            &format!(
                "\t.globl _start\n_start:\n\tcall {name}\n\tret\n\
                 \t.globl {name}\n{name}:\tret\n\t.data\n\t.long {data}\n"
            ),
        )
    };
    let data1 = program("fn1", 1);
    let data2 = program("fn1", 2);
    let renamed = program("fn9", 1);
    for style in ["sha1", "md5"] {
        let base = build_id(&data1, style, &format!("a_{style}"));
        assert_eq!(base, build_id(&data1, style, &format!("a2_{style}")), "{style}: same link, same ID");
        assert_ne!(base, build_id(&data2, style, &format!("b_{style}")), "{style}: .data differs");
        assert_ne!(base, build_id(&renamed, style, &format!("c_{style}")), "{style}: symbol name differs");
    }
}

/// PR ld/12152: SPARC64 `-gstabs` objects failed with "relocation truncated
/// to fit: R_SPARC_UA32" when code lived above 4 GiB; the 32-bit stab value
/// field cannot hold such addresses and overflow there is ignored.
/// Checks a link at `-Ttext=0x100000000` succeeds and the `.stab` values hold
/// the low 32 bits of the addresses.
#[test]
#[ignore = "Deliberate choice (GNU ld PR 12152): sparc64 .stab R_SPARC_UA32 overflow at -Ttext=0x100000000 is an error; GNU ignores .stab overflow"]
fn pr_12152_sparc64_stab_ua32_overflow_is_not_an_error() {
    if !have(&["sparc64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "sparc64-linux-gnu-as",
        &["-64"],
        "stab.s",
        "\t.stabs \"stab.c\",100,0,0,.Ltext0\n\t.text\n.Ltext0:\n\t.global _start\n_start:\n\
         \t.stabs \"_start:F1\",36,0,0,_start\n\tnop\n\t.stabn 68,0,3,.LM1\n.LM1:\n\tnop\n",
    );
    let out = t.path("stab");
    assert_success(&ld(&["-m", "elf64_sparc", "-Ttext=0x100000000"], &[&object], &out));
    assert_eq!(b11_sym(&out, "_start"), 0x1_0000_0000);
    let (_, stab) = b11_section(&out, ".stab");
    let entries: Vec<(u8, u16, u32)> = stab
        .as_chunks::<12>()
        .0
        .iter()
        .map(|entry| {
            let desc = u16::from_be_bytes([entry[6], entry[7]]);
            (entry[4], desc, u32::from_be_bytes(entry[8..12].try_into().unwrap()))
        })
        .collect();
    assert!(entries.contains(&(36, 0, 0)), "N_FUN value: {entries:?}");
    assert!(entries.contains(&(68, 3, 4)), "N_SLINE value: {entries:?}");
}

/// PR ld/12339: the same link must report the warning text of the shared
/// library's `.gnu.warning.func` section for the reference to `func`.
/// Checks the link's stderr carries "func is deprecated".
#[test]
#[ignore = "Bald has this bug (GNU ld PR 12339): .gnu.warning.SYM in a 32-bit shared library (ARM, i386) printed as empty \"warning: \""]
fn pr_12339_arm_dso_warning_symbol_text_is_reported() {
    let t = TestDir::new();
    let Some((_, stderr)) = b11_arm_warning_program(&t) else { return };
    assert!(stderr.contains("func is deprecated"), "{stderr}");
}
