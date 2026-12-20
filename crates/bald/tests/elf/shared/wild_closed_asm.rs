//! Reproducers from closed Wild linker issues (github.com/wild-linker/wild)
//! built from assembly, run against Bald to check that it does not share the
//! bug. Each test names the issue it comes from.

use super::*;
use bald_test_support_host_tools::skip_unless;

fn tool_available(tool: &str) -> bool {
    Command::new(tool).arg("--version").output().is_ok_and(|out| out.status.success())
}

/// Assemble with the system assembler (through `cc`).
fn gas(t: &TestDir, name: &str, source: &str) -> PathBuf {
    compile_with(t, "cc", &[], name, source)
}

/// Assemble with Clang's integrated assembler, which accepts some inputs GNU
/// as refuses; `None` when Clang is missing.
fn llvm_mc(t: &TestDir, name: &str, source: &str) -> Option<PathBuf> {
    tool_available("clang").then(|| compile_with(t, "clang", &[], name, source))
}

/// Bald under its GNU ld personality.
fn gnu() -> Command {
    bald_ld()
}

/// Bald under its LLD personality.
fn lld(t: &TestDir) -> Command {
    Command::new(bald_as(t.dir.path(), "ld.lld"))
}

fn link(mut command: Command, args: &[&str], inputs: &[impl AsRef<std::ffi::OsStr>], out: &Path) -> Output {
    command.arg("--no-fork").args(args).args(inputs).arg("-o").arg(out).output().unwrap()
}

/// The link failed with an ordinary diagnostic; returns stderr.
#[track_caller]
fn rejected(out: &Output) -> String {
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert!(!stderr.contains("panicked"), "{stderr}");
    stderr
}

fn objdump(args: &[&str], image: &Path) -> String {
    Command::new("objdump").args(args).arg(image).checked_stdout()
}

/// Wild #2102: an output section named with fewer than four characters in a
/// linker script panicked.
#[test]
fn wild_2102_linker_script_short_section_name() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let object = gas(&t, "short.s", ".section foo,\"a\"\n.long 0\n");
    let script = t.write("short.ld", "SECTIONS {\n    foo 0x1000 : { *(foo) }\n}\n");
    let out = t.path("out");
    assert_success(&link(gnu(), &["-nostdlib", "-T", script.to_str().unwrap()], &[&object], &out));
    let headers = readelf_ok(&["-SW"], &out);
    let line = headers.lines().find(|line| line.contains(" foo ")).unwrap_or_else(|| panic!("{headers}"));
    assert!(line.contains("0000000000001000"), "{line}");
}

/// Wild #2101: R_X86_64_8 and R_X86_64_16 accept [-128, 255] and
/// [-32768, 65535] in GNU ld and LLD; Wild rejected the unsigned upper half.
#[test]
fn wild_2101_small_absolute_relocations_accept_unsigned_values() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let Some(user) = llvm_mc(&t, "test.s", ".globl _start\n_start:\n.data\n.byte foo - 1\n.short bar - 1\n") else {
        return;
    };
    let values = gas(&t, "foo.s", ".globl foo\nfoo = 256\n.globl bar\nbar = 65536\n");
    let out = t.path("out");
    assert_success(&link(gnu(), &["--no-gc-sections"], &[&user, &values], &out));
    let data = readelf_ok(&["-x", ".data"], &out);
    assert!(data.contains("ffffff"), "{data}");
}

/// Wild #2074: an absolute 32-bit relocation to an undefined symbol in a
/// shared object must be an error, not a silent R_X86_64_64.
#[test]
fn wild_2074_absolute_32_bit_relocation_in_shared_object_is_rejected() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let object = gas(&t, "shared.s", ".data\n.long _shared\n");
    for linker in [gnu(), lld(&t)] {
        rejected(&link(linker, &["-shared", "--no-gc-sections"], &[&object], &t.path("shared.so")));
    }
}

/// Wild #2164 and #2155: the `-z noplt` general-dynamic form
/// (`call *__tls_get_addr@GOTPCREL(%rip)`) must relax to initial-exec when
/// the variable is in a shared object, and to local-exec when it is local.
#[test]
fn wild_2155_2164_tls_gd_relaxation_of_the_noplt_call_form() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let call = ".globl _start\n_start:\n.byte 0x66\nleaq tlsvar@tlsgd(%rip), %rdi\n.byte 0x66\n.byte 0x48\ncall *__tls_get_addr@GOTPCREL(%rip)\n";
    let variable = ".section .tbss,\"awT\",@nobits\n.globl tlsvar\ntlsvar:\n.long 0\n";
    let Some(user) = llvm_mc(&t, "ie.s", call) else {
        return;
    };
    let provider = gas(&t, "tlsvar.s", variable);
    let library = t.path("libtlsvar.so");
    assert_success(&link(gnu(), &["-shared"], &[&provider], &library));
    let local = gas(&t, "le.s", &format!("{call}{variable}"));
    for (inputs, name) in [(vec![&user, &library], "ie"), (vec![&local], "le")] {
        let out = t.path(name);
        assert_success(&link(gnu(), &["-nostdlib"], &inputs, &out));
        let text = objdump(&["-d", "--no-show-raw-insn"], &out);
        assert!(text.contains("mov    %fs:0x0,%rax"), "{name}:\n{text}");
        assert!(!text.contains("call"), "{name}:\n{text}");
    }
}

/// Wild #2147: a GOTPCRELX load of a hidden absolute symbol in a shared
/// object was relaxed to an immediate.
#[test]
fn wild_2147_gotpcrelx_to_absolute_symbol_in_shared_object_keeps_the_got() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let Some(object) =
        llvm_mc(&t, "test.s", "movq bar@GOTPCREL(%rip), %rax\n.data\n.global bar\n.hidden bar\nbar = 42\n")
    else {
        return;
    };
    for (linker, name) in [(gnu(), "gnu.so"), (lld(&t), "lld.so")] {
        let out = t.path(name);
        assert_success(&link(linker, &["--no-gc-sections", "-shared"], &[&object], &out));
        let text = objdump(&["-d"], &out);
        assert!(text.contains("(%rip),%rax"), "{name}:\n{text}");
        assert!(!text.contains("$0x2a"), "{name}:\n{text}");
    }
}

/// Wild #2144: R_X86_64_PC32 to a function in a shared object needs a
/// canonical PLT entry, not an error.
#[test]
fn wild_2144_pc32_to_shared_function_gets_a_canonical_plt() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let provider = gas(&t, "shared.s", ".globl zed_fn\n.type zed_fn,@function\nzed_fn:\nret\n.size zed_fn,.-zed_fn\n");
    let library = t.path("libzed.so");
    assert_success(&link(gnu(), &["-shared"], &[&provider], &library));
    let user = gas(&t, "test.s", ".globl _start\n_start:\nmov zed_fn - ., %eax\nret\n");
    for (linker, name) in [(gnu(), "gnu"), (lld(&t), "lld")] {
        assert_success(&link(linker, &["-pie", "--no-gc-sections"], &[&user, &library], &t.path(name)));
    }
}

/// Wild #2115: 8- and 16-bit relocations, absolute or PC-relative, against
/// a preemptible symbol in a shared object must be rejected.
#[test]
fn wild_2115_sub_pointer_relocations_to_preemptible_symbols_are_rejected() {
    skip_unless!(elf_x86_64_host());
    for directive in [".byte foo", ".short foo", ".byte foo - .", ".short foo - ."] {
        let t = TestDir::new();
        let Some(object) = llvm_mc(&t, "test.s", &format!(".globl foo\nfoo:\n.data\n{directive}\n")) else {
            return;
        };
        for linker in [gnu(), lld(&t)] {
            rejected(&link(linker, &["-shared"], &[&object], &t.path("test.so")));
        }
    }
}

/// Wild #2114: R_X86_64_32 and R_X86_64_PC32 against a shared-object symbol
/// in a PIE, and R_X86_64_64 to a local function from read-only data, were
/// accepted silently.
#[test]
fn wild_2114_invalid_relocations_in_pie_are_rejected() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let provider = gas(&t, "shared.s", ".globl zed\nzed:\n");
    let library = t.path("libzed.so");
    assert_success(&link(gnu(), &["-shared"], &[&provider], &library));
    for (name, data) in [("abs32", ".long zed"), ("pc32", ".long zed - .")] {
        let object = gas(&t, &format!("{name}.s"), &format!(".globl _start\n_start:\nret\n.data\n{data}\n"));
        // GNU ld 2.44 accepts the PC32 case with a copy relocation.
        let linkers = if name == "abs32" { vec![gnu(), lld(&t)] } else { vec![lld(&t)] };
        for linker in linkers {
            let stderr = rejected(&link(linker, &["-pie"], &[&object, &library], &t.path(name)));
            assert!(stderr.contains("zed"), "{stderr}");
        }
    }
    let object = gas(
        &t,
        "rodata.s",
        ".globl _start, main\n_start:\nret\nmain:\nret\n.section .rodata\n.quad _start\n.quad main\n",
    );
    let stderr = rejected(&link(lld(&t), &["-pie"], &[&object], &t.path("rodata")));
    assert!(stderr.contains("_start"), "{stderr}");
}

/// Wild #2106: a section that is writable and executable ("awx") failed to
/// map into any segment.
#[test]
fn wild_2106_writable_executable_section() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let object =
        gas(&t, "rwx.s", ".section .wtext,\"awx\"\n.globl _start\n_start:\nmov $60, %eax\nxor %edi, %edi\nsyscall\n");
    let out = t.path("out");
    assert_success(&link(gnu(), &["-nostdlib"], &[&object], &out));
    assert_eq!(run(&out).status.code(), Some(0));
}

/// Wild #1420: `call 0` (R_X86_64_PC32 to an absolute address) in a non-PIE
/// executable reported "Unsupported absolute relocation".
#[test]
fn wild_1420_call_to_absolute_address_in_executable() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let object = gas(
        &t,
        "minasm.s",
        ".text\n.globl main\n.type main,@function\nmain:\ncallq 0\nret\n.size main,.-main\n.globl _start\n.type _start,@function\n_start:\ncall main\nud2\n.size _start,.-_start\n",
    );
    let out = t.path("out");
    assert_success(&link(gnu(), &["-static"], &[&object], &out));
    let text = objdump(&["-d"], &out);
    assert!(text.contains("call   0 "), "{text}");
}

/// Wild #1144: a dynamic symbol pointing into a merged-string section was
/// "not in a loaded section".
#[test]
fn wild_1144_exported_symbol_in_merged_string_section() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let object = gas(
        &t,
        "strings.s",
        ".section .rodata.str1.1,\"aMS\",@progbits,1\n.globl s1w\n.type s1w,@object\ns1w: .asciz \"hello\"\n.size s1w,6\n.text\n.globl f\nf:\nmov s1w@GOTPCREL(%rip), %rax\nret\n",
    );
    let out = t.path("libstrings.so");
    assert_success(&link(gnu(), &["-shared", "--export-dynamic-symbol", "s1w"], &[&object], &out));
    let symbols = readelf_ok(&["--dyn-syms", "-W"], &out);
    let value = symbols
        .lines()
        .find(|line| line.ends_with(" s1w"))
        .and_then(|line| u64::from_str_radix(line.split_whitespace().nth(1)?, 16).ok())
        .unwrap_or_else(|| panic!("{symbols}"));
    let headers = readelf_ok(&["-SW"], &out);
    let rodata = headers.lines().find(|line| line.contains(" .rodata")).unwrap_or_else(|| panic!("{headers}"));
    let fields: Vec<&str> = rodata.split(']').nth(1).unwrap().split_whitespace().collect();
    let (address, offset) = (u64::from_str_radix(fields[2], 16).unwrap(), u64::from_str_radix(fields[3], 16).unwrap());
    let image = std::fs::read(&out).unwrap();
    let at = usize::try_from(value - address + offset).unwrap();
    assert_eq!(&image[at..at + 6], b"hello\0");
}

/// Wild #1119: `.note.stapsdt` (USDT probes) was dropped from the output.
#[test]
fn wild_1119_stapsdt_notes_are_kept() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let object = gas(
        &t,
        "probe.s",
        ".text\n.globl _start\n_start:\nnop\nret\n.section .note.stapsdt,\"?\",@note\n.balign 4\n.4byte 8, 29, 3\n.asciz \"stapsdt\"\n.8byte _start, 0, 0\n.asciz \"g\"\n.asciz \"p\"\n.asciz \"\"\n.balign 4\n",
    );
    let out = t.path("out");
    assert_success(&link(gnu(), &["--gc-sections", "-e", "_start"], &[&object], &out));
    let notes = readelf_ok(&["-nW"], &out);
    assert!(notes.contains("Provider: g") && notes.contains("Name: p"), "{notes}");
}

/// Wild #3125: in a `-r` link, a weak undefined reference in a later object
/// downgraded an earlier global undefined reference.
#[test]
fn wild_3125_relocatable_link_keeps_strongest_undefined_binding() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let compile = compiler(&t, "cc", &["-O0", "-fPIC"]);
    let strong = compile("strong.c", "extern int missing(void);\nint strong_read(void) { return missing(); }\n");
    let weak = compile(
        "weak.c",
        "extern __attribute__((weak)) int missing(void);\nint weak_read(void) { return missing ? missing() : 0; }\n",
    );
    for (inputs, name) in [([&strong, &weak], "strong-first.o"), ([&weak, &strong], "weak-first.o")] {
        let out = t.path(name);
        for linker in [gnu(), lld(&t)] {
            assert_success(&link(linker, &["-r"], &inputs, &out));
            let symbols = readelf_ok(&["-sW"], &out);
            let line = symbols.lines().find(|line| line.ends_with(" missing")).unwrap_or_else(|| panic!("{symbols}"));
            assert!(line.contains("GLOBAL") && line.contains("UND"), "{name}: {line}");
        }
    }
}

/// Wild #3090 and #1775: `-r --enable-linker-version` with a linker script
/// panicked; the linker identity Wild wrote to `.comment` lacked its NUL.
#[test]
fn wild_3090_1775_relocatable_link_with_linker_version() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let object = gas(&t, "comment.s", ".section .comment\n");
    t.write("plain.ld", "SECTIONS { .text : { *(.text) } }\n");
    t.write("version.ld", "SECTIONS { .text : { *(.text) } .comment : { LINKER_VERSION } }\n");
    for script in ["plain.ld", "version.ld"] {
        let out = t.path(&format!("{script}.o"));
        let script = t.path(script);
        assert_success(&link(
            gnu(),
            &["-r", "--enable-linker-version", "-T", script.to_str().unwrap()],
            &[&object],
            &out,
        ));
    }
    let out = t.path("version.ld.o");
    let headers = readelf_ok(&["-SW"], &out);
    let comment = headers.lines().find(|line| line.contains(" .comment")).unwrap_or_else(|| panic!("{headers}"));
    let fields: Vec<&str> = comment.split(']').nth(1).unwrap().split_whitespace().collect();
    let (offset, size) = (usize::from_str_radix(fields[3], 16).unwrap(), usize::from_str_radix(fields[4], 16).unwrap());
    let image = std::fs::read(&out).unwrap();
    let bytes = &image[offset..offset + size];
    assert!(size > 1 && bytes.ends_with(b"\0"), "{bytes:?}");
    assert!(String::from_utf8_lossy(bytes).contains("bald"), "{bytes:?}");
}

/// Wild #3024: a negative addend to a merged-string section symbol hung Wild.
#[test]
fn wild_3024_negative_merge_string_addend_does_not_hang() {
    skip_unless!(elf_x86_64_host() && tool_available("timeout"));
    let t = TestDir::new();
    let object = gas(
        &t,
        "trigger.s",
        ".section .text,\"ax\",@progbits\n.globl _start\n_start:\nret\n.section .rodata.str1.1,\"aMS\",@progbits,1\n.asciz \"xy\"\n.section .data.retain,\"awR\",@progbits\n.long .rodata.str1.1 - . - 4\n",
    );
    let out = Command::new("timeout")
        .arg("60")
        .arg(bald_bfd_executable())
        .args(["--no-fork", "-o"])
        .arg(t.path("out"))
        .arg(&object)
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(matches!(out.status.code(), Some(0 | 1)) && !stderr.contains("panicked"), "{:?}\n{stderr}", out.status);
}

/// Wild #3007: `-r -o x.o x.o y.o` overwrote its own input while reading it
/// and panicked.
#[test]
fn wild_3007_relocatable_output_may_overwrite_an_input() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let source: String = (0..4000).map(|i| format!("int f{i}(int x) {{ return x * {} + 1; }}\n", i + 3)).collect();
    let big = compile_with(&t, "cc", &["-O1"], "big.c", &source);
    let other = compile_with(&t, "cc", &["-O1"], "y.c", "int y(void) { return 2; }\n");
    let out = link(gnu(), &["-r"], &[&big, &other], &big);
    if !out.status.success() {
        // Refusing, as Bald does, is fine as long as the input survives.
        rejected(&out);
        assert!(readelf_ok(&["-sW"], &big).lines().any(|line| line.ends_with(" f3999")), "input damaged");
        return;
    }
    let symbols = readelf_ok(&["-sW"], &big);
    assert!(symbols.lines().any(|line| line.ends_with(" f3999")), "f3999 missing");
    assert!(symbols.lines().any(|line| line.ends_with(" y")), "y missing");
}

/// Wild #2998: a failed link left a fresh output file behind, which Make then
/// treated as up to date.
#[test]
fn wild_2998_failed_link_leaves_no_new_output() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let user = compile_with(
        &t,
        "cc",
        &["-O1", "-fno-pic"],
        "r.c",
        "extern char far_away[];\nunsigned int f(void) { return (unsigned int)(unsigned long)far_away; }\nvoid _start(void) { for (;;) ; }\n",
    );
    let far = gas(&t, "far.s", ".globl far_away\nfar_away = 0x200000000\n");
    let out = t.write("out", "old output\n");
    rejected(&link(gnu(), &["-static", "-e", "_start"], &[&user, &far], &out));
    if let Ok(bytes) = std::fs::read(&out) {
        assert!(!bytes.starts_with(b"\x7fELF"), "a failed link wrote an ELF output");
    }
}

/// Wild #2989: a relocation offset past the end of its section panicked.
#[test]
fn wild_2989_relocation_offset_outside_its_section_is_rejected() {
    skip_unless!(elf_x86_64_host());
    for (offset, ok) in [(0, true), (4096, false)] {
        let t = TestDir::new();
        let Some(object) = llvm_mc(
            &t,
            "case.s",
            &format!(
                ".section .text,\"ax\",@progbits\n.globl _start\n_start:\n.quad 0\n.reloc _start + {offset}, R_X86_64_64, target\n.section .data,\"aw\",@progbits\n.globl target\ntarget:\n.quad 1\n"
            ),
        ) else {
            return;
        };
        let out = link(gnu(), &["-static", "-e", "_start"], &[&object], &t.path("out"));
        if ok {
            assert_success(&out);
        } else {
            rejected(&out);
        }
    }
}

fn compressed_debug_input(t: &TestDir) -> (Vec<u8>, usize) {
    let plain = gas(
        t,
        "input.s",
        ".section .text,\"ax\",@progbits\n.globl _start\n_start:\nret\n.section .debug_info,\"\",@progbits\n.space 4096, 0\n",
    );
    let control = t.path("control.o");
    checked(Command::new("objcopy").arg("--compress-debug-sections=zlib").arg(&plain).arg(&control));
    assert_success(&link(gnu(), &["-r"], &[&control], &t.path("control.out")));
    let headers = readelf_ok(&["-SW"], &control);
    let line = headers.lines().find(|line| line.contains(" .debug_info ")).unwrap_or_else(|| panic!("{headers}"));
    let offset = usize::from_str_radix(line.split(']').nth(1).unwrap().split_whitespace().nth(3).unwrap(), 16).unwrap();
    (std::fs::read(&control).unwrap(), offset)
}

/// Wild #2985: a compressed section whose header claims more bytes than its
/// stream holds was silently zero-filled.
#[test]
fn wild_2985_compressed_section_size_mismatch_is_rejected() {
    skip_unless!(elf_x86_64_host() && tool_available("objcopy"));
    let t = TestDir::new();
    let (mut bytes, offset) = compressed_debug_input(&t);
    bytes[offset + 8..offset + 16].copy_from_slice(&(1u64 << 20).to_le_bytes());
    let trigger = t.write("trigger.o", bytes);
    rejected(&link(gnu(), &["-r"], &[&trigger], &t.path("trigger.out")));
}

/// GNU ld and LLD validate the compression header but skip the payload
/// when -S discards it. LLD keeps debug sections in a partial link.
#[test]
fn stripped_debug_checks_the_header_without_inflating_the_stream() {
    skip_unless!(elf_x86_64_host() && tool_available("objcopy"));
    let t = TestDir::new();
    let (mut bytes, offset) = compressed_debug_input(&t);
    let out = t.path("out");
    let mut header = bytes.clone();
    header[offset..offset + 4].copy_from_slice(&99u32.to_le_bytes());
    let bad_header = t.write("header.o", header);
    bytes[offset + 24] = 0;
    let bad_stream = t.write("stream.o", bytes);
    for is_lld in [false, true] {
        let driver = || if is_lld { lld(&t) } else { gnu() };
        rejected(&link(driver(), &["-S"], &[&bad_header], &out));
        rejected(&link(driver(), &[], &[&bad_stream], &out));
        for flag in ["--strip-debug", "-s"] {
            assert_success(&link(driver(), &[flag], &[&bad_stream], &out));
            assert!(!readelf_ok(&["-SW"], &out).contains(".debug_info"));
        }
    }
    assert_success(&link(gnu(), &["-r", "-S"], &[&bad_stream], &out));
    rejected(&link(lld(&t), &["-r", "-S"], &[&bad_stream], &out));
}

/// Wild #2918: `-r` silently deleted SHF_EXCLUDE sections and their symbols.
#[test]
fn wild_2918_relocatable_link_keeps_exclude_sections() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let object = gas(
        &t,
        "input.s",
        ".section .data.excl,\"awe\",@progbits\n.globl excl_var\n.type excl_var,@object\n.size excl_var,4\nexcl_var:\n.long 37\n",
    );
    for (linker, name) in [(gnu(), "gnu.o"), (lld(&t), "lld.o")] {
        let out = t.path(name);
        assert_success(&link(linker, &["-r"], &[&object], &out));
        assert!(readelf_ok(&["-SW"], &out).contains(".data.excl"), "{name}: section dropped");
        assert!(readelf_ok(&["-sW"], &out).lines().any(|line| line.ends_with(" excl_var")), "{name}: symbol dropped");
    }
}

/// Wild #2919: an STB_GNU_UNIQUE definition lost to a COMMON declaration.
#[test]
fn wild_2919_gnu_unique_definition_beats_common() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let unique = compile_with(
        &t,
        "g++",
        &["-std=c++17", "-O0"],
        "unique.cc",
        "inline int uniq = 31;\nextern \"C\" int read_unique(void) { return uniq; }\n",
    );
    assert!(readelf_ok(&["-sW"], &unique).contains("UNIQUE"), "g++ emitted no STB_GNU_UNIQUE");
    let common = compile_with(&t, "cc", &["-fcommon"], "common.c", "int uniq;\n");
    let start =
        gas(&t, "start.s", ".globl _start\n.text\n_start:\ncall read_unique\nmov %eax, %edi\nmov $60, %eax\nsyscall\n");
    for (inputs, name) in [([&start, &unique, &common], "first"), ([&start, &common, &unique], "second")] {
        let out = t.path(name);
        assert_success(&link(gnu(), &["-static", "-e", "_start"], &inputs, &out));
        assert_eq!(run(&out).status.code(), Some(31), "{name}");
    }
}

/// Wild #2988: `-r` turned a hidden STB_GNU_UNIQUE definition local, so the
/// final link could not resolve it.
#[test]
fn wild_2988_relocatable_link_keeps_hidden_unique_symbols_global() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let source = |name: &str| {
        format!(
            "extern \"C\" {{\n__attribute__((visibility(\"hidden\"))) inline int hidden_unique = 29;\nint *{name}(void) {{ return &hidden_unique; }}\n}}\n"
        )
    };
    let one = compile_with(&t, "g++", &["-std=c++17", "-O1"], "one.cc", &source("address_one"));
    let two = compile_with(&t, "g++", &["-std=c++17", "-O1"], "two.cc", &source("address_two"));
    let main =
        gas(&t, "main.s", ".text\n.globl _start\n_start:\nmov hidden_unique(%rip), %edi\nmov $60, %eax\nsyscall\n");
    let partial = t.path("partial.o");
    assert_success(&link(gnu(), &["-r"], &[&one, &two], &partial));
    let symbols = readelf_ok(&["-sW"], &partial);
    let line = symbols.lines().find(|line| line.ends_with(" hidden_unique")).unwrap_or_else(|| panic!("{symbols}"));
    assert!(!line.contains("LOCAL"), "{line}");
    let out = t.path("final");
    assert_success(&link(gnu(), &["-static", "--no-gc-sections", "-e", "_start"], &[&main, &partial], &out));
    assert_eq!(run(&out).status.code(), Some(29));
}
