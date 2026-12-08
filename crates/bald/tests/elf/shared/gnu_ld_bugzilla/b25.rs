//! Batch b25: GNU ld PRs 22071-22764.

use super::*;

/// Link with `compiler <args> -o <name>` through the GNU personality; the
/// link must succeed.
fn b25_driver_link(t: &TestDir, compiler: &str, args: &[&str], name: &str) -> PathBuf {
    let exe = t.path(name);
    let out = driver(t, compiler).args(args).arg("-o").arg(&exe).output().unwrap();
    assert_success(&out);
    exe
}

fn b25_hex(text: &str) -> u64 {
    u64::from_str_radix(text.trim_start_matches("0x"), 16).unwrap_or_else(|_| panic!("not hex: {text}"))
}

/// The value `nm` gives `symbol` in `image`.
#[track_caller]
fn b25_symbol(image: &Path, symbol: &str) -> u64 {
    let symbols = nm(&[], image);
    let line = symbols
        .lines()
        .find(|line| line.split_whitespace().nth(2) == Some(symbol))
        .unwrap_or_else(|| panic!("no {symbol} in:\n{symbols}"));
    b25_hex(line.split_whitespace().next().unwrap())
}

/// The hex words of one `objdump -s` line (address and ASCII column dropped).
fn b25_hex_words(line: &str) -> impl Iterator<Item = &str> {
    line.split_whitespace()
        .skip(1)
        .take(4)
        .take_while(|word| word.len() % 2 == 0 && word.bytes().all(|b| b.is_ascii_hexdigit()))
}

/// `len` bytes of `image` at virtual address `at`, read from `objdump -s`.
fn b25_bytes_at(image: &Path, at: u64, len: u64) -> Vec<u8> {
    let start = format!("--start-address={at:#x}");
    let stop = format!("--stop-address={:#x}", at + len);
    let dump = objdump(&["-s", &start, &stop], image);
    let mut bytes = Vec::new();
    for line in dump.lines().filter(|line| line.starts_with(' ')) {
        for word in b25_hex_words(line) {
            bytes.extend((0..word.len()).step_by(2).map(|i| u8::from_str_radix(&word[i..i + 2], 16).unwrap()));
        }
    }
    assert_eq!(bytes.len() as u64, len, "{dump}");
    bytes
}

/// PR ld/22071: a shared library whose only lazy TLS descriptor was the
/// local-dynamic `_TLS_MODULE_BASE_` one got no DT_TLSDESC_PLT/GOT, so the
/// loader could not resolve the descriptor lazily.
/// Checks the tags are present for a lazily bound gnu2 library and that a
/// program using it runs.
#[test]
fn pr_22071_local_dynamic_tlsdesc_library_has_lazy_tlsdesc_entries() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let lib_obj = cc(
        &t,
        "gcc",
        &["-fPIC", "-O2", "-mtls-dialect=gnu2"],
        "x.c",
        "static __thread int ld;\nint *get_ld(void) { return &ld; }\nvoid set_ld(int i) { ld = i; }\n\
         int test_ld(int i) { return ld == i; }\n",
    );
    let lib_obj = lib_obj.to_str().unwrap();
    let lib = b25_driver_link(&t, "gcc", &["-shared", "-Wl,-z,lazy", lib_obj], "libx.so");
    let dynamic = readelf_stdout(&["-dW"], &lib);
    assert!(dynamic.contains("(TLSDESC_PLT)") && dynamic.contains("(TLSDESC_GOT)"), "{dynamic}");
    let main = cc(
        &t,
        "gcc",
        &["-O2"],
        "m.c",
        "#include <stdio.h>\nint *get_ld(void); void set_ld(int); int test_ld(int);\n\
         int main(void) { set_ld(42); if (!test_ld(42) || *get_ld() != 42) return 1; puts(\"ok\"); return 0; }\n",
    );
    let exe = b25_driver_link(&t, "gcc", &["-Wl,-z,lazy", main.to_str().unwrap(), lib.to_str().unwrap()], "m");
    let out = run_with_library_path(&exe, t.dir.path());
    assert!(out.status.success(), "{out:?}");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "ok\n");
}

/// PR ld/22135: GOT load conversion in a PIE with `--no-keep-memory` hit an
/// internal error (relocations were reread after the conversion).
/// Checks x86-64 and i386 `mov foo@GOT` become `lea` of foo.
#[test]
fn pr_22135_got_load_conversion_with_no_keep_memory() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let body = ".text\n.globl foo\n.type foo, @function\nfoo: ret\n.size foo, .-foo\n\
                .globl _start\n.type _start, @function\n_start:\n";
    let obj = gas(&t, "as", &["--64"], "x64.s", &format!("{body}movl foo@GOTPCREL(%rip), %eax\n"));
    let exe = t.path("x64");
    assert_success(&ld(&["-pie", "-m", "elf_x86_64", "--no-keep-memory"], &[&obj], &exe));
    let dump = objdump(&["-dw"], &exe);
    let insn = dump.lines().skip_while(|line| !line.ends_with("<_start>:")).nth(1).unwrap_or("");
    assert!(insn.contains("8d 05") && insn.contains("lea") && insn.contains("<foo>"), "{dump}");

    let obj =
        gas(&t, "as", &["--32", "-mrelax-relocations=yes"], "x32.s", &format!("{body}movl foo@GOT(%ecx), %eax\n"));
    let exe = t.path("x32");
    assert_success(&ld(&["-pie", "-m", "elf_i386", "--no-keep-memory"], &[&obj], &exe));
    let dump = objdump(&["-dw"], &exe);
    let insn = dump.lines().skip_while(|line| !line.ends_with("<_start>:")).nth(1).unwrap_or("");
    let bytes: Vec<u8> =
        insn.split('\t').nth(1).unwrap_or("").split_whitespace().map(|b| u8::from_str_radix(b, 16).unwrap()).collect();
    assert!(bytes.len() == 6 && bytes[..2] == [0x8d, 0x81], "lea foo@GOTOFF(%ecx) expected:\n{dump}");
    let displacement = i32::from_le_bytes(bytes[2..6].try_into().unwrap()) as i64;
    let got = b25_symbol(&exe, "_GLOBAL_OFFSET_TABLE_") as i64;
    assert_eq!(displacement, b25_symbol(&exe, "foo") as i64 - got, "{dump}");
}

/// PR ld/22274: RISC-V relaxation rescanned every output section for each
/// input section, so the 64K-section test never finished.
/// Checks a 66000-section relaxing link finishes promptly with every call
/// relaxed to `jal`.
#[test]
fn pr_22274_riscv_relaxation_with_many_sections_is_not_quadratic() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    const COUNT: usize = 66000;
    let t = TestDir::new();
    let mut source = String::from(".globl _start\n.text\n_start: call f0\n ret\n");
    for i in 0..COUNT {
        source.push_str(&format!(
            ".section .text.f{i},\"ax\",@progbits\n.globl f{i}\nf{i}: call f{}\n ret\n",
            (i + 1) % COUNT
        ));
    }
    let obj = gas(&t, "riscv64-linux-gnu-as", &[], "many.s", &source);
    let exe = t.path("many");
    let started = std::time::Instant::now();
    let out = ld(&["-m", "elf64lriscv"], &[&obj], &exe);
    let elapsed = started.elapsed();
    assert_success(&out);
    std::fs::remove_file(&obj).unwrap();
    assert!(elapsed.as_secs() < 120, "link took {elapsed:?}");
    // auipc+jalr+ret is 12 bytes; a relaxed jal+ret is 8.
    assert_eq!(b25_symbol(&exe, "f1") - b25_symbol(&exe, "f0"), 8);
    assert_eq!(b25_symbol(&exe, "f65999") - b25_symbol(&exe, "f65998"), 8);
}

/// PR ld/22319: `-u SYMBOL` that nothing defines was dropped from the output
/// symbol table instead of appearing as an undefined symbol.
/// Checks `nm -u` lists it.
#[test]
fn pr_22319_command_line_undefined_symbol_stays_in_output() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let obj = gas(&t, "as", &[], "a.s", ".data\n.dc.b 0\n");
    let exe = t.path("a");
    assert_success(&ld(&["-u", "undefined_symbol", "-e", "0"], &[&obj], &exe));
    let undefined = nm(&["-u"], &exe);
    assert!(undefined.lines().any(|line| line.trim() == "U undefined_symbol"), "{undefined}");
}

/// PR ld/22369: a PE link given an archive of ELF objects with
/// `--no-keep-memory` freed an invalid pointer and aborted.
/// Checks an all-ELF archive fails cleanly and that a mixed archive's COFF
/// member still resolves the reference.
#[test]
fn pr_22369_pe_link_with_elf_archive_members_does_not_crash() {
    if !elf_x86_64_host() || !have(&["x86_64-w64-mingw32-as", "as", "ar"]) {
        return;
    }
    let t = TestDir::new();
    let main = gas(&t, "x86_64-w64-mingw32-as", &[], "t.s", ".globl mainCRTStartup\nmainCRTStartup: call cosf\n ret\n");
    let elf_cosf = gas(&t, "as", &[], "e.s", ".globl cosf\ncosf: ret\n");
    let elf_other = gas(&t, "as", &[], "o.s", ".globl other\nother: ret\n");
    let coff_cosf = gas(&t, "x86_64-w64-mingw32-as", &[], "c.s", ".globl cosf\ncosf: ret\n");
    let elf_lib = t.path("libm.a");
    checked(Command::new("ar").arg("rcs").arg(&elf_lib).arg(&elf_cosf));
    let out = ld(&["-m", "i386pep", "--no-keep-memory"], &[&main, &elf_lib], &t.path("t.exe"));
    rejected(&out);

    let mixed = t.path("libmix.a");
    checked(Command::new("ar").arg("rcs").arg(&mixed).arg(&elf_other).arg(&coff_cosf));
    let exe = t.path("mix.exe");
    assert_success(&ld(&["-m", "i386pep", "--no-keep-memory"], &[&main, &mixed], &exe));
    b25_symbol(&exe, "cosf");
}

/// PR ld/22431: a ppc64 PIE whose script discards `.plt` (and `.glink`)
/// made ld segfault building the call stubs.
/// Checks the link succeeds or fails with a diagnostic, for a call to an
/// undefined weak and for a call into a shared library.
#[test]
fn pr_22431_ppc64_pie_with_discarded_plt_does_not_crash() {
    if !have(&["powerpc64le-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let script = t.path("s.t");
    std::fs::write(
        &script,
        "SECTIONS {\n  . = 0x10000000;\n  .text : { *(.text*) }\n  .got : { *(.got) *(.toc) }\n\
         .dynamic : { *(.dynamic) }\n  .data : { *(.data*) }\n  /DISCARD/ : { *(.plt) *(.glink) *(.interp) }\n}\n",
    )
    .unwrap();
    let script = format!("-T{}", script.display());
    let start = |callee: &str| {
        format!(
            "\t.abiversion 2\n\t.weak wk\n\t.text\n\t.globl _start\n_start:\n0:\taddis 2,12,.TOC.-0b@ha\n\
             \taddi 2,2,.TOC.-0b@l\n\t.localentry _start,.-_start\n\tmflr 0\n\tbl {callee}\n\tnop\n\tblr\n"
        )
    };
    let weak = gas(&t, "powerpc64le-linux-gnu-as", &[], "weak.s", &start("wk"));
    no_crash(&ld(&["-m", "elf64lppc", "-pie", &script], &[&weak], &t.path("weak")));

    let lib_obj = gas(
        &t,
        "powerpc64le-linux-gnu-as",
        &[],
        "l.s",
        "\t.abiversion 2\n\t.text\n\t.globl ext\n\t.type ext,@function\next: blr\n",
    );
    let lib = t.path("libl.so");
    assert_success(&ld(&["-m", "elf64lppc", "-shared"], &[&lib_obj], &lib));
    let call = gas(&t, "powerpc64le-linux-gnu-as", &[], "call.s", &start("ext"));
    no_crash(&ld(&["-m", "elf64lppc", "-pie", &script], &[&call, &lib], &t.path("call")));
}

/// Clear SHF_GROUP on every SHT_RELA section of the ELF64 LE `object` and
/// drop it from its SHT_GROUP, as assemblers before 2017 wrote them.
fn b25_ungroup_relocations(object: &Path) {
    let mut data = std::fs::read(object).unwrap();
    let u16_at = |d: &[u8], at: usize| u16::from_le_bytes(d[at..at + 2].try_into().unwrap()) as usize;
    let u32_at = |d: &[u8], at: usize| u32::from_le_bytes(d[at..at + 4].try_into().unwrap());
    let u64_at = |d: &[u8], at: usize| u64::from_le_bytes(d[at..at + 8].try_into().unwrap()) as usize;
    let shoff = u64_at(&data, 0x28);
    let header = |index: usize| shoff + index * 64;
    for index in 0..u16_at(&data, 0x3c) {
        let group = header(index);
        if u32_at(&data, group + 4) != 17 {
            continue;
        }
        let (offset, size) = (u64_at(&data, group + 24), u64_at(&data, group + 32));
        let members: Vec<u32> = (0..size / 4).map(|i| u32_at(&data, offset + i * 4)).collect();
        let mut kept = vec![members[0]];
        for &member in &members[1..] {
            let section = header(member as usize);
            if u32_at(&data, section + 4) == 4 {
                let flags = u64_at(&data, section + 8) as u64 & !0x200;
                data[section + 8..section + 16].copy_from_slice(&flags.to_le_bytes());
            } else {
                kept.push(member);
            }
        }
        for (i, member) in kept.iter().enumerate() {
            data[offset + i * 4..offset + i * 4 + 4].copy_from_slice(&member.to_le_bytes());
        }
        data[group + 32..group + 40].copy_from_slice(&(kept.len() as u64 * 4).to_le_bytes());
    }
    std::fs::write(object, data).unwrap();
}

/// PR ld/22460: `ld -r` on an older object whose COMDAT group did not list
/// the group member's relocation section (nor flag it SHF_GROUP) hit a BFD
/// assertion.
/// Checks `ld -r` accepts it, keeps the relocation, and the result runs.
#[test]
fn pr_22460_relocatable_link_of_group_without_relocation_member() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let old = gas(
        &t,
        "as",
        &[],
        "g.s",
        ".section .text.foo,\"axG\",@progbits,foo,comdat\n.globl foo\n.type foo,@function\n\
         foo: leaq bar(%rip), %rax\n ret\n.data\n.globl bar\nbar: .long 42\n",
    );
    b25_ungroup_relocations(&old);
    let groups = readelf_stdout(&["-gW"], &old);
    assert!(groups.contains("contains 1 section") && !groups.contains(".rela.text.foo"), "{groups}");
    let partial = t.path("r.o");
    assert_success(&ld(&["-r"], &[&old], &partial));
    let relocs = readelf_stdout(&["-rW"], &partial);
    assert!(relocs.contains("R_X86_64_PC32") && relocs.contains("bar"), "{relocs}");
    let start =
        gas(&t, "as", &[], "s.s", ".globl _start\n_start: call foo\n mov (%rax), %edi\n mov $60, %eax\n syscall\n");
    let exe = t.path("e");
    assert_success(&ld(&[], &[&partial, &start], &exe));
    assert_eq!(run(&exe).status.code(), Some(42));
}

/// PR ld/22502: with the LTO plugin, a non-IR object's weak definition was
/// not overridden by an IR object's strong definition ("undefined
/// reference to `foobar'").
/// Checks the program links and the strong definition is the one called.
#[test]
fn pr_22502_lto_strong_definition_overrides_regular_weak() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let a = cc(
        &t,
        "gcc",
        &["-O2"],
        "a.c",
        "#include <stdio.h>\nvolatile int x;\nextern void abort(void);\n\
         __attribute__((weak)) void foobar(void) { x++; }\n\
         int main(void) { foobar(); if (x != -1) abort(); printf(\"PASS\\n\"); return 0; }\n",
    );
    let b = cc(
        &t,
        "gcc",
        &["-O2", "-flto", "-fno-fat-lto-objects"],
        "b.c",
        "extern volatile int x;\nvoid foobar(void) { x--; }\n",
    );
    let exe = b25_driver_link(&t, "gcc", &["-O2", "-flto", a.to_str().unwrap(), b.to_str().unwrap()], "p");
    let out = run(&exe);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "PASS\n");
}

/// PR ld/22504: ld took a DLL's export *name* index as its export-address
/// index, so with ordinals out of name order a function could be classed
/// as data (undefined with `--disable-auto-import`, a bogus `__fu0_`
/// fixup otherwise).
/// Checks a function exported at ordinal 1 next to a data export named
/// earlier in the alphabet is imported as a function.
#[test]
fn pr_22504_dll_function_export_out_of_name_order_is_code() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let dll_obj = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "d.s",
        ".text\n.globl zfunc\nzfunc: movl $7, %eax\n ret\n.data\n.globl adata\nadata: .long 5\n",
    );
    let def = t.path("x.def");
    std::fs::write(&def, "LIBRARY x.dll\nEXPORTS\n  zfunc @1\n  adata @2 DATA\n").unwrap();
    let dll = t.path("x.dll");
    assert_success(&ld(&["-m", "i386pep", "--shared", "-e", "0"], &[&dll_obj, &def], &dll));
    let exports = objdump(&["-p"], &dll);
    let names: Vec<&str> =
        exports.lines().skip_while(|line| !line.contains("[Ordinal/Name Pointer] Table")).skip(1).take(2).collect();
    assert!(
        names.len() == 2 && names[0].ends_with("] adata") && names[1].contains("[   0] zfunc"),
        "names must be out of ordinal order:\n{exports}"
    );
    let user = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "u.s",
        ".text\n.globl mainCRTStartup\nmainCRTStartup: call zfunc\n ret\n",
    );
    for flag in ["--disable-auto-import", "--enable-auto-import"] {
        let exe = t.path("u.exe");
        assert_success(&ld(&["-m", "i386pep", flag], &[&user, &dll], &exe));
        let imports = objdump(&["-p"], &exe);
        let listed = imports.lines().skip_while(|line| !line.contains("DLL Name: x.dll")).take(4).collect::<Vec<_>>();
        assert!(listed.iter().any(|line| line.trim_end().ends_with(" zfunc")), "{flag}:\n{imports}");
        let symbols = nm(&[], &exe);
        assert!(!symbols.contains("__fu0_zfunc"), "{flag}: zfunc treated as data:\n{symbols}");
        assert!(symbols.contains("__imp_zfunc"), "{flag}:\n{symbols}");
    }
}

/// PR ld/22696: elf.sc overwrote SHLIB_RODATA_ADDR, so with `-z
/// separate-code` a shared library's read-only segment ignored
/// `-Trodata-segment`.
/// Checks `.rodata` of a separate-code shared library starts at the given
/// address.
#[test]
fn pr_22696_shared_library_honours_rodata_segment() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let obj = gas(&t, "as", &[], "a.s", ".text\n.globl f\nf: ret\n.section .rodata\n.globl r\nr: .long 1\n");
    let lib = t.path("a.so");
    assert_success(&ld(&["-shared", "-z", "separate-code", "-Trodata-segment=0x200000"], &[&obj], &lib));
    let sections = readelf_stdout(&["-SW"], &lib);
    let rodata = sections.lines().find(|line| line.contains(" .rodata ")).expect("a .rodata section");
    let address = rodata.split(']').nth(1).unwrap().split_whitespace().nth(2).unwrap();
    assert_eq!(b25_hex(address), 0x200000, "{sections}");
}

/// PR ld/22706: SH TLS relocations at the start of a section (bogus for a
/// GD/IE sequence) made ld fail BFD assertions and read before the section
/// buffer, crashing.
/// Checks such an object links or is refused without a crash.
#[test]
fn pr_22706_sh4_tls_relocations_at_section_start_do_not_crash() {
    if !have(&["sh4-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let obj = gas(
        &t,
        "sh4-linux-gnu-as",
        &[],
        "bug.s",
        ".text\n.globl _start\n_start:\n.word 0\n.word 0\n.word 0\n.globl bar\n.hidden bar\nbar:\n\
         .word 0\n.word 0\n.word 0\n.reloc _start, R_SH_TLS_LE_32, bar-5\n\
         .reloc _start, R_SH_TLS_IE_32, bar-5\n.reloc _start, R_SH_TLS_GD_32, bar-5\n",
    );
    let out = ld(&["-m", "shlelf_linux", "-dynamic-linker", "/lib/ld-linux.so.2"], &[&obj], &t.path("bug.elf"));
    no_crash(&out);
}

/// PR ld/22721: with the LTO plugin, TLS sequences in IR code calling a
/// `__tls_get_addr` that a shared library defines failed the TLS
/// transition checks.
/// Checks the upstream pr22721 link succeeds.
#[test]
fn pr_22721_lto_tls_with_tls_get_addr_from_shared_library() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "a.t", "SUNWprivate_1.1 {\nglobal:\n  __tls_get_addr;\n  ___tls_get_addr;\nlocal:\n  *;\n};\n");
    write(
        &t,
        "a.s",
        "\t.text\n\t.globl __tls_get_addr\n\t.globl ___tls_get_addr\n\t.type __tls_get_addr,%function\n\
         \t.set ___tls_get_addr, __tls_get_addr\n__tls_get_addr:\n\t.byte 0\n\
         \t.size __tls_get_addr, .-__tls_get_addr\n",
    );
    let lib = b25_driver_link(
        &t,
        "gcc",
        &["-shared", "-nostdlib", "-nostartfiles", "-Wl,-version-script,a.t", "a.s"],
        "a.so",
    );
    let obj = cc(
        &t,
        "gcc",
        &["-O2", "-fPIC", "-flto", "-fno-fat-lto-objects"],
        "b.c",
        "__thread int foo_var = 1;\nint _start(void) { return foo_var; }\n",
    );
    let args = ["-O2", "-flto", "-fuse-linker-plugin", "-nostdlib", "-nostartfiles", "-Wl,-e,_start"];
    let exe = t.path("pr22721");
    let out = driver(&t, "gcc").args(args).arg(&obj).arg(&lib).arg("-o").arg(&exe).output().unwrap();
    assert_success(&out);
    assert!(readelf_stdout(&["-lW"], &exe).contains("TLS"));
}

/// PR ld/22727: SPARC TLS transitions were wrongly applied (or skipped) in
/// PIE mode, breaking thread-local access in PIEs and shared libraries
/// (thousands of EH failures in libstdc++).
/// Checks GD and LD accesses in a PIE and in a shared library used by a PIE
/// give the right values under qemu.
#[test]
fn pr_22727_sparc64_tls_in_pie_and_shared_library() {
    if !have(&["sparc64-linux-gnu-gcc", "qemu-sparc64-static"]) {
        return;
    }
    let sysroot = "/usr/sparc64-linux-gnu";
    let t = TestDir::new();
    let source = "#include <stdio.h>\n__thread int gd_var = 7;\nstatic __thread int ld_var = 9;\n\
                  int *__attribute__((noinline)) gdp(void) { return &gd_var; }\n\
                  int *__attribute__((noinline)) ldp(void) { return &ld_var; }\n\
                  int main(void) { *gdp() += 1; *ldp() += 2; printf(\"%d %d\\n\", gd_var, ld_var); return 0; }\n";
    for model in ["global-dynamic", "local-dynamic"] {
        let flag = format!("-ftls-model={model}");
        let obj = cc(&t, "sparc64-linux-gnu-gcc", &["-O1", "-fpie", &flag], &format!("{model}.c"), source);
        let exe = b25_driver_link(&t, "sparc64-linux-gnu-gcc", &["-pie", obj.to_str().unwrap()], model);
        let out = qemu_run("qemu-sparc64-static", sysroot, &exe);
        assert!(out.status.success(), "{model}: {out:?}");
        assert_eq!(String::from_utf8_lossy(&out.stdout), "8 11\n", "{model}");
    }
    let lib_obj = cc(
        &t,
        "sparc64-linux-gnu-gcc",
        &["-O1", "-fPIC"],
        "l.c",
        "__thread int lib_gd = 3;\nstatic __thread int lib_ld = 4;\n\
         int lib_sum(void) { lib_gd++; lib_ld++; return lib_gd * 10 + lib_ld; }\n",
    );
    let lib = b25_driver_link(&t, "sparc64-linux-gnu-gcc", &["-shared", lib_obj.to_str().unwrap()], "libl.so");
    let main = cc(
        &t,
        "sparc64-linux-gnu-gcc",
        &["-O1", "-fpie"],
        "m.c",
        "#include <stdio.h>\nextern __thread int lib_gd;\nint lib_sum(void);\nstatic __thread int mine = 5;\n\
         int main(void) { int s = lib_sum(); mine += lib_gd; printf(\"%d %d\\n\", s, mine); return 0; }\n",
    );
    let exe =
        b25_driver_link(&t, "sparc64-linux-gnu-gcc", &["-pie", main.to_str().unwrap(), lib.to_str().unwrap()], "m");
    let out = qemu_run("qemu-sparc64-static", sysroot, &exe);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "45 9\n");
}

/// PR ld/22751: with LTO, a libgcc helper call (`__divti3`) introduced by
/// LTO code generation from a `--whole-archive` IR archive was
/// "unresolvable R_X86_64_PLT32".
/// Checks the program links and runs.
#[test]
fn pr_22751_lto_libgcc_libcall_from_whole_archive() {
    if !elf_x86_64_host() || !have(&["gcc", "ar"]) {
        return;
    }
    let t = TestDir::new();
    let obj = cc(
        &t,
        "gcc",
        &["-O2", "-flto", "-fno-fat-lto-objects"],
        "t.c",
        "#include <stdio.h>\nvolatile __int128 a = 42;\nvolatile __int128 b = 1;\n\
         int main(void) { if (((int) (a / b)) == 42) printf(\"PASS\\n\"); return 0; }\n",
    );
    let archive = t.path("libt.a");
    checked(Command::new("ar").arg("rcs").arg(&archive).arg(&obj));
    let archive = archive.to_str().unwrap();
    let exe =
        b25_driver_link(&t, "gcc", &["-O2", "-flto", "-Wl,--whole-archive", archive, "-Wl,--no-whole-archive"], "t");
    assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "PASS\n");
}

/// PR ld/22756: RISC-V relaxation adjusted a symbol twice when it had two
/// symbol-table entries (`--wrap`, or `foo` aliasing hidden `foo@VER`),
/// and computed negative sizes for empty functions.
/// Checks a wrapped call target runs, an empty function keeps size 0, and a
/// hidden versioned export still starts at its code.
#[test]
fn pr_22756_riscv_relaxation_adjusts_aliased_symbols_once() {
    if !have(&["riscv64-linux-gnu-as", "riscv64-linux-gnu-objdump", "qemu-riscv64-static"]) {
        return;
    }
    let t = TestDir::new();
    let obj = gas(
        &t,
        "riscv64-linux-gnu-as",
        &[],
        "a.s",
        "\t.text\n\t.globl _start\n\t.type _start,@function\n_start:\n\tcall helper\n\tcall exit\n\
         \t.size _start, .-_start\n\t.globl sub1\n\t.type sub1,@function\nsub1:\n\t.size sub1, .-sub1\n\
         \t.globl helper\n\t.type helper,@function\nhelper:\n\taddi s1, s1, 1\n\tret\n\t.size helper, .-helper\n\
         \t.globl __wrap_exit\n\t.type __wrap_exit,@function\n__wrap_exit:\n\tcall helper\n\taddi a0, s1, 40\n\
         \tli a7, 93\n\tecall\n\t.size __wrap_exit, .-__wrap_exit\n",
    );
    let exe = t.path("a");
    assert_success(&ld(&["-m", "elf64lriscv", "--wrap=exit"], &[&obj], &exe));
    assert_eq!(qemu_run("qemu-riscv64-static", "/usr/riscv64-linux-gnu", &exe).status.code(), Some(42));
    let symbols = readelf_stdout(&["-sW"], &exe);
    let size = |name: &str| {
        let line = symbols.lines().find(|line| line.ends_with(&format!(" {name}"))).unwrap();
        line.split_whitespace().nth(2).unwrap().parse::<u64>().unwrap()
    };
    assert_eq!((size("sub1"), size("helper"), size("__wrap_exit")), (0, 8, 16), "{symbols}");

    let obj = gas(
        &t,
        "riscv64-linux-gnu-as",
        &[],
        "v.s",
        "\t.text\n\t.globl first\n\t.type first,@function\nfirst:\n\tcall local_helper\n\tret\n\t.size first, .-first\n\
         \t.type local_helper,@function\nlocal_helper:\n\tret\n\t.size local_helper, .-local_helper\n\
         \t.globl foo\n\t.type foo,@function\nfoo:\n\tcall local_helper\n\tli a0, 7\n\tret\n\t.size foo, .-foo\n\
         \t.symver foo, foo@VER1\n",
    );
    write(&t, "v.map", "VER1 { global: foo; first; local: *; };\n");
    let lib = t.path("v.so");
    let map = format!("--version-script={}", t.path("v.map").display());
    assert_success(&ld(&["-m", "elf64lriscv", "-shared", &map], &[&obj], &lib));
    let dynsyms = readelf_stdout(&["--dyn-syms", "-W"], &lib);
    let foo = dynsyms.lines().find(|line| line.ends_with(" foo@VER1")).unwrap_or_else(|| panic!("{dynsyms}"));
    let fields: Vec<&str> = foo.split_whitespace().collect();
    assert_eq!(fields[2], "12", "{dynsyms}");
    let start = format!("--start-address={:#x}", b25_hex(fields[1]));
    let out = checked(Command::new("riscv64-linux-gnu-objdump").args(["-d", &start]).arg(&lib));
    let code = String::from_utf8_lossy(&out.stdout);
    let first = code.lines().skip_while(|line| !line.ends_with(">:")).nth(1).unwrap_or("");
    assert!(first.contains("jal") && first.contains("<local_helper>"), "foo@VER1 is not at its code:\n{code}");
}

/// `(offset, vaddr, memsz, align)` of every PT_LOAD in `readelf -lW`.
fn b25_loads(headers: &str) -> Vec<(u64, u64, u64, u64)> {
    headers
        .lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            (fields.first() == Some(&"LOAD"))
                .then(|| (b25_hex(fields[1]), b25_hex(fields[2]), b25_hex(fields[5]), b25_hex(fields.last().unwrap())))
        })
        .collect()
}

/// PR ld/22758: sections sharing a memory page were put in separate PT_LOADs
/// from different file pages (executable vs non-executable), so the later
/// mapping overwrote `.dynamic` and ld.so crashed (hppa, sparc64).
/// Checks a pr22393-2 style sparc64 program runs and no two PT_LOADs map
/// different file pages onto one memory page.
#[test]
fn pr_22758_sparc64_segments_sharing_a_page_share_its_file_page() {
    if !have(&["sparc64-linux-gnu-gcc", "qemu-sparc64-static"]) {
        return;
    }
    let t = TestDir::new();
    let lib_obj = cc(
        &t,
        "sparc64-linux-gnu-gcc",
        &["-fPIC", "-O2"],
        "a.c",
        "#include <stdio.h>\nvoid test(void) { printf(\"PASS\\n\"); }\n",
    );
    let lib = b25_driver_link(
        &t,
        "sparc64-linux-gnu-gcc",
        &["-shared", "-Wl,-z,separate-code", lib_obj.to_str().unwrap()],
        "liba.so",
    );
    let source = "void test(void);\nint main(void) { test(); return 0; }\n";
    for (name, pic) in [("nopie", "-fno-PIE"), ("pie", "-fPIE")] {
        let obj = cc(&t, "sparc64-linux-gnu-gcc", &["-O2", pic], &format!("{name}.c"), source);
        let mode = if name == "pie" { "-pie" } else { "-no-pie" };
        let args = [mode, "-Wl,-z,separate-code,--no-as-needed", obj.to_str().unwrap(), lib.to_str().unwrap()];
        let exe = b25_driver_link(&t, "sparc64-linux-gnu-gcc", &args, name);
        for image in [&exe, &lib] {
            let headers = readelf_stdout(&["-lW"], image);
            let loads = b25_loads(&headers);
            for (i, a) in loads.iter().enumerate() {
                for b in &loads[i + 1..] {
                    let page = a.3.max(b.3);
                    let (a_first, a_last) = (a.1 / page, (a.1 + a.2.max(1) - 1) / page);
                    let (b_first, b_last) = (b.1 / page, (b.1 + b.2.max(1) - 1) / page);
                    if a_first <= b_last && b_first <= a_last {
                        assert_eq!(
                            a.1 - a.0,
                            b.1 - b.0,
                            "{} shares a page from two file pages:\n{headers}",
                            image.display()
                        );
                    }
                }
            }
        }
        let out = qemu_run("qemu-sparc64-static", "/usr/sparc64-linux-gnu", &exe);
        assert!(out.status.success(), "{name}: {out:?}");
        assert_eq!(String::from_utf8_lossy(&out.stdout), "PASS\n", "{name}");
    }
}

/// PR ld/22762: the MinGW scripts wrapped `__CTOR_LIST__` in PROVIDE, so
/// libgcc's `_ctors.o` definition (common or .bss) won and static
/// constructors never ran.
/// Checks `__CTOR_LIST__` is the linker's list (-1, constructor, 0) when an
/// archive member also defines it, in .bss or as a common symbol.
#[test]
fn pr_22762_mingw_ctor_list_overrides_archive_definition() {
    if !have(&["x86_64-w64-mingw32-gcc", "x86_64-w64-mingw32-as", "x86_64-w64-mingw32-ar"]) {
        return;
    }
    let t = TestDir::new();
    let main = cc(
        &t,
        "x86_64-w64-mingw32-gcc",
        &["-O1"],
        "m.c",
        "extern void (*__CTOR_LIST__[])(void);\n\
         int entry(void) { return __CTOR_LIST__[0] == (void (*)(void))-1 && __CTOR_LIST__[2] == 0; }\n",
    );
    let ctor = cc(
        &t,
        "x86_64-w64-mingw32-gcc",
        &["-O1"],
        "c.c",
        "int counter;\n__attribute__((constructor)) static void init(void) { counter = 42; }\n",
    );
    for (name, source) in
        [("bss", ".bss\n.globl __CTOR_LIST__\n__CTOR_LIST__:\n.space 16\n"), ("comm", ".comm __CTOR_LIST__, 16, 4\n")]
    {
        let member = gas(&t, "x86_64-w64-mingw32-as", &[], &format!("{name}.s"), source);
        let archive = t.path(&format!("lib{name}.a"));
        checked(Command::new("x86_64-w64-mingw32-ar").arg("rcs").arg(&archive).arg(&member));
        let exe = t.path(&format!("{name}.exe"));
        assert_success(&ld(&["-m", "i386pep", "-e", "entry"], &[&main, &ctor, &archive], &exe));
        let list = b25_bytes_at(&exe, b25_symbol(&exe, "__CTOR_LIST__"), 24);
        let words: Vec<u64> = list.chunks(8).map(|word| u64::from_le_bytes(word.try_into().unwrap())).collect();
        assert_eq!(words, [u64::MAX, b25_symbol(&exe, "init"), 0], "{name}");
    }
}

/// PR ld/22764: AArch64 ABS32/ABS16 against absolute symbols (the kernel's
/// build-time constants) were refused in PIE and shared links ("can not be
/// used when making a shared object").
/// Checks they resolve statically to the symbols' values.
#[test]
fn pr_22764_aarch64_narrow_absolute_relocs_against_absolute_symbols() {
    if !have(&["aarch64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let obj = gas(
        &t,
        "aarch64-linux-gnu-as",
        &[],
        "a.s",
        ".text\nnop\n.xword sym_abs1\n.word sym_abs2\n.short sym_abs3\nnop\n",
    );
    let defs = ["-defsym", "sym_abs1=0x1", "-defsym", "sym_abs2=0x2", "-defsym", "sym_abs3=0x3"];
    for mode in ["-pie", "-shared"] {
        let out = t.path(&format!("a{mode}"));
        let mut args = vec!["-m", "aarch64linux", mode, "-e0"];
        args.extend(defs);
        assert_success(&ld(&args, &[&obj], &out));
        let relocs = readelf_stdout(&["-rW"], &out);
        assert!(!relocs.contains("ABS32") && !relocs.contains("ABS16"), "{mode}:\n{relocs}");
        let text = objdump(&["-s", "-j", ".text"], &out);
        let words: Vec<&str> = text.lines().filter(|line| line.starts_with(' ')).flat_map(b25_hex_words).collect();
        assert_eq!(words.get(3..6), Some(&["02000000", "03000000", "1f2003d5"][..]), "{mode}:\n{text}");
        if mode == "-pie" {
            assert_eq!(words.get(1..3), Some(&["01000000", "00000000"][..]), "{text}");
        }
    }
}

/// PR ld/22220: with LTO, a function-local static of an inline function
/// that a shared library also defines was resolved PREVAILING_DEF_IRONLY,
/// so it was not exported and the library used its own copy.
/// Checks both link orders (and `--as-needed`) give one shared object.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 22220): LTO main.o before lib.so with --as-needed: function-local static _ZZ3goovE3xyz not exported, boo() != goo()"]
fn pr_22220_lto_static_shared_with_library_is_exported() {
    if !elf_x86_64_host() || !have(&["g++"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "pr22220.h", "inline int *goo() { static int xyz; return &xyz; }\nint *boo();\n");
    write(&t, "lib.ver", "BAR { global: *; };\n");
    let lib_obj = cc(&t, "g++", &["-fPIC"], "lib.cc", "#include \"pr22220.h\"\nint *boo() { return goo(); }\n");
    let lib =
        b25_driver_link(&t, "g++", &["-shared", "-Wl,--version-script=lib.ver", lib_obj.to_str().unwrap()], "libp.so");
    let main = cc(
        &t,
        "g++",
        &["-flto", "-O2"],
        "main.cc",
        "#include <stdio.h>\n#include \"pr22220.h\"\n\
         int main() { if (boo() == goo()) { printf(\"PASS\\n\"); return 0; } return 1; }\n",
    );
    let (main, lib) = (main.to_str().unwrap(), lib.to_str().unwrap());
    for (name, args) in [
        ("a", ["-Wl,--as-needed", main, lib]),
        ("b", ["-Wl,--no-as-needed", lib, main]),
        ("c", ["-Wl,--no-as-needed", main, lib]),
    ] {
        let exe = b25_driver_link(&t, "g++", &["-flto", "-O2", "-fuse-linker-plugin", args[0], args[1], args[2]], name);
        let out = run(&exe);
        assert!(out.status.success(), "{args:?}: {out:?}\n{}", nm(&["-D"], &exe));
        assert_eq!(String::from_utf8_lossy(&out.stdout), "PASS\n", "{args:?}");
    }
}
