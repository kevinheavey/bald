//! Batch b26: GNU ld bugzilla PRs 22828-23428 (SPARC TLS/GOT, AArch64 veneers, hidden script symbols, LTO exports).

use super::*;

/// Parse a hex number with or without a `0x` prefix.
fn b26_hex(text: &str) -> u64 {
    u64::from_str_radix(text.trim().trim_start_matches("0x"), 16).unwrap()
}

/// The value `nm` reports for `name` in `file`.
fn b26_symbol(file: &Path, name: &str) -> u64 {
    nm(&[], file)
        .lines()
        .find_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            (fields.len() == 3 && fields[2] == name).then(|| b26_hex(fields[0]))
        })
        .unwrap_or_else(|| panic!("no symbol {name} in {}", file.display()))
}

/// The value of the dynamic tag `(TAG)` in `readelf -dW` output.
fn b26_dynamic_tag(image: &Path, tag: &str) -> u64 {
    let dynamic = readelf_stdout(&["-dW"], image);
    let needle = format!("({tag})");
    let line = dynamic.lines().find(|line| line.contains(&needle)).unwrap_or_else(|| panic!("no {tag}:\n{dynamic}"));
    b26_hex(line.split_whitespace().last().unwrap())
}

/// PR ld/22832: a SPARC general-dynamic TLS call (R_SPARC_TLS_GD_CALL) in an
/// object whose symbol table does not name `__tls_get_addr` (as old LLVM
/// emitted) made GNU ld create a bogus hash entry and abort with an internal
/// error in elf_link_output_extsym.
/// Checks the link fails with an ordinary diagnostic naming `__tls_get_addr`,
/// and that the same object with the symbol present links.
#[test]
fn pr_22832_sparc64_tls_call_without_tls_get_addr_symbol_is_diagnosed() {
    if !have(&["sparc64-linux-gnu-as", "sparc64-linux-gnu-objcopy"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "sparc64-linux-gnu-as",
        &["-64", "-K", "PIC"],
        "gd.s",
        "\t.section .tbss,\"awT\",@nobits\n\t.globl x\n\t.type x,@object\n\t.size x,4\nx:\t.skip 4\n\
         \t.text\n\t.globl f\n\t.type f,@function\nf:\n\tsave %sp, -176, %sp\n\
         \tsethi %tgd_hi22(x), %o0\n\tadd %o0, %tgd_lo10(x), %o0\n\tadd %l7, %o0, %o0, %tgd_add(x)\n\
         \tcall __tls_get_addr, %tgd_call(x)\n\t nop\n\tret\n\t restore\n",
    );
    assert_success(&ld(&["-m", "elf64_sparc", "-shared"], &[&object], &t.path("good.so")));
    let stripped = t.path("stripped.o");
    checked(Command::new("sparc64-linux-gnu-objcopy").arg("--strip-symbol=__tls_get_addr").arg(&object).arg(&stripped));
    assert!(!readelf_stdout(&["-sW"], &stripped).contains("__tls_get_addr"));
    let stderr = rejected(&ld(&["-m", "elf64_sparc", "-shared"], &[&stripped], &t.path("bad.so")));
    assert!(stderr.contains("__tls_get_addr"), "{stderr}");
}

/// PR ld/22845: with `-z separate-code`, GNU ld's i386 static executables
/// left the ELF and program headers outside every PT_LOAD, so glibc's TLS
/// setup faulted reading the unmapped program headers.
/// Checks a static i386 TLS program linked with `-z separate-code` maps its
/// headers and runs.
#[test]
fn pr_22845_i386_static_separate_code_maps_program_headers() {
    if !elf_x86_64_host() || !have(&["gcc"]) || !Path::new("/usr/lib32/libc.a").exists() {
        return;
    }
    let t = TestDir::new();
    write(&t, "s.c", "#include <stdio.h>\n__thread int t = 5;\nint main(void) { printf(\"%d\\n\", t); return 0; }\n");
    let exe = t.path("s");
    let out = driver(&t, "gcc").args(["-m32", "-static", "-Wl,-z,separate-code", "s.c", "-o"]).arg(&exe).output();
    assert_success(&out.unwrap());
    let headers = readelf_stdout(&["-lhW"], &exe);
    let phoff = headers
        .lines()
        .find_map(|line| line.trim().strip_prefix("Start of program headers:"))
        .map(|rest| rest.split_whitespace().next().unwrap().parse::<u64>().unwrap())
        .unwrap();
    let mapped = headers.lines().any(|line| {
        let fields: Vec<&str> = line.split_whitespace().collect();
        fields.first() == Some(&"LOAD")
            && b26_hex(fields[1]) <= phoff
            && phoff < b26_hex(fields[1]) + b26_hex(fields[4])
    });
    assert!(mapped, "program headers are not in a PT_LOAD:\n{headers}");
    let result = run(&exe);
    assert_eq!(String::from_utf8_lossy(&result.stdout), "5\n");
    assert!(result.status.success());
}

/// PR ld/22903: AArch64 long-branch veneers load a 64-bit literal with
/// `ldr x16, 1f`, but veneers were only 4-byte aligned, so the literal could
/// be misaligned (faulting on Device memory), and the first proposed fix lost
/// the upper half of offsets that cross the 32-bit boundary.
/// Checks every veneer literal is 8-byte aligned and the veneers reach both
/// targets 0xff00000000 away, for several veneer placements.
#[test]
fn pr_22903_aarch64_long_branch_veneer_literal_is_aligned() {
    if !have(&["aarch64-linux-gnu-as", "aarch64-linux-gnu-objdump"]) {
        return;
    }
    let t = TestDir::new();
    for pad in 0..3 {
        let object = gas(
            &t,
            "aarch64-linux-gnu-as",
            &[],
            &format!("far{pad}.s"),
            &format!(
                "\t.global _start\n\t.global bar\n\t.global bar2\n\t.text\n_start:\n\t.rept {pad}\n\tnop\n\t.endr\n\
                 \tbl bar\n\tbl bar2\n\tret\n\t.section .foo, \"xa\"\n\t.type bar, @function\nbar:\n\tret\n\
                 bar2:\n\tret\n"
            ),
        );
        let exe = t.path(&format!("far{pad}"));
        let args = ["-m", "aarch64linux", "-Ttext", "0x1000", "--section-start", ".foo=0xff00000000"];
        assert_success(&ld(&args, &[&object], &exe));
        let disassembly = tool_stdout("aarch64-linux-gnu-objdump", &["-d"], &exe);
        // address -> (raw word, mnemonic, operands)
        let mut words = std::collections::BTreeMap::new();
        for line in disassembly.lines() {
            let Some((address, rest)) = line.split_once(":\t") else { continue };
            let Ok(address) = u64::from_str_radix(address.trim(), 16) else { continue };
            let fields: Vec<&str> = rest.split_whitespace().collect();
            if fields.is_empty() || fields[0].len() != 8 {
                continue;
            }
            let Ok(word) = u32::from_str_radix(fields[0], 16) else { continue };
            let mnemonic = fields.get(1).copied().unwrap_or("");
            words.insert(address, (word, mnemonic, fields.get(2..).unwrap_or(&[]).join(" ")));
        }
        let mut targets = Vec::new();
        for (&address, (_, mnemonic, operands)) in &words {
            let Some(literal) = operands.strip_prefix("x16, ").filter(|_| *mnemonic == "ldr") else { continue };
            let literal = b26_hex(literal.split_whitespace().next().unwrap());
            assert_eq!(literal % 8, 0, "pad {pad}: veneer literal at {literal:#x} is misaligned:\n{disassembly}");
            let value = u64::from(words[&literal].0) | (u64::from(words[&(literal + 4)].0) << 32);
            let target = match words.get(&(address + 4)) {
                Some((_, "adr", adr)) if adr.starts_with("x17, ") => {
                    b26_hex(adr["x17, ".len()..].split_whitespace().next().unwrap()).wrapping_add(value)
                }
                _ => value,
            };
            targets.push(target);
        }
        for name in ["bar", "bar2"] {
            let wanted = b26_symbol(&exe, name);
            assert!(targets.contains(&wanted), "pad {pad}: no veneer reaches {name} {wanted:#x}:\n{disassembly}");
        }
    }
}

/// PR ld/22909: `--warn-shared-textrel` only covered shared objects; it was
/// replaced by `--warn-textrel`, which also reports DT_TEXTREL in a PIE.
/// Checks a PIE with a text relocation warns about DT_TEXTREL under
/// `--warn-textrel`, stays quiet under `--no-warn-textrel`, and runs.
#[test]
fn pr_22909_warn_textrel_covers_pie() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let source = "int value = 7; int *get(void) { return &value; }\n";
    let get = cc(&t, "gcc", &["-fno-pic", "-mcmodel=large"], "get.c", source);
    let main = cc(&t, "gcc", &["-fPIE"], "main.c", "int *get(void); int main(void) { return *get(); }\n");
    for (flag, warns) in [("-Wl,--warn-textrel", true), ("-Wl,--no-warn-textrel", false)] {
        let exe = t.path("main");
        let out = driver(&t, "gcc").arg("-pie").arg(&main).arg(&get).arg(flag).arg("-o").arg(&exe).output().unwrap();
        let stderr = assert_success(&out);
        assert_eq!(stderr.contains("DT_TEXTREL"), warns, "{flag}: {stderr}");
        assert!(readelf_stdout(&["-dW"], &exe).contains("(TEXTREL)"));
        assert_eq!(run(&exe).status.code(), Some(7), "{flag}");
    }
}

/// PR ld/22920: a RISC-V link with `OUTPUT_FORMAT(binary)` crashed in
/// `_bfd_riscv_relax_section` (no ELF hash table for the binary output).
/// Checks the link succeeds and the `la` sequence in the raw image yields
/// the script-defined address, with and without relaxation.
#[test]
fn pr_22920_riscv_binary_output_with_relaxation() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "riscv64-linux-gnu-as", &[], "main.s", "la t0, addr\n");
    write(&t, "link.ld", "OUTPUT_FORMAT(binary);\nSECTIONS {\n main 0x1000 : { *(.text) }\n addr = ABSOLUTE(42);\n}\n");
    let script = t.path("link.ld");
    for relax in ["--relax", "--no-relax"] {
        let image = t.path("out.bin");
        let args = ["-m", "elf64lriscv", relax, "-T", script.to_str().unwrap()];
        assert_success(&ld(&args, &[&object], &image));
        let bytes = std::fs::read(&image).unwrap();
        let word = |at: usize| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
        let itype_imm = |insn: u32| i64::from((insn as i32) >> 20);
        let first = word(0);
        let value = match first & 0x7f {
            // auipc t0, hi; addi t0, t0, lo
            0x17 => {
                let second = word(4);
                assert_eq!(second & 0x7f, 0x13, "{relax}: {second:#x}");
                0x1000i64 + i64::from((first & 0xffff_f000) as i32) + itype_imm(second)
            }
            // addi t0, zero, imm
            0x13 if (first >> 15) & 0x1f == 0 => itype_imm(first),
            _ => panic!("{relax}: unexpected first instruction {first:#x}"),
        };
        assert_eq!(value, 42, "{relax}: {bytes:02x?}");
    }
}

/// PR ld/22948: for `-lxxx` the PE linker did not try `libxxx.lib`, so a
/// project shipping `libpq.lib` beside `libpq.dll` linked the DLL directly.
/// Checks `-lfoo` picks `libfoo.lib` over `libfoo.dll` in the same directory.
#[test]
fn pr_22948_pe_l_option_finds_lib_prefixed_lib_before_dll() {
    if !have(&["x86_64-w64-mingw32-gcc", "x86_64-w64-mingw32-ar", "x86_64-w64-mingw32-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let foo = cc(&t, "x86_64-w64-mingw32-gcc", &["-O2"], "foo.c", "int foo(void) { return 42; }\n");
    let dll_foo = cc(&t, "x86_64-w64-mingw32-gcc", &["-O2"], "dfoo.c", "int foo(void) { return 7; }\n");
    let main = cc(&t, "x86_64-w64-mingw32-gcc", &["-O2"], "m.c", "int foo(void);\nint start(void) { return foo(); }\n");
    let lib = t.path("lib");
    std::fs::create_dir(&lib).unwrap();
    let dll_args = ["-m", "i386pep", "--dll", "-e", "0", "--export-all-symbols"];
    assert_success(&ld(&dll_args, &[&dll_foo], &lib.join("libfoo.dll")));
    let dir = lib.to_str().unwrap();
    let args = ["-m", "i386pep", "-e", "start", "-L", dir];
    let direct = t.path("direct.exe");
    assert_success(&ld(&args, &[&main, Path::new("-lfoo")], &direct));
    assert!(tool_stdout("x86_64-w64-mingw32-objdump", &["-p"], &direct).contains("DLL Name: libfoo.dll"));

    checked(Command::new("x86_64-w64-mingw32-ar").arg("rcs").arg(lib.join("libfoo.lib")).arg(&foo));
    let exe = t.path("a.exe");
    assert_success(&ld(&args, &[&main, Path::new("-lfoo")], &exe));
    let imports = tool_stdout("x86_64-w64-mingw32-objdump", &["-p"], &exe);
    assert!(!imports.contains("libfoo.dll"), "libfoo.lib should win over libfoo.dll:\n{imports}");
    let code = tool_stdout("x86_64-w64-mingw32-objdump", &["-d"], &exe);
    assert!(code.contains("<foo>:") && code.contains("$0x2a"), "{code}");
}

/// PR ld/22949: RISC-V enabled relaxation even in relocatable links, so
/// `ld --no-relax -r -b binary FILE` failed with "--relax and -r may not be
/// used together".
/// Checks `-r` links of binary and object inputs succeed, with and without
/// `--no-relax`.
#[test]
fn pr_22949_riscv_relocatable_link_with_no_relax() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "blob", "hello");
    let blob = t.path("blob");
    let object = gas(&t, "riscv64-linux-gnu-as", &[], "a.s", ".globl f\nf:\ncall g\nret\n");
    for extra in [&["--no-relax"][..], &[]] {
        let mut args = vec!["-m", "elf64lriscv"];
        args.extend_from_slice(extra);
        args.extend(["-r", "-b", "binary"]);
        let out = t.path("blob.o");
        assert_success(&ld(&args, &[&blob], &out));
        let symbols = readelf_stdout(&["-sW"], &out);
        assert!(symbols.contains("_blob_start") && symbols.contains("_blob_size"), "{extra:?}:\n{symbols}");
        let mut args = vec!["-m", "elf64lriscv"];
        args.extend_from_slice(extra);
        args.push("-r");
        assert_success(&ld(&args, &[&object], &t.path("partial.o")));
    }
}

/// PR ld/22972: in a SPARC PIE, a hidden symbol reached both through
/// GOTDATA_OP (optimised to a GOT-relative add) and through old-style
/// GOT22/GOT10 lost the R_SPARC_RELATIVE of its GOT slot (replaced by
/// R_SPARC_NONE), depending on link order, so the GOT load read garbage.
/// Checks the upstream gotop-hidden program prints PASS in both link orders.
#[test]
fn pr_22972_sparc64_pie_mixed_gotdata_and_got_relocations() {
    if !have(&["sparc64-linux-gnu-gcc", "qemu-sparc64-static"]) {
        return;
    }
    let t = TestDir::new();
    let main = cc(
        &t,
        "sparc64-linux-gnu-gcc",
        &["-O2", "-fPIE"],
        "gotop-hidden.c",
        "#include <stdio.h>\nextern unsigned int foo (void);\n\
         __attribute__((visibility(\"hidden\"))) unsigned int var = 0xdeadbeef;\n\
         int main (void)\n{\n  if (var == foo ())\n    puts (\"PASS\");\n  return 0;\n}\n",
    );
    let got = gas(
        &t,
        "sparc64-linux-gnu-as",
        &["-64", "-K", "PIC"],
        "got-hidden64.s",
        "\t.text\n.LLGETPC0:\n\tretl\n\t add\t%o7, %l7, %l7\n\t.global foo\n\t.type foo, #function\n\t.proc 04\n\
         foo:\n\tsave %sp, -160, %sp\n\tsethi %hi(_GLOBAL_OFFSET_TABLE_-4), %l7\n\tcall .LLGETPC0\n\
         \t add %l7, %lo(_GLOBAL_OFFSET_TABLE_+4), %l7\n\tsethi %hi(var), %g1\n\tor %g1, %lo(var), %g1\n\
         \tldx [%l7+%g1], %g1\n\tld [%g1], %i0\n\tret\n\t restore\n\t.section .note.GNU-stack,\"\",@progbits\n",
    );
    for (name, inputs) in [("ab", [&main, &got]), ("ba", [&got, &main])] {
        let exe = t.path(name);
        let out = driver(&t, "sparc64-linux-gnu-gcc").arg("-pie").args(inputs).arg("-o").arg(&exe).output().unwrap();
        assert_success(&out);
        let result = qemu_run("qemu-sparc64-static", "/usr/sparc64-linux-gnu", &exe);
        assert_eq!(String::from_utf8_lossy(&result.stdout), "PASS\n", "{name}: {}", readelf_stdout(&["-rW"], &exe));
    }
}

/// PR ld/22983: with `-flto`, symbols named in a `--dynamic-list` were not
/// exported (GNU ld only honoured the list for symbols marked used).
/// Checks all four listed symbols are in .dynsym and the program runs.
#[test]
fn pr_22983_lto_dynamic_list_exports_listed_symbols() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "list.t",
        "{\nvar_attr_used_disabled;\nvar_attr_used_enabled;\nfunc_attr_used_disabled;\nfunc_attr_used_enabled;\n};\n",
    );
    write(
        &t,
        "a.c",
        "#include <stdio.h>\nint func_attr_used_disabled(int val);\nint func_attr_used_enabled(int val);\n\
         extern int var_attr_used_enabled;\nextern int var_attr_used_disabled;\n\
         int main(void) {\n printf(\"%d\\n\", var_attr_used_disabled);\n printf(\"%d\\n\", var_attr_used_enabled);\n\
         printf(\"%d\\n\", func_attr_used_disabled(1));\n\
         printf(\"%d\\n\", func_attr_used_enabled(1));\n return 0;\n}\n",
    );
    write(
        &t,
        "b.c",
        "int func_attr_used_disabled(int val) { return val + 1; }\n\
         __attribute__((used)) int func_attr_used_enabled(int val) { return val + 1; }\n\
         __attribute__((used)) int var_attr_used_enabled = 0b0101010101;\nint var_attr_used_disabled = 0b0101010101;\n",
    );
    let exe = t.path("pr22983");
    let mut command = driver(&t, "gcc");
    command.args(["-O2", "-flto", "-Wl,--dynamic-list,list.t", "a.c", "b.c", "-o"]).arg(&exe);
    assert_success(&command.output().unwrap());
    let dynsym = readelf_stdout(&["--dyn-syms", "-W"], &exe);
    let names =
        ["var_attr_used_enabled", "var_attr_used_disabled", "func_attr_used_enabled", "func_attr_used_disabled"];
    for name in names {
        assert!(dynsym.lines().any(|line| line.ends_with(&format!(" {name}"))), "{name} not exported:\n{dynsym}");
    }
    assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "341\n341\n2\n2\n");
}

/// PR ld/23000: the x86-64 lazy TLSDESC PLT entry (DT_TLSDESC_PLT), reached
/// by the indirect `call *(%rax)` of a TLS descriptor, began with `pushq`
/// instead of `endbr64`, which faults under IBT.
/// Checks the entry starts with `endbr64`, then pushes GOT+8 and jumps
/// through DT_TLSDESC_GOT.
#[test]
fn pr_23000_tlsdesc_plt_entry_starts_with_endbr64() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--64"],
        "td.s",
        "\t.text\n\t.globl get\n\t.type get,@function\nget:\n\tleaq gd@TLSDESC(%rip), %rax\n\
         \tcall *gd@TLSCALL(%rax)\n\tmovl %fs:(%rax), %eax\n\tret\n\t.section .note.GNU-stack,\"\",@progbits\n",
    );
    let library = t.path("td.so");
    assert_success(&ld(&["-shared", "-z", "lazy"], &[&object], &library));
    let entry = b26_dynamic_tag(&library, "TLSDESC_PLT");
    let descriptor_got = b26_dynamic_tag(&library, "TLSDESC_GOT");
    let got = b26_dynamic_tag(&library, "PLTGOT");
    let range = [format!("--start-address={entry:#x}"), format!("--stop-address={:#x}", entry + 16)];
    let code = objdump(&["-d", range[0].as_str(), range[1].as_str()], &library);
    let lines: Vec<&str> = code.lines().filter(|line| line.contains(":\t")).collect();
    assert!(lines.len() >= 3 && lines[0].contains("endbr64"), "{code}");
    assert!(lines[1].contains("push") && lines[1].contains(&format!("# {:x} ", got + 8)), "{code}");
    assert!(lines[2].contains("jmp") && lines[2].contains(&format!("# {descriptor_got:x} ")), "{code}");
}

/// PR ld/23123: PowerPC32 dropped the PLT relocation of a locally defined
/// ifunc when trimming PLT entries, so calls through it (gcc's
/// attr-ifunc-3/4 tests) failed.
/// Checks direct calls and a function pointer to a local ifunc work in
/// non-PIC, PIC, PIE and static ppc32 programs.
#[test]
fn pr_23123_ppc32_local_ifunc_calls_and_pointers() {
    if !have(&["powerpc-linux-gnu-gcc", "qemu-ppc-static"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "k.c",
        "#include <stdio.h>\ntypedef int F(int);\nstatic int implementation(int x) { return x + 1; }\n\
         static F *resolver(void) { return implementation; }\nint magic(int) __attribute__((ifunc(\"resolver\")));\n\
         F *volatile ptr = magic;\nint main(void) { printf(\"%d %d\\n\", magic(1), ptr(2)); return 0; }\n",
    );
    for flags in [&["-no-pie", "-fno-pic"][..], &["-no-pie", "-fPIC"], &["-pie", "-fPIE"], &["-static"]] {
        let exe = t.path("k");
        let out = driver(&t, "powerpc-linux-gnu-gcc").arg("-O2").args(flags).arg("k.c").arg("-o").arg(&exe).output();
        assert_success(&out.unwrap());
        let result = qemu_run("qemu-ppc-static", "/usr/powerpc-linux-gnu", &exe);
        assert_eq!(String::from_utf8_lossy(&result.stdout), "2 3\n", "{flags:?}");
    }
}

/// PR ld/23189: a GOT reference to a symbol defined by `HIDDEN (sym = .)` in
/// a linker script got a GLOB_DAT dynamic relocation with "bad symbol index:
/// ffffffff" in a shared object.
/// Checks the x86-64 and i386 upstream cases produce no such relocation and
/// do not export the symbol.
#[test]
fn pr_23189_hidden_script_symbol_through_got_has_no_bad_dynamic_reloc() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "pr23189.t",
        "EXTERN(_start)\nENTRY(_start)\n\nSECTIONS\n{\n  .text :\n  {\n    HIDDEN (__hidden_sym = .);\n\
         *(.text*)\n  }\n}\n",
    );
    let script = t.path("pr23189.t");
    for (arch, emulation, load) in [
        ("--64", "elf_x86_64", "movq __hidden_sym@GOTPCREL(%rip), %rax"),
        ("--32", "elf_i386", "movl __hidden_sym@GOT(%eax), %eax"),
    ] {
        let object = gas(
            &t,
            "as",
            &[arch, "-mrelax-relocations=yes"],
            &format!("pr23189{arch}.s"),
            &format!("\t.globl _start\n\t.type _start, @function\n_start:\n\t{load}\n\t.size _start, .-_start\n"),
        );
        let library = t.path("pr23189.so");
        let args = ["-shared", "-m", emulation, "-T", script.to_str().unwrap(), "--no-error-rwx-segments"];
        assert_success(&ld(&args, &[&object], &library));
        let relocs = readelf_stdout(&["-rW"], &library);
        assert!(!relocs.contains("bad symbol index") && !relocs.contains("GLOB_DAT"), "{emulation}:\n{relocs}");
        assert!(!readelf_stdout(&["--dyn-syms", "-W"], &library).contains("__hidden_sym"), "{emulation}");
    }
}

/// PR ld/23194: GOTPCRELX relaxation against a symbol versioned with
/// `.symver foo,foo@FOO` and made local by a version script crashed GNU ld
/// (segfault sorting dynamic relocations).
/// Checks the upstream x86-64 and i386 cases link, keep the GLOB_DAT for
/// `foobar@@FOO`, and need no dynamic relocation against `foo`.
#[test]
fn pr_23194_relaxed_got_reference_to_versioned_local_symbol() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "pr23194.map", "FOO {\n  global:\n    bar;\n    foobar;\n  local:\n    *;\n};\n");
    let map = t.path("pr23194.map");
    for (arch, emulation, foo_load, bar_jump) in [
        ("--64", "elf_x86_64", "movq foobar@GOTPCREL(%rip), %rax", "jmp *foo@GOTPCREL(%rip)"),
        ("--32", "elf_i386", "movl foobar@GOT(%ebx), %eax", "jmp *foo@GOT(%eax)"),
    ] {
        let object = gas(
            &t,
            "as",
            &[arch, "-mrelax-relocations=yes"],
            &format!("pr23194{arch}.s"),
            &format!(
                "\t.text\n\t.symver foo,foo@FOO\n\t.globl foo\n\t.type foo, @function\nfoo:\n\t{foo_load}\n\
                 \t.size foo, .-foo\n\t.globl bar\n\t.type bar, @function\nbar:\n\t{bar_jump}\n\t.size bar, .-bar\n\
                 \t.comm foobar,30,4\n"
            ),
        );
        let library = t.path("pr23194.so");
        let args = ["-shared", "-m", emulation, "--version-script", map.to_str().unwrap()];
        assert_success(&ld(&args, &[&object], &library));
        let relocs = readelf_stdout(&["-rW"], &library);
        let lines: Vec<&str> = relocs.lines().filter(|line| line.contains(" R_")).collect();
        assert!(lines.iter().any(|line| line.contains("GLOB_DAT") && line.contains("foobar@@FOO")), "{relocs}");
        assert!(lines.iter().all(|line| line.contains("foobar") || line.contains("RELATIVE")), "{relocs}");
    }
}

/// PR ld/23201: symbols defined by HIDDEN or PROVIDE_HIDDEN in a linker
/// script were not hidden early enough, so a GOT load of their address was
/// not relaxed and a shared object got an unneeded R_X86_64_RELATIVE.
/// Checks `-fpic` code taking such a symbol's address links into a shared
/// object with no dynamic relocations and no export.
#[test]
fn pr_23201_hidden_script_symbols_need_no_dynamic_relocs() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let source = "extern int __hidden_sym;\nint *foo(void) { return &__hidden_sym; }\n";
    let object = cc(&t, "gcc", &["-O2", "-fpic"], "x.c", source);
    for keyword in ["HIDDEN", "PROVIDE_HIDDEN"] {
        let script = t.path(&format!("{keyword}.t"));
        std::fs::write(
            &script,
            format!(
                "EXTERN(_start)\nENTRY(_start)\nSECTIONS\n{{\n  .text :\n  {{\n    {keyword} (__hidden_sym = .);\n\
                 \x20   *(.text*)\n  }}\n}}\n"
            ),
        )
        .unwrap();
        let library = t.path("libx.so");
        assert_success(&ld(&["-shared", "-T", script.to_str().unwrap()], &[&object], &library));
        let relocs = readelf_stdout(&["-rW"], &library);
        assert!(!relocs.contains("R_X86_64_"), "{keyword}:\n{relocs}");
        assert!(!readelf_stdout(&["--dyn-syms", "-W"], &library).contains("__hidden_sym"), "{keyword}");
    }
}

/// PR ld/23238: a shared object containing an STT_GNU_IFUNC symbol was not
/// marked ELFOSABI_GNU when its inputs were marked ELFOSABI_NONE.
/// Checks the output's EI_OSABI is ELFOSABI_GNU (3) for such an input.
#[test]
fn pr_23238_ifunc_output_is_marked_elfosabi_gnu() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--64"],
        "x.s",
        "\t.text\n\t.type do_it_ifunc, @function\ndo_it_ifunc:\n\tret\n\t.size do_it_ifunc, .-do_it_ifunc\n\
         \t.type resolve_do_it, @function\nresolve_do_it:\n\tleaq do_it_ifunc(%rip), %rax\n\tret\n\
         \t.size resolve_do_it, .-resolve_do_it\n\t.globl do_it\n\t.type do_it, @gnu_indirect_function\n\
         \t.set do_it,resolve_do_it\n\t.section .note.GNU-stack,\"\",@progbits\n",
    );
    // Mark the input ELFOSABI_NONE, as other producers do.
    let mut bytes = std::fs::read(&object).unwrap();
    bytes[7] = 0;
    std::fs::write(&object, bytes).unwrap();
    let library = t.path("x.so");
    assert_success(&ld(&["-shared"], &[&object], &library));
    assert!(readelf_stdout(&["--dyn-syms", "-W"], &library).contains("IFUNC"));
    assert_eq!(std::fs::read(&library).unwrap()[7], 3, "EI_OSABI must be ELFOSABI_GNU");
}

/// PR ld/23309: with the LTO plugin, `-u KeepMe` did not keep a hidden
/// symbol; `--gc-sections` discarded it.
/// Checks the upstream case keeps KeepMe, and that it is dropped without
/// `-u` (so the option is what keeps it).
#[test]
fn pr_23309_lto_undefined_option_keeps_hidden_symbol() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "pr23309.c", "int\nmain (void)\n{\n  return 0;\n}\n\nvoid\nKeepMe (void)\n{\n}\n");
    let flags = ["-O2", "-flto", "-fuse-linker-plugin", "-fvisibility=hidden", "-ffunction-sections"];
    for (option, kept) in [("-Wl,--gc-sections,-u,KeepMe", true), ("-Wl,--gc-sections", false)] {
        let exe = t.path("pr23309.exe");
        let out = driver(&t, "gcc").args(flags).arg(option).arg("pr23309.c").arg("-o").arg(&exe).output();
        assert_success(&out.unwrap());
        let symbols = nm(&[], &exe);
        assert_eq!(symbols.lines().any(|line| line.ends_with(" KeepMe")), kept, "{option}:\n{symbols}");
    }
}

/// PR ld/23425: the undefined-reference diagnostic read DWARF of an object
/// whose DW_AT_abstract_origin (DW_FORM_ref_addr) points into another
/// object's .debug_info (as GCC's LTRANS output does for early debug) and
/// printed a spurious "DWARF error: invalid abstract instance DIE ref".
/// Checks the link reports the undefined reference with its source line and
/// no DWARF error.
#[test]
fn pr_23425_undefined_reference_with_cross_object_abstract_origin() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let code = gas(
        &t,
        "as",
        &["--64"],
        "a.s",
        "\t.text\n.Ltext0:\n\t.file 1 \"a.c\"\n\t.globl main\n\t.type main, @function\nmain:\n.LFB0:\n\t.loc 1 4 0\n\
         \tcall missing\n\t.loc 1 5 0\n\tret\n.LFE0:\n\t.size main, .-main\n.Letext0:\n\
         \t.section .debug_abbrev,\"\",@progbits\n.Ldebug_abbrev0:\n\
         \t.uleb128 1\n\t.uleb128 0x11\n\t.byte 1\n\t.uleb128 0x3\n\t.uleb128 0x8\n\t.uleb128 0x11\n\t.uleb128 0x1\n\
         \t.uleb128 0x12\n\t.uleb128 0x7\n\t.uleb128 0x10\n\t.uleb128 0x17\n\t.byte 0, 0\n\
         \t.uleb128 2\n\t.uleb128 0x2e\n\t.byte 0\n\t.uleb128 0x31\n\t.uleb128 0x10\n\t.uleb128 0x11\n\t.uleb128 0x1\n\
         \t.uleb128 0x12\n\t.uleb128 0x7\n\t.byte 0, 0\n\t.byte 0\n\
         \t.section .debug_info,\"\",@progbits\n\t.long .Linfo_end - .Linfo_start\n.Linfo_start:\n\t.value 4\n\
         \t.long .Ldebug_abbrev0\n\t.byte 8\n\t.uleb128 1\n\t.string \"a.c\"\n\t.quad .Ltext0\n\
         \t.quad .Letext0 - .Ltext0\n\t.long .Ldebug_line0\n\t.uleb128 2\n\t.long early_main_die\n\t.quad .LFB0\n\
         \t.quad .LFE0 - .LFB0\n\t.byte 0\n.Linfo_end:\n\t.section .debug_line,\"\",@progbits\n.Ldebug_line0:\n\
         \t.section .note.GNU-stack,\"\",@progbits\n",
    );
    let early = gas(
        &t,
        "as",
        &["--64"],
        "b.s",
        "\t.section .debug_abbrev,\"\",@progbits\n.Ldebug_abbrev0:\n\
         \t.uleb128 1\n\t.uleb128 0x11\n\t.byte 1\n\t.uleb128 0x3\n\t.uleb128 0x8\n\t.byte 0, 0\n\
         \t.uleb128 2\n\t.uleb128 0x2e\n\t.byte 0\n\t.uleb128 0x3\n\t.uleb128 0x8\n\t.uleb128 0x3f\n\t.uleb128 0x19\n\
         \t.byte 0, 0\n\t.byte 0\n\
         \t.section .debug_info,\"\",@progbits\n\t.long .Linfo_end - .Linfo_start\n.Linfo_start:\n\t.value 4\n\
         \t.long .Ldebug_abbrev0\n\t.byte 8\n\t.uleb128 1\n\t.string \"a.c\"\n\
         \t.globl early_main_die\n\t.hidden early_main_die\nearly_main_die:\n\t.uleb128 2\n\t.string \"main\"\n\
         \t.byte 0\n.Linfo_end:\n\t.section .note.GNU-stack,\"\",@progbits\n",
    );
    let stderr = rejected(&ld(&["-m", "elf_x86_64", "-e", "main"], &[&code, &early], &t.path("x")));
    assert!(stderr.contains("undefined reference to `missing'"), "{stderr}");
    assert!(stderr.contains("a.c:4"), "{stderr}");
    assert!(!stderr.to_ascii_lowercase().contains("dwarf"), "{stderr}");
}
