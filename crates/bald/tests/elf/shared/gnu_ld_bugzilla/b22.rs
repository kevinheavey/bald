//! Batch b22: GNU ld bugzilla PRs 20060-20688 (large commons, i386 GOT forms, LTO archives, ppc64 ifunc, ARM PLT).

use super::*;

/// Parse a hex number with or without a `0x` prefix.
fn b22_hex(text: &str) -> u64 {
    u64::from_str_radix(text.trim().trim_start_matches("0x"), 16).unwrap()
}

/// The value `nm` reports for `name` in `image`.
fn b22_symbol(image: &Path, name: &str) -> u64 {
    nm(&[], image)
        .lines()
        .find_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            (fields.len() == 3 && fields[2] == name).then(|| b22_hex(fields[0]))
        })
        .unwrap_or_else(|| panic!("no symbol {name} in {}", image.display()))
}

/// `(address, file offset, size, type, flags)` of section `name` from `readelf -SW`.
fn b22_sections(image: &Path) -> Vec<(String, String, u64, u64, u64, String)> {
    readelf_stdout(&["-SW"], image)
        .lines()
        .filter_map(|line| {
            let rest = line.trim_start().strip_prefix('[')?.split_once(']')?.1;
            let fields: Vec<&str> = rest.split_whitespace().collect();
            if fields.len() < 9 || u64::from_str_radix(fields[2], 16).is_err() {
                return None;
            }
            // Name Type Address Off Size ES [Flg] Lk Inf Al
            let flags = if fields.len() >= 10 { fields[6].to_owned() } else { String::new() };
            Some((
                fields[0].to_owned(),
                fields[1].to_owned(),
                b22_hex(fields[2]),
                b22_hex(fields[3]),
                b22_hex(fields[4]),
                flags,
            ))
        })
        .collect()
}

/// The `len` bytes of `image` loaded at virtual address `at`.
fn b22_bytes_at(image: &Path, at: u64, len: u64) -> Vec<u8> {
    let (_, _, addr, off, _, _) = b22_sections(image)
        .into_iter()
        .find(|(_, kind, addr, _, size, flags)| {
            kind != "NOBITS" && flags.contains('A') && (*addr..addr + size).contains(&at)
        })
        .unwrap_or_else(|| panic!("no section holds {at:#x} in {}", image.display()));
    let bytes = std::fs::read(image).unwrap();
    let start = (off + at - addr) as usize;
    bytes[start..start + len as usize].to_vec()
}

/// The instructions of `function` in `objdump -dw` output: `(address, bytes)`.
fn b22_instructions(disassembly: &str, function: &str) -> Vec<(u64, Vec<u8>)> {
    let header = format!("<{function}>:");
    disassembly
        .lines()
        .skip_while(|line| !line.ends_with(&header))
        .skip(1)
        .take_while(|line| !line.trim().is_empty())
        .filter_map(|line| {
            let mut columns = line.split('\t');
            let address = b22_hex(columns.next()?.trim().trim_end_matches(':'));
            let bytes = columns.next()?.split_whitespace().map(|byte| u8::from_str_radix(byte, 16).unwrap()).collect();
            Some((address, bytes))
        })
        .collect()
}

/// PR ld/20093: GNU ld relaxed `movq foo@GOTPCREL(%rip), %rax` against a
/// symbol in `.lbss` (`.largecomm`) to `mov $foo, %rax` and then failed with
/// "relocation truncated to fit: R_X86_64_32S" in a static link.
/// Checks static and PIE links of three 1 GiB large commons succeed and every
/// load yields its symbol's address, whichever form the linker chose.
#[test]
fn pr_20093_gotpcrel_load_of_large_common() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--64"],
        "lea.s",
        "\t.largecomm foo1,1073741824,32\n\t.largecomm foo2,1073741824,32\n\t.largecomm foo3,1073741824,32\n\
         \t.text\n\t.globl _start\n\t.type _start, @function\n_start:\n\
         \tmovq foo1@GOTPCREL(%rip), %rax\n\tmovq foo2@GOTPCREL(%rip), %rax\n\tmovq foo3@GOTPCREL(%rip), %rax\n\
         \tret\n",
    );
    for (name, args) in [("static", &["-m", "elf_x86_64"][..]), ("pie", &["-m", "elf_x86_64", "-pie"])] {
        let exe = t.path(name);
        assert_success(&ld(args, &[&object], &exe));
        let code = b22_instructions(&objdump(&["-dw"], &exe), "_start");
        for (index, symbol) in ["foo1", "foo2", "foo3"].into_iter().enumerate() {
            let (address, bytes) = &code[index];
            assert_eq!(bytes.len(), 7, "{name}: {bytes:x?}");
            let field = u32::from_le_bytes(bytes[3..7].try_into().unwrap()) as i32 as i64;
            let next = address.wrapping_add(7).wrapping_add(field as u64);
            let value = match bytes[..3] {
                [0x48, 0xc7, 0xc0] => field as u64,
                [0x48, 0x8d, 0x05] => next,
                [0x48, 0x8b, 0x05] => u64::from_le_bytes(b22_bytes_at(&exe, next, 8).try_into().unwrap()),
                _ => panic!("{name}: unexpected form for {symbol}: {bytes:x?}"),
            };
            assert_eq!(value, b22_symbol(&exe, symbol), "{name}: {symbol} via {bytes:x?}");
        }
    }
}

/// PR ld/20117: GNU ld converted R_386_GOT32 in `movl $foo@GOT, %ebp` as if
/// it were a GOT load, rewriting the byte before the immediate (here the
/// displacement of a preceding `jmp`).
/// Checks the `jmp` bytes survive and the `mov $imm, %ebp` stays a move of
/// the GOT offset.
#[test]
fn pr_20117_i386_mov_imm_got32_is_not_converted() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--32"],
        "got.s",
        "\t.comm DEBUGLEVEL,4,4\n\t.text\n\t.globl _start\n\t.type _start, @function\n_start:\n\
         \t.byte 0xeb, 0x8b\n\tmovl $DEBUGLEVEL@GOT, %ebp\n",
    );
    let exe = t.path("got");
    assert_success(&ld(&["-m", "elf_i386"], &[&object], &exe));
    let code = b22_instructions(&objdump(&["-dw"], &exe), "_start");
    assert_eq!(code[0].1, [0xeb, 0x8b], "{code:x?}");
    assert_eq!(code[1].1.len(), 5, "{code:x?}");
    assert_eq!(code[1].1[0], 0xbd, "{code:x?}");
    let offset = u32::from_le_bytes(code[1].1[1..5].try_into().unwrap()) as i32 as i64;
    let got = b22_symbol(&exe, "_GLOBAL_OFFSET_TABLE_").wrapping_add(offset as u64);
    let slot = u32::from_le_bytes(b22_bytes_at(&exe, got, 4).try_into().unwrap());
    assert_eq!(u64::from(slot), b22_symbol(&exe, "DEBUGLEVEL"), "GOT slot at {got:#x}");
}

/// PR ld/20244: GNU ld resolved `movl $0, bar@GOT` and `cmpl $0, foo@GOT`
/// (no base register) in a non-PIC i386 executable to the GOT offset
/// (0xfffffff8) instead of the GOT slot's absolute address.
/// Checks a static i386 program that compares and stores through such
/// operands runs correctly.
#[test]
fn pr_20244_i386_op_imm_on_got_operand() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--32"],
        "got.s",
        "\t.data\n\t.type bar, @object\nbar:\n\t.byte 1\n\t.globl foo\n\t.type foo, @object\nfoo:\n\t.byte 1\n\
         \t.text\n\t.globl _start\n\t.type _start, @function\n_start:\n\
         \tcmpl $0, foo@GOT\n\tje 1f\n\tmovl $0, bar@GOT\n\tcmpl $0, bar@GOT\n\tjne 1f\n\tmovl $bar@GOT, %ecx\n\
         \tmovl $0, %ebx\n\tmovl $1, %eax\n\tint $0x80\n1:\tmovl $1, %ebx\n\tmovl $1, %eax\n\tint $0x80\n",
    );
    let exe = t.path("got");
    assert_success(&ld(&["-m", "elf_i386"], &[&object], &exe));
    let ran = run(&exe);
    assert_eq!(ran.status.code(), Some(0), "{ran:?}");
}

/// PR ld/20515: an i386 PIC object branching to a local IFUNC with
/// R_386_PC32 (not via the PLT, which needs %ebx) was linked into a shared
/// library that crashed; GNU ld now rejects it.
/// Checks the link fails with an ordinary diagnostic naming the IFUNC.
#[test]
fn pr_20515_i386_pc32_call_to_ifunc_in_shared_library_is_rejected() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--32"],
        "ifunc.s",
        "\t.text\n\t.globl bar\n\t.type bar, @function\nbar:\n\tjmp foo\n\t.size bar, .-bar\n\
         \t.hidden foo\n\t.type foo, %gnu_indirect_function\n\t.globl foo\nfoo:\n\tret\n\t.size foo, .-foo\n",
    );
    let stderr = rejected(&ld(&["-m", "elf_i386", "-shared"], &[&object], &t.path("libifunc.so")));
    assert!(stderr.contains("foo") && stderr.contains("IFUNC"), "{stderr}");
}

/// PR ld/20402: in `-pie` GNU ld turned R_AARCH64_ABS64 against a hidden
/// SHN_ABS symbol into R_AARCH64_RELATIVE, so the loaded value moved with
/// the load address.
/// Checks absolute symbols (from a script and from `--defsym`) are stored
/// as-is with no RELATIVE relocation, on AArch64 and x86-64.
#[test]
fn pr_20402_pie_absolute_symbol_gets_no_relative_reloc() {
    if !have(&["aarch64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "aarch64-linux-gnu-as", &[], "abs.s", "\t.text\n\t.quad foo, bar\n");
    write(&t, "abs.lds", "HIDDEN(foo = ABSOLUTE(0xff00ff11ff22ff33));\nbar = ABSOLUTE(0xff44ff55ff66ff77);\n");
    let script = t.path("abs.lds");
    let exe = t.path("abs");
    assert_success(&ld(&["-m", "aarch64linux", "-pie", "-T", script.to_str().unwrap()], &[&object], &exe));
    let relocs = readelf_stdout(&["-rW"], &exe);
    assert!(!relocs.contains("RELATIVE"), "{relocs}");
    let text = objdump(&["-s", "-j", ".text"], &exe);
    assert!(text.contains("33ff22ff 11ff00ff 77ff66ff 55ff44ff"), "{text}");

    let defsym = ["-pie", "--defsym", "foo=0x1", "--defsym", "bar=0x2", "-z", "notext"];
    let mut inputs = vec![(
        "aarch64linux",
        gas(
            &t,
            "aarch64-linux-gnu-as",
            &[],
            "a64.s",
            "\t.text\n\t.global _start\n\t.hidden foo\n_start:\n\t.xword foo\n\t.xword bar\n",
        ),
    )];
    if elf_x86_64_host() {
        inputs.push((
            "elf_x86_64",
            gas(
                &t,
                "as",
                &["--64"],
                "x64.s",
                "\t.text\n\t.globl _start\n\t.hidden foo\n_start:\n\t.quad foo\n\t.quad bar\n",
            ),
        ));
    }
    for (emulation, object) in inputs {
        let exe = t.path(&format!("defsym-{emulation}"));
        let mut args = vec!["-m", emulation];
        args.extend(defsym);
        assert_success(&ld(&args, &[&object], &exe));
        let relocs = readelf_stdout(&["-rW"], &exe);
        assert!(!relocs.contains("RELATIVE"), "{emulation}: {relocs}");
        let start = b22_symbol(&exe, "_start");
        assert_eq!(b22_bytes_at(&exe, start, 16), [1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], "{emulation}");
    }
}

/// PR ld/20428: a branch (`bne main`) in a non-executable section made
/// ppc64 GNU ld dereference a NULL stub group and segfault.
/// Checks the link succeeds and the branch in `.rodata` reaches `main`.
#[test]
fn pr_20428_ppc64_branch_in_non_exec_section() {
    if !have(&["powerpc64le-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let main =
        gas(&t, "powerpc64le-linux-gnu-as", &[], "main.s", ".text\n.global main\n.type main,@function\nmain:\n\tblr\n");
    let foo = gas(
        &t,
        "powerpc64le-linux-gnu-as",
        &[],
        "foo.s",
        ".section \".rodata\",\"a\"\n.global foo\nfoo:\n\tbne main\n",
    );
    let exe = t.path("test");
    no_crash(&ld(&["-m", "elf64lppc", "-e", "main"], &[&main, &foo], &exe));
    assert!(exe.exists());
    let from = b22_symbol(&exe, "foo");
    let offset = b22_symbol(&exe, "main").wrapping_sub(from);
    let word = u32::from_le_bytes(b22_bytes_at(&exe, from, 4).try_into().unwrap());
    assert_eq!(word, 0x4082_0000 | (offset as u32 & 0xfffc), "bne at {from:#x}");
}

/// PR ld/20513: a symbol defined in an SHF_EXCLUDE section clashed with the
/// same symbol in an ordinary section ("multiple definition of `main'");
/// excluded sections are dropped from final links, so their symbols must
/// not take part. `-r` keeps them, so there the clash is real.
/// Checks executables and shared libraries link in both orders without the
/// excluded section, and `-r` reports the duplicate.
#[test]
fn pr_20513_symbols_in_excluded_sections_do_not_clash() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let names = "\t.type start,\"function\"\n\t.global start\nstart:\n\
                 \t.type _start,\"function\"\n\t.global _start\n_start:\n\
                 \t.type __start,\"function\"\n\t.global __start\n__start:\n\
                 \t.type main,\"function\"\n\t.global main\nmain:\n";
    let kept = gas(
        &t,
        "as",
        &[],
        "a.s",
        &format!(
            "\t.section .text.startup,\"ax\",\"progbits\"\n{names}\
             \t.type _main,\"function\"\n\t.global _main\n_main:\n\t.long 0\n"
        ),
    );
    let excluded =
        gas(&t, "as", &[], "b.s", &format!("\t.section .text.exclude,\"axe\",\"progbits\"\n{names}\t.long 0\n"));
    for (order, inputs) in [("ab", [&kept, &excluded]), ("ba", [&excluded, &kept])] {
        for (kind, args) in [("exe", &[][..]), ("so", &["-shared"])] {
            let out = t.path(&format!("{order}.{kind}"));
            assert_success(&ld(args, &[inputs[0].as_path(), inputs[1].as_path()], &out));
            let sections = readelf_stdout(&["-SW"], &out);
            assert!(!sections.contains(".text.exclude"), "{order} {kind}:\n{sections}");
        }
        let stderr =
            rejected(&ld(&["-r"], &[inputs[0].as_path(), inputs[1].as_path()], &t.path(&format!("{order}.o"))));
        assert!(stderr.contains("main"), "{stderr}");
    }
}

/// PR ld/20528: `ld -r` merged an SHF_EXCLUDE `.text.startup` with an
/// ordinary one, so the excluded code (or the flag) leaked into the result.
/// Checks `-r` keeps two `.text.startup` sections, one with and one without
/// SHF_EXCLUDE, in both input orders.
#[test]
fn pr_20528_relocatable_keeps_excluded_section_separate() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let plain = gas(
        &t,
        "as",
        &[],
        "x.s",
        "\t.section .text.startup,\"ax\",%progbits\n\t.globl main\n\t.type main, %function\nmain:\n\t.byte 0\n",
    );
    let excluded = gas(
        &t,
        "as",
        &[],
        "y.s",
        "\t.section .text.startup,\"axe\",%progbits\n\t.globl main1\n\t.type main1, %function\nmain1:\n\t.byte 0\n",
    );
    for (name, inputs) in [("xy.o", [&plain, &excluded]), ("yx.o", [&excluded, &plain])] {
        let out = t.path(name);
        assert_success(&ld(&["-r"], &[inputs[0].as_path(), inputs[1].as_path()], &out));
        let mut flags: Vec<String> = b22_sections(&out)
            .into_iter()
            .filter(|section| section.0 == ".text.startup")
            .map(|section| section.5)
            .collect();
        flags.sort();
        assert_eq!(flags, ["AX", "AXE"], "{name}:\n{}", readelf_stdout(&["-SW"], &out));
    }
}

/// PR ld/20535: GNU ld did not expand `$ORIGIN` in a needed library's
/// DT_RUNPATH when looking for its own DT_NEEDED entries, so linking against
/// `dsos/libdso2.so` (runpath `$ORIGIN`) failed to find `libdso1.so`.
/// Checks the link finds it without `-rpath-link` and the program runs.
#[test]
fn pr_20535_origin_in_needed_library_runpath() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    std::fs::create_dir(t.path("dsos")).unwrap();
    write(&t, "dso1.c", "void fun1(void) {}\n");
    write(&t, "dso2.c", "void fun1(void);\nvoid fun2(void) { fun1(); }\n");
    write(&t, "main.c", "void fun2(void);\nint main(void) { fun2(); return 0; }\n");
    let out = driver(&t, "gcc").args(["-shared", "-fPIC", "-o", "dsos/libdso1.so", "dso1.c"]).output().unwrap();
    assert_success(&out);
    let out = driver(&t, "gcc")
        .args(["-shared", "-fPIC", "-o", "dsos/libdso2.so", "-Wl,-soname,libdso2.so", "-Wl,-rpath=$ORIGIN", "dso2.c"])
        .args(["-Ldsos", "-ldso1"])
        .output()
        .unwrap();
    assert_success(&out);
    let out = driver(&t, "gcc").args(["-Wl,-rpath=$ORIGIN/dsos", "main.c", "dsos/libdso2.so", "-o", "main"]).output();
    let stderr = assert_success(&out.unwrap());
    assert!(!stderr.contains("not found"), "{stderr}");
    assert_eq!(run(&t.path("main")).status.code(), Some(0));
}

/// PR ld/20537: GCC always passes `--eh-frame-hdr`, and there was no way to
/// turn it off (wanted for third-party objects with overlapping FDEs); GNU
/// ld added `--no-eh-frame-hdr`.
/// Checks the option is accepted after the driver's `--eh-frame-hdr` and
/// drops `.eh_frame_hdr` and PT_GNU_EH_FRAME.
#[test]
fn pr_20537_no_eh_frame_hdr_option() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "m.c", "int main(void) { return 3; }\n");
    assert_success(&driver(&t, "gcc").args(["m.c", "-o", "with"]).output().unwrap());
    assert!(readelf_stdout(&["-lW"], &t.path("with")).contains("GNU_EH_FRAME"));
    assert_success(&driver(&t, "gcc").args(["m.c", "-Wl,--no-eh-frame-hdr", "-o", "without"]).output().unwrap());
    let exe = t.path("without");
    assert!(!readelf_stdout(&["-lW"], &exe).contains("GNU_EH_FRAME"));
    assert!(!readelf_stdout(&["-SW"], &exe).contains(".eh_frame_hdr"));
    assert_eq!(run(&exe).status.code(), Some(3));
}

/// PR ld/20159: an executable's regular definition of a function that a
/// shared library references by version (there an IFUNC, `bar@@BAR`) was
/// not merged with the versioned symbol, so the library bound to its own
/// IFUNC instead of the executable's definition.
/// Checks the executable's `bar` is exported and preempts the library's.
#[test]
fn pr_20159_regular_definition_preempts_versioned_ifunc() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "bar.c",
        "#include <stdio.h>\nstatic void ok(void) { printf(\"IFUNC\\n\"); }\n\
         static void (*get_bar(void))(void) { return ok; }\nvoid bar(void) __attribute__((ifunc(\"get_bar\")));\n",
    );
    write(&t, "bar.v", "BAR {\nglobal:\n  bar;\nlocal:\n  *;\n};\n");
    write(&t, "foo.c", "extern void bar(void);\nvoid foo(void) { bar(); }\n");
    write(&t, "main.c", "extern void foo(void);\nint main(void) { foo(); return 0; }\n");
    write(&t, "ok.c", "#include <stdio.h>\nvoid bar(void) { printf(\"PASS\\n\"); }\n");
    let steps: [&[&str]; 3] = [
        &["-fPIC", "-shared", "bar.c", "-Wl,--version-script=bar.v", "-o", "libbar.so"],
        &["-fPIC", "-shared", "foo.c", "libbar.so", "-o", "libfoo.so"],
        &["main.c", "ok.c", "libfoo.so", "libbar.so", "-o", "main"],
    ];
    for args in steps {
        assert_success(&driver(&t, "gcc").args(args).output().unwrap());
    }
    let exe = t.path("main");
    let dynsyms = readelf_stdout(&["--dyn-syms", "-W"], &exe);
    assert!(dynsym_defines(&dynsyms, "bar"), "{dynsyms}");
    let ran = run_with_library_path(&exe, t.dir.path());
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "PASS\n", "{ran:?}");
}

/// PR ld/20060: with `--gc-sections`, ppc64 GNU ld forced
/// `__tls_get_addr_opt` local before setting up its TLS call optimisation
/// and failed the link of a general-dynamic TLS shared library.
/// Checks such a `--gc-sections` link against a library defining
/// `__tls_get_addr_opt` succeeds, and a gc'd TLS library and program run.
#[test]
fn pr_20060_ppc64_gc_sections_tls_get_addr_opt() {
    if !have(&["powerpc64le-linux-gnu-as", "powerpc64le-linux-gnu-gcc", "qemu-ppc64le-static"]) {
        return;
    }
    let t = TestDir::new();
    let dll = gas(
        &t,
        "powerpc64le-linux-gnu-as",
        &["-a64"],
        "tlsdll.s",
        "\t.abiversion 2\n\t.global __tls_get_addr,__tls_get_addr_opt,gd,ld\n\
         \t.type __tls_get_addr,@function\n\t.type __tls_get_addr_opt,@function\n\t.text\n\
         __tls_get_addr:\n__tls_get_addr_opt:\n\tblr\n\t.size __tls_get_addr,. - __tls_get_addr\n\
         \t.size __tls_get_addr_opt,. - __tls_get_addr_opt\n\t.section \".tbss\",\"awT\",@nobits\n\t.p2align 3\n\
         gd:\t.space 8\n\t.section \".tdata\",\"awT\",@progbits\n\t.p2align 2\nld:\t.long 0xc0ffee\n",
    );
    write(&t, "tlsdll.ver", "GLIBC_2.3 {\n  __tls_get_addr;\n};\nGLIBC_2.22 {\n  __tls_get_addr_opt;\n} GLIBC_2.3;\n");
    let version = t.path("tlsdll.ver");
    let lib = t.path("tlsdll.so");
    assert_success(&ld(&["-m", "elf64lppc", "-shared", "--version-script", version.to_str().unwrap()], &[&dll], &lib));
    let user = gas(
        &t,
        "powerpc64le-linux-gnu-as",
        &["-a64"],
        "tlsopt5.s",
        " .globl _start\n .weak aaaaa\n_start:\n .cfi_startproc\n addi 3,2,gd@got@tlsgd\n\
          bl __tls_get_addr(gd@tlsgd)\n nop\n bl aaaaa\n nop\n .cfi_endproc\n",
    );
    let out = t.path("tlsopt5.so");
    assert_success(&ld(&["-m", "elf64lppc", "-shared", "--gc-sections"], &[&user, &lib], &out));
    let relocs = readelf_stdout(&["-rW"], &out);
    assert!(relocs.contains("__tls_get_addr"), "{relocs}");

    write(&t, "l.c", "__thread int tv = 7;\nint get(void) { return tv; }\n");
    write(&t, "m.c", "int get(void);\nint main(void) { return get() == 7 ? 0 : 1; }\n");
    let gc = ["-O2", "-ffunction-sections", "-fdata-sections", "-Wl,--gc-sections"];
    let out =
        driver(&t, "powerpc64le-linux-gnu-gcc").args(gc).args(["-fPIC", "-shared", "l.c", "-o", "libl.so"]).output();
    assert_success(&out.unwrap());
    let rpath = format!("-Wl,-rpath,{}", t.dir.path().display());
    let out =
        driver(&t, "powerpc64le-linux-gnu-gcc").args(gc).args(["m.c", "libl.so", rpath.as_str(), "-o", "m"]).output();
    assert_success(&out.unwrap());
    let ran = qemu_run("qemu-ppc64le-static", "/usr/powerpc64le-linux-gnu", &t.path("m"));
    assert_eq!(ran.status.code(), Some(0), "{}", String::from_utf8_lossy(&ran.stderr));
}

/// PR ld/20519: ppc64 GNU ld counted the dynamic relocs of a weak symbol and
/// its strong alias (weakdef) inconsistently and aborted in
/// ppc64_elf_relocate_section on a `-pie` link; the follow-up covered a
/// hidden undefined weak symbol.
/// Checks a PIE with pointers to a weak alias, its target and a hidden
/// undefined weak runs, and a shared library gets no dynamic reloc for the
/// hidden undefined weak.
#[test]
fn pr_20519_ppc64_weak_alias_and_hidden_undefweak_dyn_relocs() {
    if !have(&["powerpc64le-linux-gnu-gcc", "qemu-ppc64le-static"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "a.c",
        "int real_var = 5;\nextern int weak_var __attribute__((weak, alias(\"real_var\")));\n\
         extern int hidden_undef __attribute__((weak, visibility(\"hidden\")));\n\
         int *ptrs[] = { &weak_var, &real_var, &hidden_undef };\n\
         int main(void) {\n  if (ptrs[0] != ptrs[1] || *ptrs[0] != 5 || ptrs[2] != 0) return 1;\n\
           return weak_var == 5 ? 0 : 2;\n}\n",
    );
    let compiler = "powerpc64le-linux-gnu-gcc";
    assert_success(&driver(&t, compiler).args(["-O2", "-fPIE", "-pie", "a.c", "-o", "a"]).output().unwrap());
    let ran = qemu_run("qemu-ppc64le-static", "/usr/powerpc64le-linux-gnu", &t.path("a"));
    assert_eq!(ran.status.code(), Some(0), "{}", String::from_utf8_lossy(&ran.stderr));
    assert_success(&driver(&t, compiler).args(["-O2", "-fPIC", "-shared", "a.c", "-o", "a.so"]).output().unwrap());
    let relocs = readelf_stdout(&["-rW"], &t.path("a.so"));
    assert!(!relocs.contains("hidden_undef"), "{relocs}");
}

/// PR ld/20608: a Thumb `b.w` (R_ARM_THM_JUMP24) to a PLT entry that was in
/// range of the entry's ARM code but not of its Thumb `bx pc` prologue got
/// no stub, and GNU ld reported "relocation truncated to fit".
/// Checks Thumb branches placed at every 2-byte step across 16 MiB from the
/// PLT link and reach the shared library's function under qemu.
#[test]
fn pr_20608_arm_thumb_jump24_to_plt_at_range_limit() {
    if !have(&["arm-linux-gnueabihf-gcc", "arm-linux-gnueabihf-as", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    let compiler = "arm-linux-gnueabihf-gcc";
    write(&t, "shared.c", "int func(void) { return 42; }\n");
    let out = driver(&t, compiler).args(["-shared", "-fPIC", "shared.c", "-o", "libshared.so"]).output();
    assert_success(&out.unwrap());
    cc(
        &t,
        compiler,
        &[],
        "main.c",
        "#include <stdio.h>\nint func2(void);\nint main(void) { printf(\"%d\\n\", func2()); return 0; }\n",
    );
    let build = |pad: u64| {
        let source = format!(
            "\t.eabi_attribute 28, 1\n\t.syntax unified\n\t.thumb\n\t.text\n\t.global func2\n\t.type func2,%function\n\
             \t.thumb_func\nfunc2:\n\tb.w after\n\t.space {pad}\nafter:\n\tb.w func\n"
        );
        let object = gas(&t, "arm-linux-gnueabihf-as", &[], "space.s", &source);
        let out = driver(&t, compiler)
            .args(["-shared", "-nostdlib", "-o", "libt.so"])
            .arg(&object)
            .arg("libshared.so")
            .output();
        assert_success(&out.unwrap());
        let lib = t.path("libt.so");
        let plt = b22_sections(&lib).into_iter().find(|section| section.0 == ".plt").expect("no .plt").2;
        b22_symbol(&lib, "after") as i64 - plt as i64
    };
    let probe = build(16);
    let out = driver(&t, compiler).args(["main.o", "-L.", "-lt", "-lshared", "-o", "main"]).output();
    assert_success(&out.unwrap());
    for distance in (0..=40i64).step_by(2).map(|extra| (1 << 24) - 8 + extra) {
        let pad = (16 + distance - probe) as u64;
        assert_eq!(build(pad), distance);
        let ran = Command::new("qemu-arm-static")
            .args(["-L", "/usr/arm-linux-gnueabihf"])
            .arg(t.path("main"))
            .env("LD_LIBRARY_PATH", t.dir.path())
            .output()
            .unwrap();
        assert_eq!(String::from_utf8_lossy(&ran.stdout), "42\n", "branch {distance:#x} past .plt: {ran:?}");
    }
    std::fs::remove_file(t.path("libt.so")).unwrap();
    std::fs::remove_file(t.path("space.o")).unwrap();
}

/// PR ld/20636: `ld -r --whole-archive` of ARM objects where a text section
/// with unwind info is followed by code without it (glibc's unwind-resume,
/// find_exidx, aeabi_unwind_cpp_pr1) wrote more `.ARM.exidx` relocations
/// than it had allocated hashes for and segfaulted.
/// Checks the partial link succeeds for every archive order, each exidx
/// entry keeps its R_ARM_PREL31, and the result links into a working
/// program.
#[test]
fn pr_20636_arm_relocatable_link_exidx_relocations() {
    if !have(&["arm-linux-gnueabihf-as", "arm-linux-gnueabihf-gcc", "ar", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    let header = "\t.eabi_attribute 28, 1\n\t.syntax unified\n\t.arm\n";
    let unwound = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "r1.s",
        &format!(
            "{header}\t.section .text.unlikely,\"ax\",%progbits\n\t.align 2\n\t.global cold\n\t.type cold,%function\n\
             cold:\n\t.fnstart\n\tpush {{r4, lr}}\n\t.save {{r4, lr}}\n\tadd r0, r0, #1\n\tpop {{r4, pc}}\n\t.fnend\n\
             \t.text\n\t.align 2\n\t.global warm\n\t.type warm,%function\nwarm:\n\t.fnstart\n\tpush {{r4, lr}}\n\
             \t.save {{r4, lr}}\n\tbl cold\n\tpop {{r4, pc}}\n\t.fnend\n"
        ),
    );
    let plain = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "r2.s",
        &format!(
            "{header}\t.text\n\t.align 2\n\t.global plain\n\t.type plain,%function\nplain:\n\tadd r0, r0, #3\n\tbx lr\n"
        ),
    );
    let personality = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "r3.s",
        &format!(
            "{header}\t.text\n\t.align 2\n\t.global __aeabi_unwind_cpp_pr0\n\t.hidden __aeabi_unwind_cpp_pr0\n\
             \t.type __aeabi_unwind_cpp_pr0,%function\n__aeabi_unwind_cpp_pr0:\n\tbx lr\n"
        ),
    );
    write(
        &t,
        "main.c",
        "#include <stdio.h>\nint warm(int);\nint plain(int);\n\
                         int main(void) { printf(\"%d %d\\n\", warm(41), plain(39)); return 0; }\n",
    );
    let orders = [[&unwound, &plain, &personality], [&plain, &personality, &unwound], [&personality, &unwound, &plain]];
    for (index, order) in orders.into_iter().enumerate() {
        let archive = t.path(&format!("lib{index}.a"));
        checked(Command::new("ar").arg("rc").arg(&archive).args(order));
        let merged = t.path(&format!("merged{index}.o"));
        assert_success(&ld(&["-r", "--whole-archive"], &[&archive], &merged));
        let relocs = readelf_stdout(&["-rW"], &merged);
        for (name, kind, _, _, size, _) in b22_sections(&merged) {
            if kind != "ARM_EXIDX" {
                continue;
            }
            let table = relocs
                .split("Relocation section '")
                .find(|table| table.starts_with(&format!(".rel{name}'")))
                .unwrap_or_else(|| panic!("no relocations for {name}:\n{relocs}"));
            for entry in (0..size).step_by(8) {
                let prel31 = table
                    .lines()
                    .filter(|line| line.contains("R_ARM_PREL31"))
                    .any(|line| line.split_whitespace().next().map(b22_hex) == Some(entry));
                assert!(prel31, "order {index}: {name}+{entry:#x} has no R_ARM_PREL31:\n{relocs}");
            }
        }
        let exe = t.path(&format!("main{index}"));
        let out = driver(&t, "arm-linux-gnueabihf-gcc").arg("main.c").arg(&merged).arg("-o").arg(&exe).output();
        assert_success(&out.unwrap());
        let ran = qemu_run("qemu-arm-static", "/usr/arm-linux-gnueabihf", &exe);
        assert_eq!(String::from_utf8_lossy(&ran.stdout), "42 42\n", "order {index}: {ran:?}");
    }
}

/// PR ld/20103: during the archive rescan after LTO, GNU ld offered an IR
/// archive member it had not loaded (`dead`, needed only by code generated
/// from a later archive) to the plugin again and segfaulted.
/// Checks the thin-LTO link with archives in the wrong order fails cleanly
/// with an undefined `dead`, the fat-LTO one links from the object code, and
/// the grouped link runs.
#[test]
fn pr_20103_lto_archive_rescan_after_all_symbols_read() {
    if !elf_x86_64_host() || !have(&["gcc", "gcc-ar"]) {
        return;
    }
    let t = TestDir::new();
    let sources = [
        ("a", "void live();\nint main() { live(); return 0; }\n"),
        ("b", "void dead() {}\n"),
        ("c", "extern void dead();\nvoid live() { dead(); }\n"),
    ];
    for (kind, fat) in [("thin", "-fno-fat-lto-objects"), ("fat", "-ffat-lto-objects")] {
        for (name, source) in sources {
            let object = cc(&t, "gcc", &["-O2", "-flto", fat], &format!("{kind}{name}.c"), source);
            checked(Command::new("gcc-ar").arg("rcs").arg(t.path(&format!("{kind}{name}.a"))).arg(&object));
        }
        let archives = [format!("{kind}a.a"), format!("{kind}b.a"), format!("{kind}c.a")];
        let out = driver(&t, "gcc").args(["-O2", "-flto", "-o", "x"]).args(&archives).output().unwrap();
        if kind == "thin" {
            let stderr = rejected(&out);
            assert!(stderr.contains("dead"), "{stderr}");
        } else {
            assert_success(&out);
        }
        let exe = t.path(&format!("{kind}-group"));
        let out = driver(&t, "gcc")
            .args(["-O2", "-flto", "-Wl,--start-group"])
            .args(&archives)
            .arg("-Wl,--end-group")
            .arg("-o")
            .arg(&exe)
            .output();
        assert_success(&out.unwrap());
        assert_eq!(run(&exe).status.code(), Some(0));
    }
}

/// PR ld/20104: with clang LTO archives that also share a `dummy.o` member,
/// GNU ld rejected the archive holding `dead` with "error adding symbols:
/// File format not recognized" instead of resolving or reporting `dead`.
/// Checks the misordered link reports an undefined `dead` and the ordered
/// one runs.
#[test]
fn pr_20104_llvm_lto_archives_with_shared_member_name() {
    if !elf_x86_64_host() || !clang_llvmgold_available() || !have(&["clang", "llvm-ar"]) {
        return;
    }
    let t = TestDir::new();
    let flags = ["-O2", "-flto"];
    let dummy = cc(&t, "clang", &flags, "dummy.c", "void dummy() {}\n");
    let members = [
        ("main", "void live();\nint main() { live(); return 0; }\n"),
        ("dead", "void dead() {}\n"),
        ("live", "extern void dead();\nvoid live() { dead(); }\n"),
    ];
    for (name, source) in members {
        let object = cc(&t, "clang", &flags, &format!("{name}.c"), source);
        checked(Command::new("llvm-ar").arg("rcs").arg(t.path(&format!("{name}.a"))).arg(&dummy).arg(&object));
    }
    let out = driver(&t, "clang").args(flags).args(["-o", "bad", "main.a", "dead.a", "live.a"]).output().unwrap();
    let stderr = rejected(&out);
    assert!(stderr.contains("dead") && !stderr.contains("format"), "{stderr}");
    let out = driver(&t, "clang").args(flags).args(["-o", "good", "main.a", "live.a", "dead.a"]).output().unwrap();
    assert_success(&out);
    assert_eq!(run(&t.path("good")).status.code(), Some(0));
}

/// PR ld/20070: GNU ld gave LLVMgold resolutions for symbols defined and
/// referenced only within IR archive members as if they were undefined,
/// and LLVMgold aborted with "Unexpected resolution" (an EDK2 `-flto
/// --gc-sections -q` link of grouped archives).
/// Checks such a grouped clang LTO link at -O0 and -O2 runs.
#[test]
fn pr_20070_llvm_lto_grouped_archives_ir_only_symbols() {
    if !elf_x86_64_host() || !clang_llvmgold_available() || !have(&["clang", "llvm-ar"]) {
        return;
    }
    let t = TestDir::new();
    let sources = [
        (
            "a",
            "extern const char *text;\nint func(void);\n\
             int main(void) { return func() == 42 && text[0] == 'o' ? 0 : 1; }\n",
        ),
        (
            "b",
            "int retval = 41;\nint helper(void) { return 1; }\n__attribute__((weak)) int weakdef(void) { return 0; }\n\
             int func(void) { return retval + helper() + weakdef(); }\n",
        ),
        ("c", "const char *text = \"ok\";\nint unused_in_lib(void) { return 7; }\n"),
    ];
    for opt in ["-O0", "-O2"] {
        for (name, source) in sources {
            let object = cc(&t, "clang", &[opt, "-flto"], &format!("{name}{opt}.c"), source);
            if name != "a" {
                checked(Command::new("llvm-ar").arg("rcs").arg(t.path(&format!("lib{name}{opt}.a"))).arg(&object));
            }
        }
        let exe = t.path(&format!("m{opt}"));
        let out = driver(&t, "clang")
            .args([opt, "-flto", "-Wl,--gc-sections", "-Wl,-q", format!("a{opt}.o").as_str(), "-Wl,--start-group"])
            .args([format!("libb{opt}.a"), format!("libc{opt}.a")])
            .arg("-Wl,--end-group")
            .arg("-o")
            .arg(&exe)
            .output();
        assert_success(&out.unwrap());
        assert_eq!(run(&exe).status.code(), Some(0), "{opt}");
    }
}

/// PR ld/20241: linking a GCC LTO object through a thin archive (`ar T`)
/// made GNU ld read a freed BFD in add_archive_element (garbage `--verbose`
/// output or a segfault).
/// Checks the link succeeds with `--verbose`, names the archive, and the
/// program runs.
#[test]
fn pr_20241_lto_object_in_thin_archive() {
    if !elf_x86_64_host() || !have(&["gcc", "gcc-ar"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(&t, "gcc", &["-flto"], "prog.c", "int main(int argc, const char **argv) { return 3; }\n");
    checked(Command::new("gcc-ar").current_dir(t.dir.path()).arg("crsT").arg("prog.a").arg(&object));
    let out = driver(&t, "gcc").args(["-flto", "prog.a", "-Wl,--verbose", "-o", "prog"]).output().unwrap();
    let stderr = assert_success(&out);
    let verbose = format!("{}{stderr}", String::from_utf8_lossy(&out.stdout));
    assert!(verbose.contains("prog.a"), "{verbose}");
    assert_eq!(run(&t.path("prog")).status.code(), Some(3));
}

/// PR ld/20273: GNU ld skipped an IR archive member when searching the
/// archive symbol table for a common symbol, so `int global_var;` in an LTO
/// `main.o` did not pull `global_var = 20` from `libfoo.a` and the program
/// aborted.
/// Checks the definition is pulled from slim, fat and plugin-less archives.
#[test]
fn pr_20273_lto_common_pulls_ir_archive_definition() {
    if !elf_x86_64_host() || !have(&["gcc", "gcc-ar", "ar"]) {
        return;
    }
    let t = TestDir::new();
    cc(
        &t,
        "gcc",
        &["-O2", "-flto", "-fcommon"],
        "main.c",
        "#include <stdio.h>\nint global_var;\nextern void abort ();\n\
         int main(void) {\n  if (global_var != 20)\n    abort ();\n  printf (\"PASS\\n\");\n  return 0;\n}\n",
    );
    let slim = cc(&t, "gcc", &["-O2", "-flto"], "foo.c", "int global_var = 20;\n");
    let fat = cc(&t, "gcc", &["-O2", "-flto", "-ffat-lto-objects"], "foofat.c", "int global_var = 20;\n");
    checked(Command::new("gcc-ar").current_dir(t.dir.path()).arg("scr").arg("libfoo.a").arg(&slim));
    checked(Command::new("gcc-ar").current_dir(t.dir.path()).arg("scr").arg("libfat.a").arg(&fat));
    checked(Command::new("ar").current_dir(t.dir.path()).arg("scr").arg("libplain.a").arg(&slim));
    for archive in ["libfoo.a", "libfat.a", "libplain.a"] {
        let exe = t.path(&format!("x-{archive}"));
        let out = driver(&t, "gcc").args(["-O2", "-flto", "-fcommon", "main.o", archive, "-o"]).arg(&exe).output();
        assert_success(&out.unwrap());
        assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "PASS\n", "{archive}");
    }
}

/// PR ld/20276: a common `global_var` in a non-LTO object and its
/// definition in an LTO object (directly or from an archive) left the
/// reference undefined ("undefined reference to `global_var'") because the
/// plugin was told the IR definition had no non-IR reference.
/// Checks both links succeed and the program sees 20.
#[test]
fn pr_20276_non_lto_common_with_lto_definition() {
    if !elf_x86_64_host() || !have(&["gcc", "gcc-ar"]) {
        return;
    }
    let t = TestDir::new();
    cc(
        &t,
        "gcc",
        &["-O2", "-fno-lto", "-fcommon"],
        "main.c",
        "#include <stdio.h>\nint global_var;\nextern void abort ();\n\
         int main(void) {\n  if (global_var != 20)\n    abort ();\n  printf (\"PASS\\n\");\n  return 0;\n}\n",
    );
    let foo = cc(&t, "gcc", &["-O2", "-flto", "-fcommon"], "foo.c", "int global_var = 20;\n");
    checked(Command::new("gcc-ar").current_dir(t.dir.path()).arg("cr").arg("libfoo.a").arg(&foo));
    for (name, input) in [("x", "libfoo.a"), ("y", "foo.o")] {
        let out = driver(&t, "gcc").args(["-O2", "-flto", "main.o", input, "-o", name]).output();
        assert_success(&out.unwrap());
        assert_eq!(String::from_utf8_lossy(&run(&t.path(name)).stdout), "PASS\n", "{input}");
    }
}

/// PR ld/20634: PE `--no-insert-timestamp` left the COFF header's
/// TimeDateStamp uninitialised (garbage) instead of zero in some outputs.
/// Checks a MinGW executable and DLL linked with it have a zero COFF
/// timestamp, and the DLL's export directory too.
#[test]
fn pr_20634_pe_no_insert_timestamp_is_zero() {
    if !have(&["x86_64-w64-mingw32-gcc", "x86_64-w64-mingw32-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let compiler = "x86_64-w64-mingw32-gcc";
    cc(&t, compiler, &[], "m.c", "int main(void) { return 0; }\n");
    cc(&t, compiler, &[], "d.c", "__declspec(dllexport) int f(void) { return 1; }\n");
    for (args, name) in [(&["m.o"][..], "m.exe"), (&["-shared", "d.o"], "d.dll")] {
        let image = t.path(name);
        let mut args = args.to_vec();
        args.push("-Wl,--no-insert-timestamp");
        assert_success(&mingw_link(&t, compiler, &args, &image));
        let bytes = std::fs::read(&image).unwrap();
        let pe = u32::from_le_bytes(bytes[0x3c..0x40].try_into().unwrap()) as usize;
        assert_eq!(&bytes[pe..pe + 4], b"PE\0\0", "{name}");
        assert_eq!(u32::from_le_bytes(bytes[pe + 8..pe + 12].try_into().unwrap()), 0, "{name} TimeDateStamp");
    }
    let exports = tool_stdout("x86_64-w64-mingw32-objdump", &["-p"], &t.path("d.dll"));
    let stamp = exports.lines().find(|line| line.starts_with("Time/Date stamp")).unwrap_or_else(|| panic!("{exports}"));
    assert_eq!(stamp.split_whitespace().last(), Some("0"), "{exports}");
}

/// PR ld/20321: GNU ld segfaulted in get_symbols when the LTO plugin was
/// given twice (`-Wl,-plugin,liblto_plugin.so` on top of GCC's own) with
/// `-s`; fixed, it warns "duplicated plugin" and links.
/// Checks `-flto -Wl,-O1,-s` links and runs, also with the plugin repeated.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 20321): duplicated LTO plugin (-plugin twice) is a hard error; GNU only warns (deliberate in bald-link-lto-plugin but not in compatibility.md)"]
fn pr_20321_lto_duplicated_plugin_with_strip_all() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "Z.c", "int main ()\n{\n  ;\n  return 0;\n}\n");
    let plugin = Command::new("gcc").arg("-print-prog-name=liblto_plugin.so").output().unwrap();
    let plugin = String::from_utf8_lossy(&plugin.stdout).trim().to_owned();
    let flags = ["-pipe", "-O3", "-fno-fat-lto-objects", "-flto", "-Wl,-O1,-s", "Z.c"];
    assert_success(&driver(&t, "gcc").args(flags).args(["-o", "once"]).output().unwrap());
    assert_eq!(run(&t.path("once")).status.code(), Some(0));
    let twice = driver(&t, "gcc").args(flags).arg(format!("-Wl,-plugin,{plugin}")).args(["-o", "twice"]).output();
    assert_success(&twice.unwrap());
    assert_eq!(run(&t.path("twice")).status.code(), Some(0));
}

/// PR ld/20472: ppc64 GNU ld mishandled dynamic relocs for IFUNCs in a
/// `-fpic` executable (glibc's ifuncmain1staticpic) and aborted in
/// ppc64_elf_relocate_section.
/// Checks executables whose resolvers pick static functions by
/// PC-relative address (as glibc's ifunc-sel.h does) call the right
/// implementation, with default and protected IFUNCs called directly and
/// through pointers, on ELFv1 big-endian and ELFv2 little-endian.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 20472): ppc64 BE ELFv1 -fpic exe with protected IFUNC: REL16 refs to static fns resolve into .plt instead of .opd, segfault"]
fn pr_20472_ppc64_fpic_executable_ifuncs() {
    let module = "int global = -1;\n__asm__ (\".protected global\");\n\
        static int one (void) { return 1; }\nstatic int minus_one (void) { return -1; }\n\
        static int zero (void) { return 0; }\n\
        static void *sel (int (*f1) (void), int (*f2) (void), int (*f3) (void))\n{\n\
          register void *ret __asm__ (\"r3\");\n\
          __asm__ (\"mflr 12\\n\\tbcl 20,31,1f\\n1:\\tmflr 11\\n\\tmtlr 12\\n\\t\"\n\
                   \"addis 12,11,global-1b@ha\\n\\tlwz 12,global-1b@l(12)\\n\\t\"\n\
                   \"addis %0,11,%2-1b@ha\\n\\taddi %0,%0,%2-1b@l\\n\\tcmpwi 12,1\\n\\tbeq 2f\\n\\t\"\n\
                   \"addis %0,11,%3-1b@ha\\n\\taddi %0,%0,%3-1b@l\\n\\tcmpwi 12,-1\\n\\tbeq 2f\\n\\t\"\n\
                   \"addis %0,11,%4-1b@ha\\n\\taddi %0,%0,%4-1b@l\\n2:\"\n\
                   : \"=r\" (ret) : \"i\" (&global), \"i\" (f1), \"i\" (f2), \"i\" (f3) : \"11\", \"12\", \"cr0\");\n\
          return ret;\n}\n\
        void *foo_ifunc (void) __asm__ (\"foo\");\n__asm__ (\".type foo, %gnu_indirect_function\");\n\
        void *foo_ifunc (void) { return sel (one, minus_one, zero); }\n\
        void *foo_protected_ifunc (void) __asm__ (\"foo_protected\");\n\
        __asm__ (\".type foo_protected, %gnu_indirect_function\");\n__asm__ (\".protected foo_protected\");\n\
        void *foo_protected_ifunc (void) { return sel (one, zero, minus_one); }\n";
    let mains = [
        ("protected", "foo_protected ()", "0"),
        ("default", "foo ()", "-1"),
        ("both", "foo () * 10 + foo_protected ()", "-10"),
        ("pointers", "(foo_ptr () == foo () && foo_protected_ptr () == 0 && foo_ptr == foo) ? 7 : 8", "7"),
    ];
    for (triple, qemu) in
        [("powerpc64-linux-gnu", "qemu-ppc64-static"), ("powerpc64le-linux-gnu", "qemu-ppc64le-static")]
    {
        let compiler = format!("{triple}-gcc");
        if !have(&[&compiler, qemu]) {
            continue;
        }
        let t = TestDir::new();
        let module = cc(&t, &compiler, &["-O2", "-fpic"], "mod.c", module);
        for (name, expression, expected) in mains {
            let pointers = if name == "pointers" {
                "int (*foo_ptr) (void) = foo;\nint (*foo_protected_ptr) (void) = foo_protected;\n"
            } else {
                ""
            };
            let source = format!(
                "#include <stdio.h>\nextern int foo (void);\nextern int foo_protected (void);\n{pointers}\
                 int main (void) {{ printf (\"%d\\n\", {expression}); return 0; }}\n"
            );
            let main = cc(&t, &compiler, &["-O2", "-fpic"], &format!("{name}.c"), &source);
            let exe = t.path(name);
            let out = driver(&t, &compiler).arg(&main).arg(&module).arg("-o").arg(&exe).output();
            assert_success(&out.unwrap());
            let ran = qemu_run(qemu, &format!("/usr/{triple}"), &exe);
            assert_eq!(String::from_utf8_lossy(&ran.stdout), format!("{expected}\n"), "{triple} {name}: {ran:?}");
        }
    }
}
