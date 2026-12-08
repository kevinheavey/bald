//! AArch64, Arm, PowerPC64 and s390x issues.

use crate::support::{Case, disassemble, section, section_bytes, stderr, view};

/// LLD #135223: relinking objects with COMMON symbols under `-r` keeps them
/// COMMON but LLD also adds a NOBITS `COMMON` output section, which later
/// lands in `.bss` as dead space.
#[test]
fn lld_135223_relocatable_link_keeps_commons_without_common_section() {
    let Some(c) = Case::new(&["clang", "llvm-readelf"]) else { return };
    let target = "powerpc64le-linux-gnu";
    let Some(main) = c.clang(target, "main.c", "int a; int b;\nint main(void) { a = 1; return a; }\n", &["-fcommon"])
    else {
        return;
    };
    let Some(foo) = c.clang(target, "foo.c", "int a; int b;\nvoid foo(void) { a = 2; }\n", &["-fcommon"]) else {
        return;
    };
    let Some(bar) = c.clang(target, "bar.c", "int a;\nvoid bar(void) { a = 3; }\n", &["-fcommon"]) else { return };
    let first = c.link_ok("relink1.o", &["-m", "elf64lppc", "-r"], &[&main, &foo]);
    let second = c.link_ok("relink2.o", &["-m", "elf64lppc", "-r"], &[&first, &bar]);
    for object in [&first, &second] {
        assert!(section(object, "COMMON").is_none(), "{} has a COMMON section", object.display());
        let symbols = view("llvm-readelf", &["-sW"], object);
        for name in ["a", "b"] {
            assert!(
                symbols.lines().any(|line| line.ends_with(&format!(" {name}")) && line.contains(" COM ")),
                "{name} is no longer COMMON in {}:\n{symbols}",
                object.display()
            );
        }
    }
}

/// LLD #155116: GNU ld's `--fix-cortex-a53-835769` (passed by GCC built with
/// `--enable-fix-cortex-a53-835769`) is an unknown argument to LLD.
#[test]
#[ignore = "Bald shares LLD #155116: ld.lld mode rejects --fix-cortex-a53-835769"]
fn lld_155116_fix_cortex_a53_835769_is_accepted() {
    let Some(c) = Case::new(&["llvm-mc"]) else { return };
    let Some(object) = c.mc("aarch64", "a.s", ".globl _start\n_start: ret\n", &[]) else { return };
    c.link_ok("out", &["--fix-cortex-a53-835769"], &[&object]);
}

/// LLD #155215: Arm TLS descriptors (`-mtls-dialect=gnu2`: R_ARM_TLS_GOTDESC
/// and R_ARM_TLS_CALL/R_ARM_THM_TLS_CALL) are "unknown relocations" to LLD;
/// GNU ld links them into an R_ARM_TLS_DESC dynamic relocation.
#[test]
#[ignore = "Bald shares LLD #155215: ld.lld mode refuses Arm TLS descriptor relocations"]
fn lld_155215_arm_tls_descriptors_in_shared_library() {
    let gcc = "arm-linux-gnueabihf-gcc";
    let Some(c) = Case::new(&[gcc, "llvm-readelf"]) else { return };
    let source = "extern __thread int tlsdesc;\nint get(void) { return tlsdesc; }\n";
    for state in ["-marm", "-mthumb"] {
        let name = format!("a{state}.c");
        let Some(object) = c.compile(gcc, &["-O2", "-fPIC", "-mtls-dialect=gnu2", state], &name, source, &[]) else {
            return;
        };
        let out = c.link_ok(&format!("lib{state}.so"), &["-shared"], &[&object]);
        let relocations = view("llvm-readelf", &["-rW"], &out);
        assert!(relocations.contains("R_ARM_TLS_DESC"), "{state}:\n{relocations}");
    }
}

/// LLD #203435: `-mtls-size=12` local-exec TLS on AArch64 uses
/// R_AARCH64_TLSLE_ADD_TPREL_LO12 (550), which LLD rejected as unknown.
#[test]
fn lld_203435_aarch64_tlsle_add_tprel_lo12() {
    let Some(c) = Case::new(&["clang", "llvm-objdump"]) else { return };
    let source = "static __thread void *tls_probe __attribute__((tls_model(\"local-exec\")));\n\
                  void _start(void) { tls_probe = &tls_probe; }\n";
    let Some(object) = c.clang("aarch64-linux-gnu", "tls.c", source, &["-mtls-size=12", "-fpie", "-O1"]) else {
        return;
    };
    let relocations = view("llvm-readelf", &["-rW"], &object);
    assert!(relocations.contains("R_AARCH64_TLSLE_ADD_TPREL_LO12 "), "{relocations}");
    let out = c.link_ok("tls.elf", &["-pie"], &[&object]);
    // tls_probe is the first TLS variable: thread pointer + 16 (the TCB).
    let code = disassemble(&out, "_start");
    assert!(code.lines().any(|line| line.contains("add") && line.contains("#0x10")), "{code}");
}

/// LLD #244780: two ADRPs in different input sections (a split function)
/// share one `ldr :got_lo12:`. LLD relaxed the GOT load to an ADD for one
/// ADRP but left the other on the GOT page, so the shared instruction was
/// wrong for it. Both ADRPs must produce the same page.
#[test]
fn lld_244780_adrp_in_split_function_shares_relaxed_ldr() {
    let Some(c) = Case::new(&["clang", "llvm-objdump"]) else { return };
    let source = ".data\n.space 0x200000\n.globl sym\n.hidden sym\nsym:\n  .word 0x12345678\n\
                  .section .text.hot,\"ax\",@progbits\n.globl _start, cold_entry\n_start:\n  adrp x8, :got:sym\n\
                  .Lshared_ldr:\n  ldr  x8, [x8, :got_lo12:sym]\n  ldr  w0, [x8]\n  ret\n\
                  .section .text.split,\"ax\",@progbits\ncold_entry:\n  adrp x8, :got:sym\n  b    .Lshared_ldr\n";
    let Some(object) = c.clang("aarch64-linux-gnu", "repro.s", source, &[]) else { return };
    let out = c.link_ok("out", &["-pie"], &[&object]);
    let page = |function: &str| {
        let code = disassemble(&out, function);
        let line = code.lines().find(|line| line.contains("adrp")).unwrap_or_else(|| panic!("{code}")).to_owned();
        line.split(|c: char| c.is_whitespace() || c == ',').find(|f| f.starts_with("0x")).unwrap().to_owned()
    };
    assert_eq!(page("_start"), page("cold_entry"));
}

/// LLD #240311: small-model PPC64 local-dynamic TLS (R_PPC64_GOT_TLSLD16)
/// relaxed to local-exec in an executable must address through the thread
/// pointer r13; LLD wrote `nop; nop; addi 3,3,..; addi 3,3,..`, which uses
/// whatever was in r3.
#[test]
fn lld_240311_ppc64_tls_ld_to_le_uses_thread_pointer() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-objdump"]) else { return };
    let triple = "powerpc64le-linux-gnu";
    let source = ".abiversion 2\n.text\n.globl _start\n.type _start,@function\n_start:\n.Lgep:\n\
                  \x20 addis 2,12,.TOC.-.Lgep@ha\n  addi 2,2,.TOC.-.Lgep@l\n.Llep:\n  .localentry _start,.Llep-.Lgep\n\
                  \x20 bl dummy\n  nop\n  addi 3,2,x@got@tlsld\n  bl __tls_get_addr(x@tlsld)\n  nop\n\
                  \x20 addi 3,3,x@dtprel\n  blr\n.size _start,.-_start\n.section .tbss,\"awT\",@nobits\n.align 2\n\
                  x:\n  .long 0\n";
    let Some(object) = c.mc(triple, "repro.s", source, &[]) else { return };
    let dummy = ".abiversion 2\n.text\n.globl dummy\n.type dummy,@function\ndummy:\n  blr\n";
    let Some(dummy) = c.mc(triple, "dummy.s", dummy, &[]) else { return };
    let library = c.link_ok("libdummy.so", &["-shared", "-soname", "libdummy.so"], &[&dummy]);
    let out = c.path("out");
    let result = c.link(&["-e", "_start", "-o", out.to_str().unwrap()], &[&object, &library]);
    if !result.status.success() {
        // Refusing the relocation is acceptable; silently wrong code is not.
        assert!(stderr(&result).contains("TLS"), "{}", stderr(&result));
        return;
    }
    let code = disassemble(&out, "_start");
    assert!(code.lines().any(|line| line.contains(" 3, 13,")), "r13 is never read:\n{code}");
}

/// LLD #240312: a PPC64 call to a function in the same object without the
/// TOC-restore `nop` after it. LLD overwrote the following instruction
/// (`li 31, 0`) with `ld 2, 24(1)`.
#[test]
fn lld_240312_ppc64_toc_restore_does_not_replace_a_real_instruction() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-objdump"]) else { return };
    let source = ".abiversion 2\n.section .text.ct_probe,\"ax\",@progbits\n.globl ct_probe\n.type ct_probe,@function\n\
                  ct_probe:\n.Lgep:\n  addis 2,12,.TOC.-.Lgep@ha\n  addi 2,2,.TOC.-.Lgep@l\n.Llep:\n\
                  \x20 .localentry ct_probe,.Llep-.Lgep\n  mflr 0\n  bl ct_probe\n  li 31,0\n  blr\n\
                  .size ct_probe,.-ct_probe\n";
    let Some(object) = c.mc("powerpc64le-linux-gnu", "probe.s", source, &[]) else { return };
    let out = c.path("libprobe.so");
    let result = c.link(&["-shared", "-soname", "libprobe.so", "-o", out.to_str().unwrap()], &[&object]);
    if !result.status.success() {
        // Refusing a call without its TOC-restore slot is acceptable.
        return;
    }
    let code = disassemble(&out, "ct_probe");
    assert!(code.contains("li 31, 0"), "li 31, 0 was overwritten:\n{code}");
}

/// LLD #203588: s390x's SysV `.hash` uses 8-byte (Elf64_Xword) words, as
/// GNU ld writes it; LLD wrote 4-byte words.
#[test]
fn lld_203588_s390x_sysv_hash_has_eight_byte_words() {
    let Some(c) = Case::new(&["llvm-mc", "llvm-readelf"]) else { return };
    let source = ".text\n.globl foo\n.type foo,@function\nfoo:\n  lghi %r2, 42\n  br %r14\n";
    let Some(object) = c.mc("s390x-linux-gnu", "shared.s", source, &[]) else { return };
    let out = c.link_ok("out.so", &["-shared", "--hash-style=sysv"], &[&object]);
    assert_eq!(section(&out, ".hash").unwrap().entsize, 8);
    let bytes = section_bytes(&out, ".hash");
    let word = |index: usize| u64::from_be_bytes(bytes[index * 8..index * 8 + 8].try_into().unwrap());
    let (buckets, chains) = (word(0), word(1));
    let symbols = section(&out, ".dynsym").unwrap();
    assert_eq!(chains, symbols.size / symbols.entsize, "nchain is the .dynsym count");
    assert_eq!(bytes.len() as u64, 8 * (2 + buckets + chains));
}
