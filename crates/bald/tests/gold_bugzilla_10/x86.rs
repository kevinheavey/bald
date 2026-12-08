//! x86 and x86-64: GOT32X, copy relocations, `.ctors` in shared libraries,
//! `--gc-sections` and dynamic symbols, FDEs, `-z nocopyreloc` and i386 TLS
//! without a PLT.

use super::*;

/// Gold PR 19177: `movl bar@GOT, %eax` (R_386_GOT32X with no base
/// register) is G + A, the absolute address of the GOT slot, and is only
/// valid in a non-PIC executable. Gold subtracted the GOT base (giving
/// 0xfffffffc) and accepted it in a shared library. The executable must
/// load from the GOT slot that holds `bar`; `-shared` must be refused.
#[test]
fn pr_19177_i386_got32x_without_base_register() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.gas("as", "x", "\t.text\n\t.globl _start\n_start:\n\tmovl\tbar@GOT, %eax\n", &["--32"]);
    f.gas("as", "y", "\t.data\n\t.globl\tbar\n\t.type\tbar, @object\nbar:\n\t.byte\t1\n", &["--32"]);
    f.gold_ok(&["-m", "elf_i386", "-shared", "-o", "liby.so", "y.o"]);
    f.gold_ok(&["-m", "elf_i386", "-o", "x", "x.o", "liby.so"]);
    let relocs = f.readelf(&["-r"], "x");
    let slot = relocs
        .lines()
        .find(|line| line.contains("R_386_GLOB_DAT") && line.trim_end().ends_with(" bar"))
        .map(|line| u32::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap())
        .unwrap_or_else(|| panic!("no GLOB_DAT for bar:\n{relocs}"));
    let text = f.section_bytes("x", ".text");
    assert_eq!(&text[..2], &[0x8b, 0x05], "movl disp32, %eax expected");
    let disp = u32::from_le_bytes(text[2..6].try_into().unwrap());
    assert_eq!(disp, slot, "movl must read bar's GOT slot");
    let text =
        rejected(&f.gold(&["-m", "elf_i386", "-shared", "-o", "libx.so", "x.o"]), "GOT32X without base in -shared");
    assert!(text.contains("bar"), "{text}");
}

/// Gold PR 19244: with a version script `{ global: _IO_stdin_used; local:
/// *; }` on an executable, gold made `stdout` (defined in `.bss` for a COPY
/// relocation) local, so the program crashed. Copy-relocated symbols must
/// stay global in `.dynsym` and the program must run.
#[test]
fn pr_19244_copy_reloc_symbol_stays_global_with_version_script() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc(
        "gcc",
        "m.c",
        "#include <stdio.h>\nint main(void) { fputs(\"hello\\n\", stdout); return 0; }\n",
        &["-O2", "-fno-pie"],
    );
    f.write("v.map", "MPLAYER_1 {\n  global: _IO_stdin_used;\n  local: *;\n};\n");
    f.driver_link_ok("gcc", &["-no-pie", "m.o", "-Wl,--version-script=v.map", "-o", "m"]);
    let relocs = f.readelf(&["-r"], "m");
    assert!(relocs.contains("R_X86_64_COPY") && relocs.contains("stdout"), "expected a COPY of stdout:\n{relocs}");
    let dynsyms = f.readelf(&["--dyn-syms"], "m");
    let stdout_sym = dynsyms.lines().find(|line| line.contains(" stdout")).unwrap_or_else(|| panic!("{dynsyms}"));
    assert!(stdout_sym.contains("GLOBAL") && !stdout_sym.contains("UND"), "{stdout_sym}");
    let run = f.exec("m");
    assert!(run.status.success(), "{}", stderr(&run));
    assert_eq!(stdout(&run), "hello\n");
}

/// Gold PR 19251: gold reversed the words of `.ctors` when moving them into
/// `.init_array`, but in a shared library the words are 0 and the dynamic
/// relocations (which carry the values) were not reordered, so the
/// constructors ran in the wrong order. `.ctors` must run last-to-first
/// and `.dtors` first-to-last (gold's initpri4 tests, never committed).
#[test]
#[ignore = "Bald shares gold PR 19251: a shared library's .ctors/.dtors stay separate output sections and never run"]
fn pr_19251_shared_library_ctors_order() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    let source = "#include <assert.h>\nint i = 1;\n\
        STATIC void ctor1(void) { assert(i == 1); i = 2; }\n\
        STATIC void ctor2(void) { assert(i == 2); i = 3; }\n\
        STATIC void dtor1(void) { assert(i == 3); i = 2; }\n\
        STATIC void dtor2(void) { assert(i == 2); i = 1; }\n\
        void (*ctors[])(void) __attribute__((aligned(4), section(\".ctors\"))) = { ctor2, ctor1 };\n\
        void (*dtors[])(void) __attribute__((aligned(4), section(\".dtors\"))) = { dtor1, dtor2 };\n";
    f.write("initpri4.c", source);
    f.cc("gcc", "wrap.c", "#include <assert.h>\nextern int i;\nint main(void) { assert(i == 3); return 0; }\n", &[]);
    for (lib, define) in [("initpri4a", "-DSTATIC="), ("initpri4b", "-DSTATIC=static")] {
        let so = format!("lib{lib}.so");
        f.driver_link_ok("gcc", &["-fPIC", "-shared", define, "initpri4.c", "-o", &so]);
        f.driver_link_ok("gcc", &["wrap.o", "-L.", &format!("-l{lib}"), "-o", lib]);
        let run = f.exec(lib);
        assert!(run.status.success(), "{lib}: {:?}\n{}", run.status, stderr(&run));
    }
}

/// Gold PR 19393: `--gc-sections` removed the only caller of `close` but
/// gold still kept `close` as an undefined dynamic symbol. GNU ld drops
/// undefined dynamic symbols that only garbage-collected code referenced.
#[test]
fn pr_19393_gc_sections_drops_orphaned_undefined_dynamic_symbols() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.write("test.c", "#include <unistd.h>\nvoid unused() { close(0); }\nint main() { return 0; }\n");
    f.driver_link_ok("gcc", &["-ffunction-sections", "-Wl,--gc-sections", "-o", "test", "test.c"]);
    let dynsyms = f.readelf(&["--dyn-syms"], "test");
    assert!(!dynsyms.contains(" close"), "close kept:\n{dynsyms}");
    assert!(!f.nm(&[], "test").contains("close"));
    assert!(f.exec("test").status.success());
}

/// Gold PR 19735: an FDE whose address range is empty (clang emits them for
/// functions it shrinks to nothing) was copied into the output; it shares
/// its start address with the next function's FDE, and the unwinder may
/// pick it and fail to unwind. GNU ld discards zero-length FDEs.
#[test]
#[ignore = "Bald shares gold PR 19735: a zero-length FDE is copied into .eh_frame next to the real FDE at the same address"]
fn pr_19735_zero_length_fdes_discarded() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "zero",
        "\t.text\n\t.globl f\n\t.type f, @function\nf:\n\t.cfi_startproc\n\t.cfi_endproc\n\t.size f, 0\n\
         \t.globl _start\n\t.type _start, @function\n_start:\n\t.cfi_startproc\n\tpushq %rbp\n\
         \t.cfi_def_cfa_offset 16\n\tmovl $60, %eax\n\txorl %edi, %edi\n\tsyscall\n\t.cfi_endproc\n",
    );
    f.gold_ok(&["--eh-frame-hdr", "zero.o", "-o", "zero"]);
    let frames = f.readelf(&["--debug-dump=frames"], "zero");
    let fdes: Vec<&str> = frames.lines().filter(|line| line.contains(" FDE ")).collect();
    assert_eq!(fdes.len(), 1, "{frames}");
    let range = fdes[0].split("pc=").nth(1).unwrap();
    let (start, end) = range.split_once("..").unwrap();
    assert_ne!(start, end, "the kept FDE must be _start's: {}", fdes[0]);
}

/// Gold PR 20258: `-z nocopyreloc` with a non-PIC executable writing a
/// variable from a shared library hit an internal error in
/// `check_non_pic`. The link must fail cleanly (GNU ld says to recompile
/// with -fPIE).
#[test]
fn pr_20258_nocopyreloc_non_pic_reference_diagnosed() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "lib.c", "int foo;\n", &["-fPIC"]);
    f.driver_link_ok("gcc", &["-shared", "lib.o", "-o", "libfoo.so"]);
    f.cc(
        "gcc",
        "test.c",
        "extern int foo;\nint main(int argc, char *argv[]) { foo = 1; return 0; }\n",
        &["-O2", "-fno-pie"],
    );
    let out = f.driver_link("gcc", &["-no-pie", "-Wl,-z,nocopyreloc", "-o", "test", "test.o", "-L.", "-lfoo"]);
    let text = stderr(&out);
    assert!(!out.status.success(), "link succeeded:\n{text}");
    assert!(!text.contains("internal error") && !text.contains("panicked"), "{text}");
    assert!(text.contains("foo"), "{text}");
}

const I386_TLS_GD: &str = "\t.text
\t.globl\tget_gd
\t.type\tget_gd, @function
get_gd:
\tpushl\t%ebx
\tcall\t__x86.get_pc_thunk.bx
\taddl\t$_GLOBAL_OFFSET_TABLE_, %ebx
\tsubl\t$8, %esp
\tleal\tgd@tlsgd(,%ebx,1), %eax
\tcall\t___tls_get_addr@PLT
\taddl\t$8, %esp
\tpopl\t%ebx
\tret
\t.globl\ttest_gd
\t.type\ttest_gd, @function
test_gd:
\tcall\t__x86.get_pc_thunk.cx
\taddl\t$_GLOBAL_OFFSET_TABLE_, %ecx
\tsubl\t$12, %esp
\tleal\tgd@tlsgd(%ecx), %eax
\tcall\t*___tls_get_addr@GOT(%ecx)
\tmovl\t16(%esp), %ecx
\tcmpl\t%ecx, (%eax)
\tsete\t%al
\taddl\t$12, %esp
\tmovzbl\t%al, %eax
\tret
\t.section\t.text.__x86.get_pc_thunk.bx,\"axG\",@progbits,__x86.get_pc_thunk.bx,comdat
\t.globl\t__x86.get_pc_thunk.bx
\t.hidden\t__x86.get_pc_thunk.bx
__x86.get_pc_thunk.bx:
\tmovl\t(%esp), %ebx
\tret
\t.section\t.text.__x86.get_pc_thunk.cx,\"axG\",@progbits,__x86.get_pc_thunk.cx,comdat
\t.globl\t__x86.get_pc_thunk.cx
\t.hidden\t__x86.get_pc_thunk.cx
__x86.get_pc_thunk.cx:
\tmovl\t(%esp), %ecx
\tret
\t.section\t.note.GNU-stack,\"\",@progbits
";

const I386_TLS_LD: &str = "\t.text
\t.globl\tget_ld
\t.type\tget_ld, @function
get_ld:
\tpushl\t%ebx
\tcall\t__x86.get_pc_thunk.bx
\taddl\t$_GLOBAL_OFFSET_TABLE_, %ebx
\tsubl\t$8, %esp
\tleal\tld@tlsldm(%ebx), %eax
\tcall\t___tls_get_addr@PLT
\tleal\tld@dtpoff(%eax), %eax
\taddl\t$8, %esp
\tpopl\t%ebx
\tret
\t.globl\ttest_ld
\t.type\ttest_ld, @function
test_ld:
\tcall\t__x86.get_pc_thunk.cx
\taddl\t$_GLOBAL_OFFSET_TABLE_, %ecx
\tsubl\t$12, %esp
\tleal\tld@tlsldm(%ecx), %eax
\tcall\t*___tls_get_addr@GOT(%ecx)
\tmovl\t16(%esp), %ecx
\tleal\tld@dtpoff(%eax), %eax
\tcmpl\t%ecx, (%eax)
\tsete\t%al
\taddl\t$12, %esp
\tmovzbl\t%al, %eax
\tret
\t.section\t.tbss,\"awT\",@nobits
\t.align 4
\t.type\tld, @object
\t.size\tld, 4
ld:
\t.zero\t4
\t.section\t.text.__x86.get_pc_thunk.bx,\"axG\",@progbits,__x86.get_pc_thunk.bx,comdat
\t.globl\t__x86.get_pc_thunk.bx
\t.hidden\t__x86.get_pc_thunk.bx
__x86.get_pc_thunk.bx:
\tmovl\t(%esp), %ebx
\tret
\t.section\t.text.__x86.get_pc_thunk.cx,\"axG\",@progbits,__x86.get_pc_thunk.cx,comdat
\t.globl\t__x86.get_pc_thunk.cx
\t.hidden\t__x86.get_pc_thunk.cx
__x86.get_pc_thunk.cx:
\tmovl\t(%esp), %ecx
\tret
\t.section\t.note.GNU-stack,\"\",@progbits
";

const I386_TLS_MAIN: &str = "#include <stdio.h>
#include <stdlib.h>
extern int *get_gd(void);
extern int test_gd(int);
extern int *get_ld(void);
extern int test_ld(int);
int main(void) {
  int *p = get_gd();
  *p = 3;
  if (!test_gd(3)) abort();
  p = get_ld();
  *p = 4;
  if (!test_ld(4)) abort();
  printf(\"PASS\\n\");
  return 0;
}
";

/// Gold PR 20308: i386 general- and local-dynamic TLS sequences that call
/// `___tls_get_addr` through the GOT (`call *___tls_get_addr@GOT(%reg)`,
/// the no-PLT form, one byte longer than a direct call) were not relaxed
/// or rejected. Programs mixing both forms must work as an executable, a
/// static executable, from a shared library, and against a TLS variable
/// defined in a shared library (gold's pr20308a/c/d/e tests).
#[test]
fn pr_20308_i386_tls_get_addr_through_got() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    let probe = f.write("probe.c", "int main(void) { return 0; }\n");
    if !f.command("gcc").arg("-m32").arg(&probe).arg("-o").arg(f.path("probe")).status().is_ok_and(|s| s.success()) {
        eprintln!("skipping: gcc -m32 cannot link");
        return;
    }
    f.gas("as", "gd", I386_TLS_GD, &["--32"]);
    f.gas("as", "ld", I386_TLS_LD, &["--32"]);
    f.cc("gcc", "main.c", I386_TLS_MAIN, &["-m32", "-fPIE"]);
    f.cc("gcc", "def.c", "__thread int gd = 1;\n", &["-m32", "-fPIC"]);
    let link = |args: &[&str]| {
        let mut all = vec!["-m32"];
        all.extend_from_slice(args);
        f.driver_link_ok("gcc", &all);
    };
    link(&["main.o", "def.o", "gd.o", "ld.o", "-o", "pr20308a"]);
    link(&["-static", "main.o", "def.o", "gd.o", "ld.o", "-o", "pr20308c"]);
    link(&["-shared", "gd.o", "ld.o", "-o", "libpr20308a.so"]);
    link(&["main.o", "def.o", "-L.", "-lpr20308a", "-o", "pr20308d"]);
    link(&["-shared", "def.o", "-o", "libpr20308b.so"]);
    link(&["main.o", "gd.o", "ld.o", "-L.", "-lpr20308b", "-o", "pr20308e"]);
    for exe in ["pr20308a", "pr20308c", "pr20308d", "pr20308e"] {
        let run = f.exec(exe);
        assert!(run.status.success(), "{exe}: {:?}\n{}", run.status, stderr(&run));
        assert_eq!(stdout(&run), "PASS\n", "{exe}");
    }
}
