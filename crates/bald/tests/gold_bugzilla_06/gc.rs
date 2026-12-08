//! --gc-sections roots: `_init`/`_fini`, personality pointers and notes.

use super::*;

/// Gold PR 14726: when a version script made `_init` and `_fini` local,
/// gold's --gc-sections no longer treated them as roots and discarded their
/// code, leaving DT_INIT/DT_FINI pointing at nothing. DT_INIT and DT_FINI
/// must point at the kept `_init` and `_fini` code.
#[test]
fn pr_14726_gc_sections_keeps_localized_init_and_fini() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.write("v.map", "{ local: *; };\n");
    f.write("a.c", "int f(void) { return 1; }\n");
    f.driver_link_ok(
        "gcc",
        &["-fPIC", "-shared", "-Wl,--gc-sections", "-Wl,--version-script=v.map", "a.c", "-o", "liba.so"],
    );
    for (tag, symbol, section) in [("INIT", "_init", ".init"), ("FINI", "_fini", ".fini")] {
        let value = f.dynamic("liba.so", tag).unwrap_or_else(|| panic!("no DT_{tag}"));
        assert_eq!(f.symbol("liba.so", symbol), Some(value), "DT_{tag} is not {symbol}");
        let (addr, _, size) = f.section("liba.so", section).unwrap_or_else(|| panic!("{section} was discarded"));
        assert!(size > 0 && (addr..addr + size).contains(&value), "DT_{tag} {value:#x} is outside {section}");
    }
}

/// Gold PR 14726 (the reported ppc64 case): there DT_INIT names the `.opd`
/// descriptor of `_init`, which gold's --gc-sections dropped together with
/// crti.o's `.init` code. The descriptor must survive and point at `.init`.
#[test]
fn pr_14726_ppc64_init_descriptor_survives_gc_sections() {
    let Some(f) = Fixture::new(&["powerpc64-linux-gnu-gcc"]) else { return };
    f.write("v.map", "{ local: *; };\n");
    f.write("a.c", "int f(void) { return 1; }\n");
    // Bald links ppc64 ELFv1 in its ld.bfd personality only.
    f.bfd_driver_link_ok(
        "powerpc64-linux-gnu-gcc",
        &["-fPIC", "-shared", "-Wl,--gc-sections", "-Wl,--version-script=v.map", "a.c", "-o", "liba.so"],
    );
    let init = f.dynamic("liba.so", "INIT").expect("no DT_INIT");
    let (opd, _, opd_size) = f.section("liba.so", ".opd").expect("no .opd");
    assert!((opd..opd + opd_size).contains(&init), "DT_INIT {init:#x} is not an .opd descriptor");
    let bytes = f.section_bytes("liba.so", ".opd");
    let at = (init - opd) as usize;
    let entry = u64::from_be_bytes(bytes[at..at + 8].try_into().unwrap());
    let (text, _, size) = f.section("liba.so", ".init").expect(".init was discarded");
    assert!(size > 0 && entry == text, "_init descriptor points at {entry:#x}, not .init at {text:#x}");
}

/// Gold PR 14727: --gc-sections deleted the ppc32 `.sdata.DW.ref.*`
/// sections that `.eh_frame` reaches only through the personality pointer,
/// so the unwinder jumped through a zero `DW.ref.__gxx_personality_v0`.
/// Exceptions thrown and caught in a --gc-sections shared library must work.
#[test]
fn pr_14727_gc_sections_keeps_personality_reference() {
    let Some(f) = Fixture::new(&["powerpc-linux-gnu-g++", "qemu-ppc-static"]) else { return };
    let sysroot = "/usr/powerpc-linux-gnu";
    if !std::path::Path::new(sysroot).join("lib").exists() {
        eprintln!("skipping: no {sysroot} sysroot");
        return;
    }
    f.write(
        "lib.cc",
        "int thrower(int x) { if (x) throw x; return 0; }\n\
         int catcher(int x) { try { return thrower(x); } catch (int v) { return v + 1; } }\n",
    );
    f.write("main.cc", "int catcher(int);\nint main() { return catcher(41) == 42 ? 0 : 1; }\n");
    let gc = ["-O1", "-ffunction-sections", "-fdata-sections", "-Wl,--gc-sections"];
    f.driver_link_ok("powerpc-linux-gnu-g++", &[&gc[..], &["-fPIC", "-shared", "lib.cc", "-o", "libt.so"]].concat());
    f.driver_link_ok(
        "powerpc-linux-gnu-g++",
        &[&gc[..], &["main.cc", "-L.", "-lt", "-Wl,-rpath,.", "-o", "main"]].concat(),
    );
    let personality = f.symbol("libt.so", "DW.ref.__gxx_personality_v0");
    assert!(personality.is_some_and(|value| value != 0), "personality pointer discarded: {personality:?}");
    let out = f.qemu("qemu-ppc-static", sysroot, "main");
    assert!(out.status.success(), "exception was not caught: {:?}\n{}", out.status, stderr(&out));
}

/// Gold PR 14861: `gcc -static -ffunction-sections -fdata-sections
/// -Wl,--gc-sections` warned "relocation refers to discarded section" for
/// libc.a's `.note.stapsdt`. The link must be quiet and the program run.
#[test]
fn pr_14861_static_gc_sections_link_is_quiet() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    if !std::path::Path::new("/usr/lib/x86_64-linux-gnu/libc.a").exists() {
        eprintln!("skipping: no static libc");
        return;
    }
    f.write(
        "gcsec.c",
        "#include <stdlib.h>\n\
         static int unusedint = 5;\n\
         static int usedint = 1;\n\
         int unused(void) { return 1; }\n\
         int foo(void) { return usedint; }\n\
         int main(void) { if (foo()) exit(0); else abort(); }\n",
    );
    let out = f.driver_link_ok(
        "gcc",
        &["-ffunction-sections", "-fdata-sections", "-Wl,--gc-sections", "-static", "gcsec.c", "-o", "gcsec"],
    );
    let text = stderr(&out);
    assert!(!text.contains("discarded"), "unexpected diagnostic:\n{text}");
    let run = f.exec("gcsec");
    assert!(run.status.success(), "{:?}", run.status);
}

/// Gold PR 14861: gold garbage-collected code that is referenced only from
/// a `.note.stapsdt` probe note, then complained about the note's
/// relocation. GNU ld keeps what kept notes reference, so the probe address
/// and the `.stapsdt.base` address in the note must stay valid.
#[test]
#[ignore = "Bald follows LLD here (gold PR 14861): code referenced only from .note.stapsdt is garbage-collected (probe address becomes 0)"]
fn pr_14861_note_stapsdt_keeps_probed_code() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "n",
        r#"
	.section .text.probed,"ax",@progbits
	.globl probed
probed:
	nop
.Lprobe:
	ret
	.section .stapsdt.base,"aG",@progbits,.stapsdt.base,comdat
	.weak _.stapsdt.base
	.hidden _.stapsdt.base
_.stapsdt.base:
	.space 1
	.section .note.stapsdt,"","note"
	.balign 4
	.4byte 992f-991f, 994f-993f, 3
991:	.asciz "stapsdt"
992:	.balign 4
993:	.8byte .Lprobe
	.8byte _.stapsdt.base
	.8byte 0
	.asciz "prov"
	.asciz "name"
	.asciz ""
994:	.balign 4
	.text
	.globl _start
_start:
	mov $60, %eax
	xor %edi, %edi
	syscall
"#,
    );
    let out = f.gold_ok(&["--gc-sections", "-static", "n.o", "-o", "n"]);
    assert!(!stderr(&out).contains("discarded"), "{}", stderr(&out));
    let note = f.section_bytes("n", ".note.stapsdt");
    let word = |at: usize| u64::from_le_bytes(note[at..at + 8].try_into().unwrap());
    let probed = f.symbol("n", "probed").expect("probed code was discarded");
    assert_eq!(word(20), probed + 1, "probe address");
    let (base, _, _) = f.section("n", ".stapsdt.base").expect(".stapsdt.base was discarded");
    assert_eq!(word(28), base, "probe base address");
}
