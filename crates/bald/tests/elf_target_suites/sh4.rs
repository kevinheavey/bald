//! C programs; `libstdcxx_programs` links C++.

use bald_test_support_base::cross::Cross;
use bald_test_support_dynamic::preemption::{Reference, Target, check_preemptible_references};
use std::path::Path;

fn setup() -> Option<Cross> {
    Cross::glibc::<false>(
        "sh4-linux-gnu-",
        &["qemu-sh4-static", "qemu-sh4"],
        "/usr/sh4-linux-gnu",
        "skipping: no sh4-linux-gnu toolchain, sysroot or qemu-sh4",
    )
}

fn hello() -> String {
    include_str!("../fixtures/glibc/hello_qsort.c").replace("ARCH", "sh4")
}

fn lib() -> String {
    include_str!("../fixtures/glibc/unwind_lib.c").replace("LIBNAME", "libsh")
}

fn main_c() -> String {
    include_str!("../fixtures/glibc/unwind_main.c").replace("LIBNAME", "libsh")
}

const TLS: &str = include_str!("../fixtures/glibc/tls_models.c");

#[test]
fn glibc_c_programs_run_static_dynamic_and_pie() {
    let Some(t) = setup() else {
        return;
    };
    t.write("hello.c", &hello());
    // Scrt1.o's literal pool holds R_SH_DIR32 words in .text, so SH-4
    // defaults to -z notext, as GNU ld links it; an explicit -z text still
    // refuses them.
    let error = t.fails(&["-O2", "-fPIE", "-pie", "-Wl,-z,text", "-o", "refused", "hello.c"]);
    assert!(
        error.contains("Scrt1.o:(.text+")
            && error.contains("relocation R_SH_DIR32 cannot be used against symbol `main'"),
        "{error}"
    );
    for &(exe, flags) in bald_test_support_base::cross::EXECUTABLE_MODES {
        let mut args = vec!["-O2", "-o", exe, "hello.c"];
        args.extend_from_slice(flags);
        t.cc(&args);
        t.expect(exe, "sh4 ok 12345 3\n");
    }
    let header = t.readelf(&["-h", "-l"], "pie");
    assert!(header.contains("Renesas / SuperH SH"), "{header}");
    assert!(header.contains("ELF32"), "{header}");
    assert!(header.contains("DYN (Position-Independent"), "{header}");
    // GNU ld's shlelf_linux image base and 64 KiB segment alignment.
    let fixed = t.readelf(&["-l"], "dynamic");
    assert!(fixed.contains("LOAD           0x000000 0x00400000 0x00400000") && fixed.contains("0x10000"), "{fixed}");
    // e_flags merge as GNU ld does: static glibc's objects are a mix of
    // sh1, sh2, sh2e and the sh2a-or-sh* variants.
    t.gnu(&["-O2", "-static", "-o", "static-gnu", "hello.c"]);
    assert_eq!(t.header_flags("static"), t.header_flags("static-gnu"));
}

#[test]
fn shared_libraries_copy_relocations_and_unwinding() {
    let Some(t) = setup() else {
        return;
    };
    t.write("lib.c", &lib());
    t.write("main.c", &main_c());
    std::fs::create_dir_all(t.path("bald")).unwrap();
    std::fs::create_dir_all(t.path("gnu")).unwrap();
    t.cc(&["-O2", "-fPIC", "-fexceptions", "-shared", "-pthread", "-o", "bald/libsh.so", "lib.c"]);
    t.gnu(&["-O2", "-fPIC", "-fexceptions", "-shared", "-pthread", "-o", "gnu/libsh.so", "lib.c"]);
    // The same dynamic relocations, against the same symbols, as GNU ld.
    assert_eq!(t.dynamic_relocations("bald/libsh.so", "R_SH_"), t.dynamic_relocations("gnu/libsh.so", "R_SH_"));
    let want = "ok 7 100 8\n";
    // Cover copy relocations, canonical PLT entries, and eager/lazy binding.
    for &(exe, flags) in bald_test_support_base::cross::DSO_MODES {
        let mut args = vec!["-O2", "-fexceptions", "-pthread", "-o", exe, "main.c"];
        args.extend_from_slice(flags);
        args.extend_from_slice(&["-Lbald", "-lsh"]);
        t.cc(&args);
        t.expect_in(exe, "bald", want);
        // Either linker's library under bald's executable.
        t.expect_in(exe, "gnu", want);
    }
    // GNU's PLT0 and lazy entries each take 28 bytes and preserve r2,
    // which carries the hidden aggregate-return pointer.
    for exe in ["lazy", "pie-lazy"] {
        let size = |section: &str| t.section_size(exe, section);
        assert_eq!(size(".plt"), 28 + size(".rela.plt") / 12 * 28, "{exe}");
    }
    let dynamic = t.readelf(&["-d"], "pie");
    assert!(dynamic.contains("TEXTREL"), "Scrt1.o's pool: {dynamic}");
    let relocations = t.readelf(&["-r"], "pie");
    assert!(relocations.contains("R_SH_DIR32") && relocations.contains("__libc_start_main"), "{relocations}");
}

#[test]
fn every_tls_model_matches_gnu_ld() {
    let Some(t) = setup() else {
        return;
    };
    t.write("tls.c", TLS);
    for model in ["global-dynamic", "local-dynamic", "initial-exec", "local-exec"] {
        for (kind, flags) in [
            ("exe", &["-no-pie"][..]),
            ("pie", &["-fPIE", "-pie"][..]),
            ("pic", &["-fPIC"][..]),
            ("static", &["-static"][..]),
        ] {
            bald_test_support_elf::cross_cases::tls_model(&t, model, kind, flags);
        }
    }
    // A fixed executable's own TLS module is known to be 1, so its GD
    // accesses need no loader writes to the module IDs in its GOT.
    let tls = |name| t.dynamic_relocations(name, "R_SH_").into_iter().filter(|r| r.contains("TLS")).collect::<Vec<_>>();
    assert!(tls("global-dynamic-pic").is_empty());
    // A shared library still needs module IDs and symbol offsets from the
    // loader. Compare those real records with GNU rather than requiring
    // redundant records for the executable's own module.
    let flags = ["-O2", "-ftls-model=global-dynamic", "-fPIC", "-shared"];
    let mut args = flags.to_vec();
    args.extend_from_slice(&["tls.c", "-o", "tls-bald.so"]);
    t.cc(&args);
    let mut args = flags.to_vec();
    args.extend_from_slice(&["tls.c", "-o", "tls-gnu.so"]);
    t.gnu(&args);
    let shared = tls("tls-bald.so");
    assert!(!shared.is_empty());
    assert_eq!(shared, tls("tls-gnu.so"));
}

#[test]
fn relocatable_output_keeps_addends_in_place() {
    let Some(t) = setup() else {
        return;
    };
    t.write("lib.c", &lib());
    t.write("main.c", &main_c());
    t.gnu(&["-O2", "-fexceptions", "-c", "main.c", "-o", "main.o"]);
    t.gnu(&["-O2", "-fexceptions", "-c", "lib.c", "-o", "lib.o"]);
    t.bald_ok(&["-m", "shlelf_linux", "-r", "main.o", "lib.o", "-o", "r.o"]);
    t.tool("ld", &["-r", "main.o", "lib.o", "-o", "gnu.o"]);
    // GNU ld and mold read SH addends from the relocated word; the records
    // carry 0, and the words carry the rebased addends — byte for byte what
    // GNU ld writes.
    let relocations = t.readelf(&["-r"], "r.o");
    assert!(relocations.contains(".rela.text"), "{relocations}");
    for line in relocations.lines().filter(|line| line.contains("R_SH_")) {
        assert!(line.split_whitespace().last() == Some("0"), "{line}");
    }
    // Not /dev/stdout: objcopy renames a temporary file over its output,
    // which as root replaces the /dev/stdout symlink.
    let text = |path: &str| {
        let out = format!("{path}.text");
        t.tool("objcopy", &["-O", "binary", "-j", ".text", path, &out]);
        std::fs::read(t.path(&out)).unwrap()
    };
    assert_eq!(text("r.o"), text("gnu.o"));
    t.cc(&["-pthread", "-o", "linked", "r.o"]);
    t.expect("linked", "ok 7 100 8\n");
}

#[test]
fn gc_sections_icf_and_emit_relocs() {
    let Some(t) = setup() else {
        return;
    };
    t.write("gc.c", include_str!("../fixtures/glibc/gc_icf.c"));
    t.cc(&["-O2", "-ffunction-sections", "-static", "-o", "gc", "gc.c", "-Wl,--gc-sections,--icf=all,--emit-relocs"]);
    t.expect("gc", "6 43\n");
    let addr = |name: &str| t.symbol("gc", name);
    assert_eq!(addr("unused"), None, "--gc-sections kept it");
    assert_eq!(addr("twin1"), addr("twin2"), "--icf=all did not fold");
    // --emit-relocs records follow the object convention: addend 0.
    let relocations = t.readelf(&["-r"], "gc");
    let text: Vec<&str> = relocations
        .lines()
        .skip_while(|line| !line.contains("'.rela.text'"))
        .filter(|line| line.contains("R_SH_"))
        .collect();
    assert!(!text.is_empty(), "{relocations}");
    assert!(text.iter().all(|line| line.split_whitespace().last() == Some("0")));
}

/// `f@GOTPLT` loads a function's address from a GOT slot, like `f@GOT`.
#[test]
fn gotplt_literals_reach_functions_in_and_outside_the_library() {
    let Some(t) = setup() else {
        return;
    };
    let call = |name: &str, callee: &str| {
        format!(
            "\t.globl {name}\n{name}:\n\tmov.l r12,@-r15\n\tmova 1f,r0\n\tmov.l 1f,r12\n\tadd r0,r12\n\
             \tmov.l 2f,r0\n\tmov.l @(r0,r12),r1\n\tjmp @r1\n\tmov.l @r15+,r12\n\
             \t.align 2\n1:\t.long _GLOBAL_OFFSET_TABLE_\n2:\t.long {callee}@GOTPLT\n"
        )
    };
    t.write("lib.s", &format!("\t.text\n{}{}", call("call_own", "own"), call("call_main", "from_main")));
    t.write("own.c", "int own(void) { return 5; }\n");
    t.write(
        "main.c",
        "#include <stdio.h>\nint call_own(void), call_main(void);\nint from_main(void) { return 6; }\n\
         int main(void) { printf(\"%d %d\\n\", call_own(), call_main()); return 0; }\n",
    );
    t.cc(&["-fPIC", "-shared", "lib.s", "own.c", "-o", "libplt.so"]);
    t.cc(&["-Wl,--export-dynamic", "main.c", "-L.", "-lplt", "-o", "shared"]);
    t.expect("shared", "5 6\n");
    t.cc(&["-static", "main.c", "lib.s", "own.c", "-o", "static"]);
    t.expect("static", "5 6\n");
}

#[test]
fn unsupported_forms_are_refused_by_name() {
    let Some(t) = setup() else {
        return;
    };
    let asm = |name: &str, text: &str| {
        t.write(&format!("{name}.s"), text);
        t.tool("as", &[&format!("{name}.s"), "-o", &format!("{name}.o")]);
    };
    // glibc's SH loader has no IRELATIVE; mold refuses ifunc here too.
    asm(
        "ifunc",
        "\t.text\n\t.globl f\n\t.type f,%gnu_indirect_function\nf:\n\trts\n\tnop\n\
         \t.globl _start\n_start:\n\tmov.l 1f,r0\n\trts\n\tnop\n\t.align 2\n1:\t.long f\n",
    );
    let out = t.bald(&["-m", "shlelf_linux", "ifunc.o", "-o", "ifunc"]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && err.contains("ifunc"), "{err}");
    // Relaxation-support branches and markers are valid even without --relax.
    asm(
        "branch",
        "\t.text\n\t.globl _start\n_start:\n\t.reloc ., R_SH_IND12W, other\n\tbra 0f\n\tnop\n\
         0:\trts\n\tnop\n\t.globl other\nother:\n\trts\n\tnop\n",
    );
    let out = t.bald(&["-m", "shlelf_linux", "branch.o", "-o", "branch"]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    asm("code", "\t.text\n\t.globl _start\n_start:\n\t.reloc ., R_SH_CODE, 0\n\trts\n\tnop\n");
    let out = t.bald(&["-m", "shlelf_linux", "code.o", "-o", "code"]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    // A big-endian emulation is not this target.
    let out = t.bald(&["-m", "shelf_linux", "-r", "branch.o", "-o", "big.o"]);
    assert!(!out.status.success());
    // SH's RELA dynamic relocations still read in-place addends in glibc.
    let out = t.bald(&["--no-apply-dynamic-relocs", "-r", "branch.o", "-o", "x.o"]);
    assert!(!out.status.success());
}

/// A PC-relative word, a call or a GOT-relative offset bound to an absolute
/// symbol cannot be carried out in a PIE or a shared library (it would land
/// at the load address plus the value): refused, as mold refuses REL32. A
/// GOT load, a `--defsym` value and a position-dependent executable are fine.
#[test]
fn pc_relative_references_to_absolute_symbols_are_refused_in_pic_output() {
    let Some(t) = setup() else {
        return;
    };
    let source = |name: &str, word: &str| {
        t.write(
            &format!("{name}.s"),
            &format!(
                "\t.text\n\t.globl f\nf:\n\trts\n\tnop\n\t.align 2\n\t{word}\n\
                 \t.globl abs1\n\t.hidden abs1\nabs1 = 0x5000\n"
            ),
        );
        t.tool("as", &[&format!("{name}.s"), "-o", &format!("{name}.o")]);
    };
    for (name, word, rtype) in [
        ("rel", ".long abs1 - .", "R_SH_REL32"),
        ("plt", ".long abs1@PLT", "R_SH_PLT32"),
        ("gotoff", ".long abs1@GOTOFF", "R_SH_GOTOFF"),
    ] {
        source(name, word);
        let object = format!("{name}.o");
        bald_test_support_elf::cross_cases::absolute_pic_refusal(&t, name, &object, rtype);
    }
    source("got", ".long abs1@GOT");
    t.bald_ok(&["-pie", "-e", "f", "got.o", "-o", "got"]);
    t.write("defsym.s", "\t.text\n\t.globl f\nf:\n\trts\n\tnop\n\t.align 2\n\t.long dabs - .\n");
    t.tool("as", &["defsym.s", "-o", "defsym.o"]);
    t.bald_ok(&["-pie", "-e", "f", "--defsym=dabs=0x5000", "defsym.o", "-o", "defsym"]);
}

/// In a shared library an offset from the GOT cannot reach a symbol the
/// loader may bind elsewhere: refused, as lld refuses it on the targets it
/// has. Calls through the PLT, -Bsymbolic, protected and hidden symbols, and
/// executables keep linking.
#[test]
fn pc_relative_references_to_preemptible_symbols_are_refused_in_shared_libraries() {
    let Some(t) = setup() else {
        return;
    };
    let assemble = |src: &Path| bald_test_support_elf::cross_cases::assemble(&t, src);
    let target = Target { header: "", ret: "rts\nnop", call: ".align 2\n.long fn@PLT", assemble: &assemble };
    check_preemptible_references(
        t.dir.path(),
        &target,
        &[Reference { name: "gotoff", body: ".align 2\n.long SYM@GOTOFF", rtype: "R_SH_GOTOFF" }],
    );
}

/// A shared library's PC-relative word that names a symbol the loader may bind
/// elsewhere is the loader's to fill, as in GNU ld. uClibc-ng's libc has such
/// words in its text, for `__errno_location`.
#[test]
fn preemptible_pc_relative_words_of_a_library_are_left_to_the_loader() {
    let Some(t) = setup() else {
        return;
    };
    t.write(
        "words.s",
        "\t.section .text.own,\"ax\"\n\t.globl own\n\t.type own,@function\nown:\n\trts\n\tmov #5,r0\n\t.text\n\
         \t.globl words\n\t.hidden words\nwords:\n\t.long own - .\n\t.long values + 4 - .\n",
    );
    t.write(
        "lib.c",
        "extern const int words[];\n\
         int read_words(void) { return ((int (*)(void))((char *)words + words[0]))() * 100\n\
           + *(int *)((char *)(words + 1) + words[1]); }\n",
    );
    t.write(
        "main.c",
        "#include <stdio.h>\nint read_words(void); int values[2] = {1, 7};\n\
         int own(void) { return 6; }\nint main(void) { printf(\"%d\\n\", read_words()); return 0; }\n",
    );
    for (personality, exe) in [("ld.bfd", "gnu"), ("ld.lld", "lld")] {
        let library = format!("lib{exe}.so");
        t.tool("gcc", &["-O2", "-fPIC", "-c", "words.s", "lib.c"]);
        t.bald_ok(&["--flavor", personality, "-shared", "words.o", "lib.o", "-o", &library]);
        let relocations = t.readelf(&["-r"], &library);
        assert_eq!(relocations.matches("R_SH_REL32").count(), 2, "{relocations}");
        t.cc(&["-O2", "-no-pie", "main.c", &library, "-o", exe]);
        t.expect(exe, "607\n");
        let refused = t.bald(&["--flavor", personality, "-shared", "-z", "text", "words.o", "-o", "refused.so"]);
        assert!(!refused.status.success(), "{personality}");
    }
}

/// `-z notext` is only SH-4's default, so LLD mode too gives a fixed program
/// canonical PLT entries and copies, and writes DT_TEXTREL only where there is
/// a text relocation. musl's loader does not relocate a program's text.
#[test]
fn fixed_programs_need_no_text_relocations_in_either_mode() {
    let Some(t) = setup() else {
        return;
    };
    t.write("lib.c", "int v = 3; int f(int a) { return a + v; }\n");
    t.write(
        "main.c",
        "extern int v; int f(int); int (*volatile p)(int);\nvoid _start(void) { p = f; f(v); for (;;); }\n",
    );
    t.tool("gcc", &["-O2", "-fPIC", "-c", "lib.c"]);
    t.tool("gcc", &["-O2", "-fno-pic", "-fno-pie", "-c", "main.c"]);
    for personality in ["ld.bfd", "ld.lld"] {
        t.bald_ok(&["--flavor", personality, "-shared", "lib.o", "-o", "lib.so"]);
        t.bald_ok(&["--flavor", personality, "main.o", "lib.so", "-o", "main"]);
        let relocations = t.readelf(&["-r"], "main");
        assert!(relocations.contains("R_SH_COPY") && !relocations.contains("R_SH_DIR32"), "{relocations}");
        for image in ["lib.so", "main"] {
            let dynamic = t.readelf(&["-d"], image);
            assert!(!dynamic.contains("TEXTREL"), "{personality} {image}: {dynamic}");
        }
    }
}

/// `_GLOBAL_OFFSET_TABLE_[0]` holds `_DYNAMIC` in a library without a PLT
/// too: uClibc-ng's own loader is one, and finds itself through that word.
/// `--verbose` names the target as the toolchain's ld does, which uClibc-ng
/// copies into its libc.so script.
#[test]
fn the_got_starts_with_the_dynamic_section_without_a_plt() {
    let Some(t) = setup() else {
        return;
    };
    t.write(
        "got0.s",
        "\t.text\n\t.globl got0\n\t.type got0,@function\ngot0:\n\tmov.l r12,@-r15\n\tmova 1f,r0\n\tmov.l 1f,r12\n\
         \tadd r0,r12\n\tmov.l @r12,r0\n\trts\n\tmov.l @r15+,r12\n\t.align 2\n1:\t.long _GLOBAL_OFFSET_TABLE_\n\
         \t.long v@GOT\n\t.data\n\t.globl v\n\t.hidden v\nv:\t.long 1\n",
    );
    t.write(
        "main.c",
        "#include <stdio.h>\nunsigned got0(void);\nint main(void) { printf(\"%x\\n\", got0()); return 0; }\n",
    );
    t.tool("as", &["got0.s", "-o", "got0.o"]);
    for (personality, exe) in [("ld.bfd", "gnu"), ("ld.lld", "lld")] {
        let library = format!("lib{exe}.so");
        t.bald_ok(&["--flavor", personality, "-shared", "got0.o", "-o", &library]);
        let (dynamic, _) = t.section(&library, ".dynamic").unwrap();
        t.cc(&["-O2", "main.c", &library, "-o", exe]);
        t.expect(exe, &format!("{dynamic:x}\n"));
    }
    let script = t.bald(&["-m", "shlelf_linux", "--verbose"]);
    let script = String::from_utf8_lossy(&script.stdout).into_owned();
    assert!(script.contains("OUTPUT_FORMAT(\"elf32-sh-linux\""), "{script}");
}
