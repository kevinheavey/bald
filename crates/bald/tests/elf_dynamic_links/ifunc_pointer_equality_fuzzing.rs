#![cfg(target_os = "linux")]

use bald_test_support_base::elf_tools::m32_links;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::gcc::{AARCH64, ARM, I386, PPC32, PPC64LE, RISCV64, SPARC64, Target, X86_64, bald_bin};
use bald_test_support_host_tools::skip_unless;

/// A `-Bsymbolic-functions` library defining an exported IFUNC `f`, a data
/// word naming it, a GOT load of it and (with `call`) a call to it; the PIE
/// program defines its own `f`, which interposes wherever the library's
/// reference stays preemptible. Returns the program's output.
fn bsymbolic_functions_ifunc(target: &Target, call: bool) -> String {
    let dir = tempfile::tempdir().expect("temp dir");
    let bin = bald_bin(dir.path(), &["ld", "ld.lld"]);
    std::fs::write(
        dir.path().join("lib.c"),
        format!(
            "static int two(void) {{ return 2; }}\n\
             static int (*res(unsigned long hwcap))(void) {{ return two; }}\n\
             int f(void) __attribute__((ifunc(\"res\")));\n\
             int (*lib_tab[])(void) = {{ f }};\n\
             int (*lib_code(void))(void) {{ return f; }}\n\
             int lib_call(void) {{ return {}; }}\n",
            if call { "f()" } else { "0" }
        ),
    )
    .expect("write lib.c");
    std::fs::write(
        dir.path().join("main.c"),
        "#include <stdio.h>\n\
         int f(void) { return 7; }\n\
         extern int (*lib_tab[])(void);\nint (*lib_code(void))(void);\nint lib_call(void);\n\
         int main(void) { printf(\"call=%d tab=%d code=%d\\n\", lib_call(), lib_tab[0](), lib_code()()); return 0; }\n",
    )
    .expect("write main.c");
    target
        .gcc(dir.path(), &bin)
        .args(["-O2", "-fPIC", "-shared", "-Wl,-Bsymbolic-functions", "lib.c", "-o", "libf.so"])
        .checked_as("link library");
    target
        .gcc(dir.path(), &bin)
        .args(["-O2", "-fPIE", "-pie", "main.c", "./libf.so", "-Wl,-rpath,.", "-o", "prog"])
        .checked_as("link program");
    target.run(dir.path(), "prog")
}

/// GNU ld 2.44's i386 and RISC-V backends, like its x86-64 one, keep a
/// shared library's *data word* naming its own exported IFUNC symbolic under
/// `-Bsymbolic-functions` (`R_386_32 f`, `R_RISCV_64 f`), while its GOT slot
/// binds locally (`IRELATIVE`): the program's definition of `f` interposes
/// on `lib_tab[0]` and the program prints `call=0 tab=7 code=2`.
#[test]
fn i386_gnu_bsymbolic_functions_data_word_naming_ifunc_stays_symbolic() {
    skip_unless!(I386.usable());
    skip_unless!(m32_links("gcc"), "skipping: gcc -m32 cannot link (no i386 multilib)");
    assert_eq!(
        bsymbolic_functions_ifunc(&I386, false),
        "call=0 tab=7 code=2\n",
        "GNU ld keeps an i386 data word naming an exported IFUNC symbolic under -Bsymbolic-functions \
         (R_386_32, so the program's f interposes); bald writes R_386_IRELATIVE"
    );
}

/// GNU keeps the RISC-V data word interposable while its GOT uses the local resolver.
#[test]
fn riscv64_gnu_bsymbolic_functions_data_word_and_got_keep_distinct_bindings() {
    skip_unless!(RISCV64.usable());
    assert_eq!(bsymbolic_functions_ifunc(&RISCV64, false), "call=0 tab=7 code=2\n");
}

/// arm-linux-gnueabihf-ld (2.42) treats an `STT_GNU_IFUNC` as a function
/// for `-Bsymbolic-functions` even when the library calls it: the call goes
/// through the library's own `.iplt` slot (`R_ARM_IRELATIVE`), and the data
/// word and GOT slot are `R_ARM_IRELATIVE` too, so a program that defines
/// its own `f` does not interpose on any of them (`call=2 tab=2 code=2`).
#[test]
fn arm_gnu_bsymbolic_functions_binds_called_ifunc_locally() {
    skip_unless!(ARM.usable());
    assert_eq!(
        bsymbolic_functions_ifunc(&ARM, true),
        "call=2 tab=2 code=2\n",
        "GNU ld's ARM backend binds a called IFUNC locally under -Bsymbolic-functions; bald leaves it \
         preemptible so the program's definition interposes"
    );
}

/// Links `lib.c` (with `flags`) into an ARM shared library whose
/// `lib_check()` compares its own data word naming an IFUNC with
/// `dlsym(RTLD_DEFAULT, "f")`, and returns what the program prints.
fn arm_library_word_vs_dlsym(lib: &str, flags: &[&str], map: Option<&str>) -> String {
    let dir = tempfile::tempdir().expect("temp dir");
    let bin = bald_bin(dir.path(), &["ld", "ld.lld"]);
    std::fs::write(dir.path().join("lib.c"), lib).expect("write lib.c");
    std::fs::write(
        dir.path().join("main.c"),
        "#include <stdio.h>\nint lib_check(void);\nint main(void) { printf(\"%d\\n\", lib_check()); return 0; }\n",
    )
    .expect("write main.c");
    let mut link = ARM.gcc(dir.path(), &bin);
    link.args(["-O2", "-fPIC", "-shared"]).args(flags);
    if let Some(map) = map {
        std::fs::write(dir.path().join("lib.map"), map).expect("write lib.map");
        link.arg("-Wl,--version-script=lib.map");
    }
    link.args(["lib.c", "-ldl", "-o", "libf.so"]).checked_as("link library");
    ARM.gcc(dir.path(), &bin)
        .args(["-O2", "main.c", "./libf.so", "-Wl,-rpath,.", "-ldl", "-o", "prog"])
        .checked_as("link program");
    ARM.run(dir.path(), "prog")
}

/// arm-linux-gnueabihf-ld (2.42) exports `f` as `STT_GNU_IFUNC` at its
/// resolver and writes a data word naming the IFUNC as `R_ARM_IRELATIVE`, so
/// the library's own `lib_tab[0] == dlsym(RTLD_DEFAULT, "f")` (prints `1`;
/// ppc64le and s390x `ld` 2.42 do the same). x86-64, AArch64 and RISC-V
/// agree with GNU ld.
#[test]
fn arm_gnu_exported_local_ifunc_data_word_matches_its_export() {
    skip_unless!(ARM.usable());
    let protected = arm_library_word_vs_dlsym(
        "#define _GNU_SOURCE\n#include <dlfcn.h>\n\
         static int two(void) { return 2; }\n\
         static int (*res(unsigned long hwcap))(void) { return two; }\n\
         __attribute__((visibility(\"protected\"))) int f(void) __attribute__((ifunc(\"res\")));\n\
         int (*lib_tab[])(void) = { f };\n\
         int lib_check(void) { return lib_tab[0] == (int (*)(void))dlsym(RTLD_DEFAULT, \"f\"); }\n",
        &["-Wl,-Bsymbolic-functions"],
        None,
    );
    let versioned = arm_library_word_vs_dlsym(
        "#define _GNU_SOURCE\n#include <dlfcn.h>\n\
         static int two(void) { return 2; }\n\
         static int (*res(unsigned long hwcap))(void) { return two; }\n\
         int f_impl(void) __attribute__((ifunc(\"res\"), symver(\"f@@V1\")));\n\
         int (*lib_tab[])(void) = { f_impl };\n\
         int lib_check(void) { return lib_tab[0] == (int (*)(void))dlsym(RTLD_DEFAULT, \"f\"); }\n",
        &[],
        Some("V1 { global: f; lib_check; local: *; };\n"),
    );
    assert_eq!(
        (protected.as_str(), versioned.as_str()),
        ("1\n", "1\n"),
        "GNU ld writes R_ARM_IRELATIVE for a library's data word naming an IFUNC it binds itself but \
         exports at its resolver; bald points the word at the .iplt stub (protected under \
         -Bsymbolic-functions, then symver alias)"
    );
}

/// The program for the two x86-64 tests: an exported (`-rdynamic`) IFUNC
/// defined in a `-fPIC` but non-PIE executable, whose address the program
/// loads from its GOT and also looks up with `dlsym`.
fn x86_64_pic_executable_ifunc(lld: bool) -> String {
    let dir = tempfile::tempdir().expect("temp dir");
    let bin = bald_bin(dir.path(), &["ld", "ld.lld"]);
    std::fs::write(
        dir.path().join("main.c"),
        "#define _GNU_SOURCE\n#include <stdio.h>\n#include <dlfcn.h>\n\
         static int one(void) { return 1; }\n\
         static int (*res(void))(void) { return one; }\n\
         int f(void) __attribute__((ifunc(\"res\")));\n\
         int main(void) {\n\
           int (*volatile p)(void) = f;\n\
           void *d = dlsym(RTLD_DEFAULT, \"f\");\n\
           printf(\"%d %d\\n\", p(), p == (int (*)(void))d);\n\
           return 0;\n\
         }\n",
    )
    .expect("write main.c");
    let mut link = X86_64.gcc(dir.path(), &bin);
    if lld {
        link.arg("-fuse-ld=lld");
    }
    link.args(["-O2", "-fPIC", "-no-pie", "-rdynamic", "main.c", "-ldl", "-o", "prog"]).checked_as("link program");
    X86_64.run(dir.path(), "prog")
}

/// The program's only references to its own IFUNC `f` are GOT loads
/// (`R_X86_64_REX_GOTPCRELX`). GNU ld 2.44 fills the GOT slot with
/// `R_X86_64_IRELATIVE` and exports `f` as `STT_GNU_IFUNC` at its resolver,
/// so `dlsym` (and any library's `GLOB_DAT`) yields the same implementation
/// address as the program's own `&f`: `1 1`.
#[test]
fn x86_64_gnu_pic_non_pie_exported_ifunc_keeps_one_address() {
    skip_unless!(X86_64.usable());
    assert_eq!(
        x86_64_pic_executable_ifunc(false),
        "1 1\n",
        "GNU ld exports a GOT-only IFUNC of a non-PIE executable as STT_GNU_IFUNC, matching its IRELATIVE \
         GOT slot; bald exports the .iplt stub, so dlsym disagrees with &f"
    );
}

/// LLD 23 keeps a non-PIE executable's IFUNC that is reached only through
/// the GOT non-canonical: the GOT slot is `R_X86_64_IRELATIVE` and `.dynsym`
/// exports `f` as `STT_GNU_IFUNC` at its resolver, so `dlsym` and `&f` agree
/// (`1 1`).
#[test]
fn x86_64_lld_pic_non_pie_exported_ifunc_got_slot_is_irelative() {
    skip_unless!(X86_64.usable());
    assert_eq!(
        x86_64_pic_executable_ifunc(true),
        "1 1\n",
        "LLD gives a GOT-only IFUNC of a non-PIE executable an IRELATIVE GOT slot, matching its \
         STT_GNU_IFUNC export; bald puts the .iplt stub's address in the slot"
    );
}

/// One translation unit takes the address of its own IFUNC `f`
/// PC-relatively (`lea f(%rip)`, `R_X86_64_PC32`: the `.iplt` stub), while
/// a data word and the other unit's GOT load name it too. Prints whether
/// each of those equals the first unit's `&f`, then `dlsym`'s answer.
fn x86_64_gnu_pc_relative_ifunc(mode: &str) -> String {
    let dir = tempfile::tempdir().expect("temp dir");
    let bin = bald_bin(dir.path(), &["ld"]);
    let visibility = if mode == "protected" { "__attribute__((visibility(\"protected\"))) " } else { "" };
    std::fs::write(
        dir.path().join("def.c"),
        format!(
            "static int two(void) {{ return 2; }}\n\
             static int (*res(void))(void) {{ return two; }}\n\
             {visibility}int f(void) __attribute__((ifunc(\"res\")));\n\
             int (*code(void))(void) {{ return f; }}\n\
             int (*const word)(void) = f;\n"
        ),
    )
    .expect("write def.c");
    std::fs::write(
        dir.path().join("main.c"),
        "#define _GNU_SOURCE\n#include <stdio.h>\n#include <dlfcn.h>\n\
         int f(void); int (*code(void))(void); extern int (*const word)(void);\n\
         int (*data)(void) = f;\n\
         int main(void) {\n\
           int (*volatile got)(void) = f;\n\
           void *d = dlsym(RTLD_DEFAULT, \"f\");\n\
           printf(\"%d %d %d %d %d\\n\", code()(), got == code(), word == code(), data == code(),\n\
                  !d || d == (void *)code());\n\
           return 0;\n\
         }\n",
    )
    .expect("write main.c");
    let gcc = |args: &[&str]| X86_64.gcc(dir.path(), &bin).args(["-O2"]).args(args).checked_as("gcc");
    match mode {
        "protected" => {
            gcc(&["-fPIC", "-shared", "def.c", "-o", "libdef.so"]);
            gcc(&["-fPIE", "-pie", "main.c", "./libdef.so", "-Wl,-rpath,.", "-ldl", "-o", "prog"]);
        }
        _ => {
            gcc(&["-fPIE", "-c", "def.c", "main.c"]);
            gcc(&[mode, "-rdynamic", "main.o", "def.o", "-ldl", "-o", "prog"]);
        }
    }
    X86_64.run(dir.path(), "prog")
}

/// In x86-64 PIC output a PC-relative address of an IFUNC is its `.iplt`
/// stub, so GOT slots, data words and the export share the stub (as LLD,
/// and GNU ld on RISC-V, do). GNU ld 2.44 gives the GOT slot and the words
/// the resolver's answer (`IRELATIVE`), and `&f` compares unequal.
#[test]
fn x86_64_gnu_pic_pc_relative_ifunc_address_is_shared_by_got_and_words() {
    skip_unless!(X86_64.usable());
    for mode in ["-pie", "-static-pie", "protected"] {
        assert_eq!(x86_64_gnu_pc_relative_ifunc(mode), "2 1 1 1 1\n", "{mode}");
    }
}

/// One file addresses an IFUNC PC-relatively (its canonical stub), another
/// loads it from the GOT in a form no linker relaxes. `binding` declares
/// `f`; a local `f` has both references in one file. `same()` returns 1
/// when the two addresses agree.
fn unrelaxed_got_load(arch: &Target, def: &str, load: &str, binding: &str) {
    let dir = tempfile::tempdir().expect("temp dir");
    let bin = bald_bin(dir.path(), &["ld", "ld.lld"]);
    let write = |name: &str, text: &str| std::fs::write(dir.path().join(name), text).expect("write source");
    let sources: &[&str] = if binding.is_empty() {
        write("one.s", &format!("{def}{load}"));
        &["one.s"]
    } else {
        write("def.s", &format!("{binding}\n{def}"));
        write("load.s", &format!("{load}{}", if binding.contains("hidden") { ".hidden f\n" } else { "" }));
        &["def.s", "load.s"]
    };
    write("main.c", "#include <stdio.h>\nint same(void);\nint main(void) { printf(\"%d\\n\", same()); return 0; }\n");
    for linker in ["-fuse-ld=bfd", "-fuse-ld=lld"] {
        arch.gcc(dir.path(), &bin)
            .args([linker, "-fPIE", "-pie", "-Wa,--noexecstack", "main.c"])
            .args(sources)
            .args(["-o", "prog"])
            .checked_as("link");
        assert_eq!(arch.run(dir.path(), "prog"), "1\n", "{linker} {binding:?}");
    }
}

const IFUNC_BINDINGS: [&str; 4] = ["", ".globl f\n.hidden f", ".globl f\n.protected f", ".globl f"];

/// A `cmp f@GOTPCREL(%rip)` in a PIC image cannot relax: with a canonical
/// stub it needs an ordinary GOT slot, which GNU mode once never made (a
/// failed link, or the resolver's answer for a local IFUNC).
#[test]
fn x86_64_unrelaxed_got_load_reads_the_canonical_ifunc_stub() {
    skip_unless!(X86_64.usable());
    let def = ".text\nimpl: ret\n.type f,@gnu_indirect_function\nf: lea impl(%rip),%rax\nret\n\
               .globl addr\n.hidden addr\naddr: lea f(%rip),%rax\nret\n";
    let load = ".text\n.globl same\n.hidden addr\nsame: call addr\nxor %ecx,%ecx\ncmp f@GOTPCREL(%rip),%rax\n\
                sete %cl\nmov %ecx,%eax\nret\n";
    for binding in IFUNC_BINDINGS {
        unrelaxed_got_load(&X86_64, def, load, binding);
    }
}

/// The RISC-V counterpart, with `R_RISCV_GOT_HI20`.
#[test]
fn riscv64_got_load_reads_the_canonical_ifunc_stub() {
    skip_unless!(RISCV64.usable());
    let def = ".text\nimpl: ret\n.type f,@gnu_indirect_function\nf: lla a0,impl\nret\n\
               .globl addr\n.hidden addr\naddr: lla a0,f\nret\n";
    let load = ".text\n.option pic\n.globl same\n.hidden addr\nsame: mv t2,ra\njal addr\nla t1,f\nxor a0,a0,t1\n\
                seqz a0,a0\njr t2\n";
    for binding in IFUNC_BINDINGS {
        unrelaxed_got_load(&RISCV64, def, load, binding);
    }
}

/// `-mcmodel=medany` code in a fixed-position program computes an IFUNC's
/// address from the program counter, which gives its stub. A GOT load, a data
/// word and a library must see that same address, not the implementation's.
#[test]
fn riscv64_gnu_medany_ifunc_address_is_the_one_everything_sees() {
    skip_unless!(RISCV64.usable());
    let dir = tempfile::tempdir().expect("temp dir");
    let bin = bald_bin(dir.path(), &["ld", "ld.lld"]);
    for (name, text) in [
        (
            "direct.c",
            "static int two(void) { return 2; }\nstatic int (*res(void))(void) { return two; }\n\
             int f(void) __attribute__((ifunc(\"res\")));\nint (*direct(void))(void) { return f; }\n",
        ),
        ("got.c", "int f(void);\nint (*table[])(void) = { f };\nint (*got(void))(void) { return f; }\n"),
        ("lib.c", "int f(void);\nint (*library(void))(void) { return f; }\n"),
        (
            "main.c",
            "#include <stdio.h>\ntypedef int (*fn)(void);\nfn direct(void), got(void), library(void);\n\
             extern fn table[];\nint main(void) {\n  printf(\"got=%d table=%d library=%d calls=%d\\n\", got() == direct(),\n\
             table[0] == direct(), library() == direct(), got()() + table[0]() + library()());\n  return 0;\n}\n",
        ),
    ] {
        std::fs::write(dir.path().join(name), text).expect("write a source");
    }
    let gcc = |args: &[&str], what: &str| RISCV64.gcc(dir.path(), &bin).arg("-O2").args(args).checked_as(what);
    gcc(&["-fno-pie", "-mcmodel=medany", "-c", "direct.c", "main.c"], "compile the program");
    gcc(&["-fPIC", "-c", "got.c", "lib.c"], "compile GOT code");
    gcc(&["-shared", "lib.o", "-o", "libf.so"], "link the library");
    let own = ["-no-pie", "direct.o", "main.o", "got.o"];
    gcc(&[&own[..], &["./libf.so", "-Wl,-rpath,.", "-o", "dynamic"]].concat(), "link a dynamic program");
    gcc(&[&own[..], &["lib.o", "-static", "-o", "static"]].concat(), "link a static program");
    for program in ["dynamic", "static"] {
        assert_eq!(RISCV64.run(dir.path(), program), "got=1 table=1 library=1 calls=6\n", "{program}");
    }
}

/// Instructions of [`gnu_pic_code_address_of_an_ifunc_is_the_one_everything_sees`] for a target:
/// the implementation's `return x + 1`, then the code address of `NAME` and
/// what its GOT slot holds, each returned.
struct IfuncAddresses {
    arch: &'static str,
    target: Target,
    implementation: &'static str,
    direct: &'static str,
    got: &'static str,
    word: &'static str,
}

const IFUNC_ADDRESSES: [IfuncAddresses; 5] = [
    IfuncAddresses {
        arch: "AArch64",
        target: AARCH64,
        implementation: "add w0, w0, 1\nret",
        direct: "adrp x0, NAME\nadd x0, x0, :lo12:NAME\nret",
        got: "adrp x0, :got:NAME\nldr x0, [x0, :got_lo12:NAME]\nret",
        word: ".xword",
    },
    IfuncAddresses {
        arch: "ARM",
        target: ARM,
        implementation: "add r0, r0, #1\nbx lr",
        direct: "ldr r0, 1f\n2: add r0, pc, r0\nbx lr\n1: .word NAME - (2b + 8)",
        got: "ldr r0, 1f\nldr r1, 2f\n3: add r1, pc, r1\nldr r0, [r1, r0]\nbx lr\n\
              1: .word NAME(GOT)\n2: .word _GLOBAL_OFFSET_TABLE_ - (3b + 8)",
        word: ".word",
    },
    IfuncAddresses {
        arch: "PowerPC",
        target: PPC32,
        implementation: "addi 3, 3, 1\nblr",
        direct: "mflr 0\nbcl 20, 31, 1f\n1: mflr 3\nmtlr 0\naddis 3, 3, (NAME - 1b)@ha\n\
                 addi 3, 3, (NAME - 1b)@l\nblr",
        got: "mflr 0\nbcl 20, 31, 1f\n1: mflr 3\nmtlr 0\naddis 3, 3, (_GLOBAL_OFFSET_TABLE_ - 1b)@ha\n\
              addi 3, 3, (_GLOBAL_OFFSET_TABLE_ - 1b)@l\nlwz 3, NAME@got(3)\nblr",
        word: ".long",
    },
    IfuncAddresses {
        arch: "PowerPC64 LE",
        target: PPC64LE,
        implementation: "addi 3, 3, 1\nblr",
        direct: "0: addis 2, 12, .TOC. - 0b@ha\naddi 2, 2, .TOC. - 0b@l\n.localentry SELF, . - 0b\n\
                 addis 3, 2, NAME@toc@ha\naddi 3, 3, NAME@toc@l\nblr",
        got: "0: addis 2, 12, .TOC. - 0b@ha\naddi 2, 2, .TOC. - 0b@l\n.localentry SELF, . - 0b\n\
              addis 3, 2, NAME@got@ha\nld 3, NAME@got@l(3)\nblr",
        word: ".quad",
    },
    IfuncAddresses {
        arch: "SPARC64",
        target: SPARC64,
        implementation: "retl\nadd %o0, 1, %o0",
        direct: "rd %pc, %o1\nldsw [%o1 + 20], %o0\nadd %o1, 20, %o1\nretl\nadd %o0, %o1, %o0\n\
                 .word NAME - .",
        got: "rd %pc, %o1\nsethi %pc22(_GLOBAL_OFFSET_TABLE_ + 4), %o2\n\
              or %o2, %pc10(_GLOBAL_OFFSET_TABLE_ + 8), %o2\nadd %o1, %o2, %o1\n\
              sethi %gdop_hix22(NAME), %o3\nxor %o3, %gdop_lox10(NAME), %o3\nretl\n\
              ldx [%o1 + %o3], %o0, %gdop(NAME)",
        word: ".xword",
    },
];

/// An address that code computes for its own module's IFUNC can only be the
/// stub, so a PIE's or a library's GOT slots, data words and export are that
/// stub too. GNU mode gave them the resolver's answer on these targets, and
/// two pointers to the function compared unequal.
#[test]
fn gnu_pic_code_address_of_an_ifunc_is_the_one_everything_sees() {
    for IfuncAddresses { arch, target, implementation, direct, got, word } in IFUNC_ADDRESSES {
        if !target.usable() {
            eprintln!("skipping: no {arch} tools");
            continue;
        }
        let dir = tempfile::tempdir().expect("temp dir");
        let bin = bald_bin(dir.path(), &["ld"]);
        let function = |name: &str, kind: &str, body: &str, of: &str| {
            let body = body.replace("NAME", of).replace("SELF", name);
            format!(".globl {name}\n.type {name}, %{kind}\n.p2align 3\n{name}:\n{body}\n")
        };
        for (visibility, modes) in [("hidden", &["-pie"][..]), ("protected", &["-pie", "-shared"])] {
            let source = [
                ".text\n".to_string(),
                function("impl", "function", implementation, "").replace(".globl impl", ".hidden impl\n.globl impl"),
                function("f", "gnu_indirect_function", direct, "impl"),
                format!(".{visibility} f\n"),
                function("direct", "function", direct, "f"),
                function("got", "function", got, "f"),
                format!(".data\n.p2align 3\n.globl word\nword: {word} f\n.section .note.GNU-stack,\"\",%progbits\n"),
            ];
            std::fs::write(dir.path().join("f.s"), source.concat()).expect("write f.s");
            std::fs::write(
                dir.path().join("main.c"),
                "#include <stdio.h>\ntypedef int (*fn)(int);\nfn direct(void), got(void);\nextern fn word;\nint f(int);\n\
                 int main(void) {\n  fn d = direct(), g = got(), m = f;\n\
                 printf(\"got=%d word=%d main=%d calls=%d\\n\", g == d, word == d, m == d, d(1) + g(1) + word(1) + m(1));\n\
                 return 0;\n}\n",
            )
            .expect("write main.c");
            let gcc = |args: &[&str]| target.gcc(dir.path(), &bin).args(["-O2", "-fPIC"]).args(args).checked_as("gcc");
            for &mode in modes {
                let definition = if mode == "-shared" {
                    gcc(&["-shared", "f.s", "-o", "libf.so"]);
                    "./libf.so"
                } else {
                    "f.s"
                };
                gcc(&["-pie", "main.c", definition, "-Wl,-rpath,.", "-o", "prog"]);
                let printed = target.run(dir.path(), "prog");
                assert_eq!(printed, "got=1 word=1 main=1 calls=8\n", "{arch} {visibility} {mode}");
            }
        }
    }
}
