//! LTO issues.

use super::*;

const DATALAYOUT: &str = "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128\"\n\
                          target triple = \"x86_64-unknown-linux-gnu\"\n";

/// LLD #38738: LLD appended the LTO output object after all native objects,
/// so `.init_array` entries from bitcode ran after those of native objects
/// that followed the bitcode on the command line. GNU ld (with the LLVM
/// plugin) keeps command-line order: a.o, b.bc, c.o gives ca, cb, cc.
#[test]
#[ignore = "Deliberate choice (LLD #38738): the LTO object's .init_array entries come after later native objects'"]
fn lld_38738_lto_init_array_keeps_command_line_order() {
    let Some(f) = Fixture::new(&["clang", "llvm-nm"]) else { return };
    let ctor = |x: &str| format!("volatile int v{x};\n__attribute__((constructor)) void c{x}(void) {{ v{x} = 1; }}\n");
    let a = f.cc("clang", "ca.c", &format!("{}void _start(void) {{}}\n", ctor("a")), &["-O1"]);
    let b = f.cc("clang", "cb.c", &ctor("b"), &["-O1", "-flto"]);
    let c = f.cc("clang", "cc.c", &ctor("c"), &["-O1"]);
    let out = f.path("out");
    f.link_ok(&[a.as_os_str(), b.as_os_str(), c.as_os_str(), "-o".as_ref(), out.as_os_str()]);
    let entries: Vec<u64> = section_bytes(&out, ".init_array")
        .chunks(8)
        .map(|chunk| u64::from_le_bytes(chunk.try_into().unwrap()))
        .collect();
    let want: Vec<u64> = ["ca", "cb", "cc"].iter().map(|name| symbol(&out, name).unwrap()).collect();
    assert_eq!(entries, want, ".init_array must list ca, cb, cc in command-line order");
}

/// LLD #47163: a bitcode common symbol (`@b`, size 8, align 4) merged with a
/// native `.comm b,4,16` lost the native object's 16-byte alignment, since
/// the LTO output's symbol replaced the merged one.
#[test]
fn lld_47163_lto_common_keeps_largest_alignment() {
    let Some(f) = Fixture::new(&["llvm-as", "llvm-mc", "llvm-nm"]) else { return };
    let ir = f.write("common.ll", &format!("{DATALAYOUT}@b = common global i64 0, align 4\n"));
    let bitcode = f.path("common.bc.o");
    output_ok(Command::new("llvm-as").arg(&ir).arg("-o").arg(&bitcode), "llvm-as");
    let native = f.asm("common2", ".comm b,4,16\n.globl _start\n_start: ret\n.data\n.byte 1\n");
    for (label, inputs) in [("bitcode first", [&bitcode, &native]), ("native first", [&native, &bitcode])] {
        let out = f.path("out");
        f.link_ok(&[inputs[0].as_os_str(), inputs[1].as_os_str(), "-o".as_ref(), out.as_os_str()]);
        let b = symbol(&out, "b").unwrap();
        assert_eq!(b % 16, 0, "{label}: b at {b:#x}");
        let (_, _, size, align) = section(&out, ".bss").unwrap();
        assert!(size >= 8 && align >= 16, "{label}: .bss size {size}, alignment {align}");
    }
}

/// LLD #47246: ThinLTO with `--save-temps` hit an assertion in the bitcode
/// writer when the input file name was not ASCII (`thin£.o`).
#[test]
fn lld_47246_thinlto_save_temps_with_non_ascii_file_name() {
    let Some(f) = Fixture::new(&["llvm-as", "opt", "llvm-nm"]) else { return };
    let ir = f.write("t.ll", &format!("{DATALAYOUT}@_start = global i32 0\n"));
    let regular = f.path("reg£.o");
    output_ok(Command::new("llvm-as").arg(&ir).arg("-o").arg(&regular), "llvm-as");
    let thin = f.path("thin£.o");
    output_ok(Command::new("opt").arg("-module-summary").arg(&ir).arg("-o").arg(&thin), "opt");
    for input in [regular, thin] {
        let out = input.with_extension("out");
        f.link_ok(&[input.as_os_str(), "-o".as_ref(), out.as_os_str(), "--save-temps".as_ref()]);
        assert!(symbol(&out, "_start").is_some(), "{}", input.display());
    }
}

/// LLD #51346: LTO marks `--wrap`ped symbols weak to block IPO, and LLD
/// should restore the original binding afterwards; it no longer did, so the
/// shared library exported `foo` WEAK under LTO but GLOBAL without it.
#[test]
#[ignore = "Bald has this bug (LLD #51346): a --wrap'ed symbol defined in bitcode is exported WEAK instead of GLOBAL"]
fn lld_51346_wrapped_symbol_binding_restored_after_lto() {
    let Some(f) = Fixture::new(&["clang"]) else { return };
    for (label, flags) in [("native", &["-O1", "-fPIC"][..]), ("lto", &["-O1", "-fPIC", "-flto"][..])] {
        let obj = f.cc("clang", &format!("wrap_{label}.c"), "void foo(void) {}\n", flags);
        let out = f.path(&format!("lib{label}.so"));
        f.link_ok(&[
            "-shared".as_ref(),
            "--wrap".as_ref(),
            "foo".as_ref(),
            obj.as_os_str(),
            "-o".as_ref(),
            out.as_os_str(),
        ]);
        let dynsym = readelf_stdout(&["-W", "--dyn-syms"], &out);
        let line = dynsym
            .lines()
            .find(|line| line.split_whitespace().last() == Some("foo"))
            .unwrap_or_else(|| panic!("{label}: foo not exported:\n{dynsym}"));
        assert!(line.contains("GLOBAL"), "{label}: {line}");
    }
}

/// LLD #56045: with regular LTO, a module whose COMDAT holds only the
/// deleting destructor D0 (from `make_shared`) linked before one whose D5
/// COMDAT holds D0, D1 (an alias of D2) and D2 left D1 aliasing an
/// `available_externally` D2: "Alias must point to a definition", a broken
/// module and a crash. The link must succeed in either order.
#[test]
fn lld_56045_lto_comdat_with_destructor_alias_links_in_either_order() {
    let Some(f) = Fixture::new(&["clang++"]) else { return };
    f.write(
        "broken.h",
        "template<typename T>\nclass Base{\n    public:\n        Base(T val) :  m_val(val) {}\n        \
         virtual ~Base() {}\n        T val() const {return m_val;};\n    protected:\n        T m_val;\n};\n\
         template<typename T>\nclass Derived : public Base<T> {\n    public:\n        Derived(): Base<T>(0) {}\n        \
         Derived(T val): Base<T>(val) {}\n        ~Derived() {}\n};\n",
    );
    let flags = ["-std=c++17", "-fPIC", "-O1", "-flto"];
    let one = f.cc("clang++", "broken1.cpp", "#include \"broken.h\"\ntemplate class Derived<int>;\n", &flags);
    let two = f.cc(
        "clang++",
        "broken2.cpp",
        "#include <memory>\n#include \"broken.h\"\n\
         int foo2(int b) { return std::make_shared<Derived<int>>(b).get()->val(); }\n",
        &flags,
    );
    for (label, inputs) in [("broken2 first", [&two, &one]), ("broken1 first", [&one, &two])] {
        let out = f.path("libbroken.so");
        let link =
            f.link(&["-shared".as_ref(), inputs[0].as_os_str(), inputs[1].as_os_str(), "-o".as_ref(), out.as_os_str()]);
        assert!(link.status.success(), "{label}: {:?}\n{}", link.status, stderr(&link));
        let dynsym = readelf_stdout(&["-W", "--dyn-syms"], &out);
        assert!(dynsym.contains("_Z4foo2i"), "{label}: foo2 is not exported:\n{dynsym}");
    }
}
