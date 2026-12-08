//! Symbol resolution, symbol tables, versions and relocatable output.

use super::*;

/// Gold PR 10471: a hidden symbol in the executable that a shared library
/// referenced was put into `.dynsym` (as a local). It must never be
/// exported: either the link is refused with a diagnostic naming it (GNU
/// ld's old behaviour) or it succeeds with the symbol kept out of `.dynsym`.
#[test]
fn pr_10471_hidden_symbol_referenced_by_dso_is_not_exported() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "bar.c", "int foo(void);\nint bar(void) { return foo(); }\n", &["-fPIC"]);
    f.cc(
        "gcc",
        "foo.c",
        "int foo(void) __attribute((visibility(\"hidden\")));\nint foo(void) { return 42; }\n\
         int main(void) { return foo(); }\n",
        &["-fPIC"],
    );
    f.driver_link_ok("gcc", &["-shared", "bar.o", "-o", "libbar.so"]);
    let out = f.driver_link("gcc", &["foo.o", "-L.", "-lbar", "-o", "a.out"]);
    let text = no_crash(&out, "hidden symbol referenced by DSO");
    if out.status.success() {
        let dynsym = f.readelf(&["--dyn-syms"], "a.out");
        assert!(!dynsym.lines().any(|line| line.ends_with(" foo")), "hidden foo exported:\n{dynsym}");
    } else {
        assert!(text.contains("foo"), "the diagnostic must name foo:\n{text}");
    }
}

/// Gold PR 10670: gold lacked `-x`/`--discard-all`. It must drop every
/// local symbol from the output symbol table and keep the globals.
#[test]
fn pr_10670_discard_all_drops_local_symbols() {
    let Some(f) = Fixture::native(&["as", "readelf"]) else { return };
    f.gas(
        "as",
        "a",
        "\t.text\n\t.globl _start\n_start:\n\tcall loc_func\n\tmov $60, %eax\n\txor %edi, %edi\n\tsyscall\n\
         loc_func:\n\tret\n.Ltmp_label:\n\tnop\n\t.data\nloc_data:\n\t.long 1\n\t.globl glob_data\nglob_data:\n\t.long 2\n",
        &["--64", "-L"],
    );
    for flag in ["-x", "--discard-all"] {
        f.gold_ok(&[flag, "a.o", "-o", "out"]);
        let symtab = f.readelf(&["-s"], "out");
        for name in ["loc_func", "loc_data", ".Ltmp_label"] {
            assert!(!symtab.lines().any(|line| line.ends_with(&format!(" {name}"))), "{flag} kept {name}:\n{symtab}");
        }
        assert!(f.symbol("out", "_start").is_some() && f.symbol("out", "glob_data").is_some(), "{symtab}");
        assert_eq!(f.exec("out").status.code(), Some(0));
    }
}

/// Gold PR 10843: `ld -r` hit an internal error copying a relocation whose
/// symbol index is 0 (an absolute relocation with no symbol). The copied
/// relocation must keep symbol index 0 and its addend.
#[test]
fn pr_10843_relocatable_link_keeps_symbolless_relocations() {
    let Some(f) = Fixture::new(&["as", "readelf"]) else { return };
    f.asm("a", "\t.text\n\t.globl f\nf:\n\tret\n\t.data\n\t.quad f\n\t.reloc ., R_X86_64_64, 0x1234\n\t.quad 0\n");
    f.gold_ok(&["-r", "a.o", "-o", "r.o"]);
    let relocs = f.readelf(&["-r"], "r.o");
    let data = relocs.split("'.rela.data'").nth(1).unwrap_or_else(|| panic!("no .rela.data:\n{relocs}"));
    let lines: Vec<&str> = data.lines().filter(|line| line.contains("R_X86_64_64")).collect();
    assert_eq!(lines.len(), 2, "{relocs}");
    let symbolless = lines.iter().find(|line| line.starts_with("0000000000000008")).expect("reloc at 8");
    let fields: Vec<&str> = symbolless.split_whitespace().collect();
    assert_eq!(u64::from_str_radix(fields[1], 16).unwrap() >> 32, 0, "symbol index must stay 0:\n{relocs}");
    assert_eq!(fields.last(), Some(&"1234"), "addend must be kept:\n{relocs}");
}

/// Gold PR 10860: gold lacked `--warn-common`. With it, merging two commons
/// and overriding a common with a definition are warned about (and only
/// the affected symbols are named); without it there is no such warning.
#[test]
fn pr_10860_warn_common_reports_common_merges() {
    let Some(f) = Fixture::new(&["as"]) else { return };
    f.asm("a", "\t.globl _start\n_start:\n\tret\n\t.comm c1,4,4\n\t.comm c2,4,4\n\t.comm c3,4,4\n");
    f.asm("b", "\t.comm c1,8,8\n\t.data\n\t.globl c2\nc2:\n\t.long 1\n");
    let warned = stderr(&f.gold_ok(&["--warn-common", "a.o", "b.o", "-o", "out"]));
    assert!(warned.contains("c1") && warned.contains("c2"), "--warn-common must name c1 and c2:\n{warned}");
    assert!(!warned.contains("c3"), "c3 is a lone common:\n{warned}");
    let quiet = stderr(&f.gold_ok(&["a.o", "b.o", "-o", "out2"]));
    assert!(!quiet.contains("common"), "no common warnings without --warn-common:\n{quiet}");
}

/// Gold PR 10861: a symbol listed in two version nodes of a version script
/// (fuse) made gold report a bogus multiple definition. GNU ld uses the
/// first node; the library must link and export the symbol once, with that
/// version.
#[test]
fn pr_10861_symbol_in_two_version_nodes_links() {
    let Some(f) = Fixture::new(&["as", "readelf"]) else { return };
    f.asm("a", "\t.text\n\t.globl fuse_chan_new\nfuse_chan_new:\n\tret\n\t.globl other\nother:\n\tret\n");
    f.write(
        "fuse_versionscript",
        "FUSE_2.4 { global: fuse_chan_new; other; local: *; };\nFUSE_2.6 { global: fuse_chan_new; } FUSE_2.4;\n",
    );
    let out = f.gold_ok(&["-shared", "--version-script", "fuse_versionscript", "a.o", "-o", "libfuse.so"]);
    no_crash(&out, "duplicate version script entry");
    let dynsym = f.readelf(&["--dyn-syms"], "libfuse.so");
    let entries: Vec<&str> = dynsym.lines().filter(|line| line.contains(" fuse_chan_new@")).collect();
    assert_eq!(entries.len(), 1, "{dynsym}");
    assert!(entries[0].ends_with("fuse_chan_new@@FUSE_2.4"), "{dynsym}");
    assert!(dynsym.contains(" other@@FUSE_2.4"), "{dynsym}");
}

/// Gold PR 11083: gold did not accept the SVR4 `-G` option for creating a
/// shared object. Under the gold personality `-G` builds a shared library.
#[test]
fn pr_11083_dash_g_creates_shared_object() {
    let Some(f) = Fixture::new(&["as", "readelf"]) else { return };
    f.asm("a", "\t.text\n\t.globl f\n\t.type f,@function\nf:\n\tret\n");
    f.gold_ok(&["-G", "a.o", "-o", "libg.so"]);
    let header = f.readelf(&["-h"], "libg.so");
    assert!(header.contains("DYN (Shared object file)"), "{header}");
    assert!(f.readelf(&["--dyn-syms"], "libg.so").lines().any(|line| line.ends_with(" f")));
}

/// Gold PR 11084: gold could not use a shared object that has no dynamic
/// symbol table (`objdump -T` empty). Like GNU ld, it must fall back to the
/// object's `.symtab`, resolve the reference and record the DT_NEEDED.
#[test]
#[ignore = "Bald follows LLD here (gold PR 11084): ignores the .symtab of a DSO without .dynsym, so libfn is undefined"]
fn pr_11084_shared_object_without_dynsym_resolves_from_symtab() {
    let Some(f) = Fixture::new(&["as", "objcopy", "readelf"]) else { return };
    f.asm("l", "\t.text\n\t.globl libfn\n\t.type libfn,@function\nlibfn:\n\tmov $5, %eax\n\tret\n");
    f.asm("m", "\t.text\n\t.globl _start\n_start:\n\tcall libfn\n");
    f.gold_ok(&["-shared", "l.o", "-o", "full.so"]);
    f.run_ok("objcopy", &["-R", ".dynsym", "-R", ".gnu.hash", "-R", ".hash", "-R", ".gnu.version", "full.so", "ln.so"]);
    assert!(f.section("ln.so", ".dynsym").is_none() && f.symbol("ln.so", "libfn").is_some());
    let out = f.gold(&["m.o", "ln.so", "-o", "m"]);
    no_crash(&out, "DSO without .dynsym");
    assert!(out.status.success(), "libfn is in ln.so's .symtab:\n{}", stderr(&out));
    assert!(f.readelf(&["-d"], "m").contains("[ln.so]"));
    assert!(f.readelf(&["-r"], "m").contains("libfn"));
}
