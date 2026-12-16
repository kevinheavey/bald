//! GNU executable `.symver` exports obey every version node's base-name
//! rules, and dynamic lists and the executable script's data bounds export
//! as they do in GNU ld 2.44 and LLD 23.

use bald_test_support_base::elf_core::elf_x86_64_host;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::gcc_links::GccLinks;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_host_tools::{gnu_ld, have};
use bald_test_support_lld::{Flavor, reference_lld_path};
use std::collections::BTreeSet;

const HIDING_MAPS: [&str; 2] =
    ["VX { global: keep; }; VY { local: *; } VX;", "VX { global: keep; }; VY { global: x; } VX; VZ { local: *; } VY;"];

/// The versioned `f` and `keep` names `readelf --dyn-syms` lists in `image`.
fn versioned_exports(t: &AsmLinks, image: &str) -> BTreeSet<String> {
    let report = readelf_stdout(&["--dyn-syms", "-W"], &t.path(image));
    report
        .split_whitespace()
        .filter(|field| field.starts_with("f@") || field.starts_with("keep@"))
        .map(|field| field.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '@')).next().unwrap())
        .map(str::to_owned)
        .collect()
}

#[test]
fn named_nodes_classify_executable_symver_by_base_name() {
    skip_unless!(elf_x86_64_host() && have(&["clang"]));
    let t = AsmLinks::new();
    let dependency = t.obj("dependency", ".text\n.globl dependency\n.type dependency,@function\ndependency: ret\n");
    t.link_to_ok(&gnu_ld(), "libdependency.so", &["-shared", &dependency], false);
    let object = t.obj(
        "versions",
        ".text\n.globl _start,old,new,keep\n\
         .globl x\nx: ret\n.type old,@function\n.type new,@function\n.type keep,@function\n\
         _start: call dependency@PLT; xor %edi,%edi; mov $60,%eax; syscall\n\
         old: ret\nnew: ret\nkeep: ret\n\
         .symver old,f@VX,remove\n.symver new,f@@VY,remove\n",
    );
    let maps = [
        HIDING_MAPS[0],
        HIDING_MAPS[1],
        "VX { global: keep; f; }; VY { global: x; } VX;",
        "VX { global: keep; }; VY { global: f; } VX;",
    ];
    for map in maps {
        t.write("versions.map", map);
        for mode in [&[][..], &["-pie"], &["-shared"]] {
            for dynamic in [&[][..], &["-E"]] {
                for (reference, bald) in
                    [(gnu_ld(), t.bald("ld.bfd")), (reference_lld_path(Flavor::LdLld), t.bald("ld.lld"))]
                {
                    let why = format!("{map} {mode:?} {dynamic:?} {}", bald.display());
                    let args =
                        [mode, dynamic, &["--version-script=versions.map", &object, "libdependency.so"]].concat();
                    let exports: Vec<_> = [reference, bald.clone()]
                        .iter()
                        .map(|linker| {
                            t.link_to_ok(linker, "out", &args, false);
                            versioned_exports(&t, "out")
                        })
                        .collect();
                    assert_eq!(exports[0], exports[1], "{why}");
                    if bald.ends_with("bald")
                        && !dynamic.is_empty()
                        && mode != ["-shared"]
                        && HIDING_MAPS.contains(&map)
                    {
                        assert_eq!(exports[1], BTreeSet::from(["keep@@VX".to_owned()]), "{why}");
                    }
                }
            }
        }
    }
}

#[test]
fn hidden_versions_are_absent_from_runtime_lookup() {
    skip_unless!(elf_x86_64_host() && have(&["gcc"]));
    let t = GccLinks::new();
    t.write(
        "runtime.c",
        "#define _GNU_SOURCE\n#include <dlfcn.h>\n\
         int old(void){return 1;} int new(void){return 2;} int keep(void){return 3;}\n\
         __asm__(\".symver old,f@VX\"); __asm__(\".symver new,f@@VY\");\n\
         int main(void){return dlvsym(RTLD_DEFAULT,\"f\",\"VX\") != 0 || dlvsym(RTLD_DEFAULT,\"f\",\"VY\") != 0;}\n",
    );
    let linkers = [t.linker_dir("gnu", "ld.bfd", Some(&gnu_ld())), t.linker_dir("bald", "ld.bfd", None)];
    for map in HIDING_MAPS {
        t.write("runtime.map", map);
        for pie in ["-pie", "-no-pie"] {
            for folder in &linkers {
                t.link(folder, "bfd", &[pie, "-rdynamic", "runtime.c", "-Wl,--version-script=runtime.map"], "runtime");
                t.run(t.path("runtime"), &[]);
            }
        }
    }
}

/// The `.dynsym` names of `image`, in table order, with readelf's version
/// suffix cut from version-node symbols (`V2@@V2` reads `V2` in GNU output).
fn dynsym_names(t: &AsmLinks, image: &str) -> Vec<String> {
    let report = readelf_stdout(&["--dyn-syms", "-W"], &t.path(image));
    let mut names: Vec<String> = report
        .lines()
        .filter_map(|line| line.split_whitespace().nth(7))
        .filter(|name| *name != "Name")
        .map(|name| match name.split_once("@@") {
            Some((base, version)) if base == version => base.to_owned(),
            _ => name.to_owned(),
        })
        .collect();
    names.sort();
    names
}

/// GNU ld 2.44 matches an exact dynamic-list entry against a default
/// version's spelling `f@@V2`, and a list naming a version node exports that
/// node's symbol once. LLD 23 matches neither spelling.
#[test]
fn dynamic_list_names_default_version_spelling() {
    skip_unless!(elf_x86_64_host() && have(&["clang"]));
    let t = AsmLinks::new();
    let start = t.obj("start", ".text\n.globl _start\n_start: ret\n");
    let object =
        t.obj("versions", ".text\n.globl f_impl,g1\nf_impl: ret\ng1: ret\n.symver f_impl,f@@V2\n.symver g1,f@V1\n");
    t.write("versions.map", "V1 { };\nV2 { };\n");
    t.write("default.list", "{ \"f@@V2\"; };\n");
    t.write("nodes.list", "{ *V2; };\n");
    let lists = [
        "--export-dynamic-symbol=f@@V2",
        "--export-dynamic-symbol=f@V1",
        "--export-dynamic-symbol=*V2",
        "--export-dynamic-symbol=V*",
        "--dynamic-list=default.list",
        "--dynamic-list=nodes.list",
        "--export-dynamic-symbol-list=default.list",
    ];
    for list in lists {
        for (reference, bald) in [(gnu_ld(), t.bald("ld.bfd")), (reference_lld_path(Flavor::LdLld), t.bald("ld.lld"))] {
            let why = format!("{list} {}", bald.display());
            let args = ["-pie", "--version-script=versions.map", list, &start, &object];
            let names: Vec<_> = [reference, bald.clone()]
                .iter()
                .map(|linker| {
                    t.link_to_ok(linker, "out", &args, false);
                    dynsym_names(&t, "out")
                })
                .collect();
            assert_eq!(names[0], names[1], "{why}");
        }
    }
}

/// `-N`/`-n` make GNU ld 2.44 link a shared library with the executable's
/// script, whose `_edata`, `__bss_start` and `_end` are assignments, not
/// PROVIDEs, so the library exports them; also under an INSERT script, but
/// not under a replacing `-T` script. LLD 23 exports none of them.
#[test]
fn magic_shared_library_exports_executable_script_bounds() {
    skip_unless!(elf_x86_64_host() && have(&["clang"]));
    let t = AsmLinks::new();
    let object =
        t.obj("bounds", ".text\n.globl foo\nfoo: ret\n.data\n.globl d\nd: .long 1\n.bss\n.globl b\nb: .zero 8\n");
    t.write("insert.ld", "SECTIONS { .foo : { *(.foo) } } INSERT AFTER .text;\n");
    t.write("full.ld", "SECTIONS { .text : { *(.text) } .data : { *(.data) } .bss : { *(.bss) } }\n");
    let bounds = ["__bss_start", "_edata", "_end"];
    for magic in ["-N", "-n", "--omagic", "--nmagic"] {
        for script in [&[][..], &["-T", "insert.ld"], &["-T", "full.ld"]] {
            for (reference, bald) in
                [(gnu_ld(), t.bald("ld.bfd")), (reference_lld_path(Flavor::LdLld), t.bald("ld.lld"))]
            {
                let why = format!("{magic} {script:?} {}", bald.display());
                let args = [&["-shared", "-z", "norelro", magic][..], script, &[&object]].concat();
                let names: Vec<_> = [reference, bald.clone()]
                    .iter()
                    .map(|linker| {
                        t.link_to_ok(linker, "out", &args, false);
                        dynsym_names(&t, "out")
                    })
                    .collect();
                assert_eq!(names[0], names[1], "{why}");
                let gnu_script = script.is_empty() || script[1] == "insert.ld";
                let expected = bald.ends_with("ld.bfd") && gnu_script;
                assert_eq!(bounds.iter().all(|b| names[1].iter().any(|n| n == b)), expected, "{why}");
            }
        }
    }
}
