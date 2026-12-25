use crate::support::{llvm_archive, macho_tools, macos11_pairs};
use bald_test_support_macho::macho::llvm_tool;
use std::path::{Path, PathBuf};

const MAIN: &str = ".text\n.globl _main\n_main:ret\n";

#[test]
fn library_object_names_are_searched_verbatim() {
    let Some(t) = crate::support::macos11_fixture() else { return };
    let search = format!("-L{}", t.md.dir.path().display());
    for arch in ["arm64", "x86_64"] {
        let main = t.asm(arch, MAIN);
        let obj = t.asm(arch, ".text\n.globl _crt\n_crt:ret\n");
        let library = format!("-l{}", obj.file_name().unwrap().to_str().unwrap());
        for reference in [false, true] {
            for order in ["-search_paths_first", "-search_dylibs_first"] {
                let (image, _) = t.link_ok(arch, reference, &[&main], &["-dylib", &search, &library, order]);
                assert!(image.has("_crt"), "{arch} {order} reference={reference}");
            }
        }
    }
}

#[test]
fn objc_does_not_force_load_metadata_only_members() {
    let Some(t) = crate::support::macos11_fixture() else { return };
    for arch in ["arm64", "x86_64"] {
        let main = t.asm(arch, MAIN);
        for section in ["__cfstring", "__objc_methname", "__objc_imageinfo"] {
            // The missing reference makes an unwanted extraction observable.
            let obj = t.asm(arch, &format!(".section __DATA,{section}\n.quad _missing\n"));
            let archive = llvm_archive(&obj.with_extension("a"), &[&obj]);
            for reference in [false, true] {
                t.link_ok(arch, reference, &[&main, &archive], &["-dylib", "-ObjC"]);
            }
        }
        for section in ["__objc_classlist", "__objc_catlist"] {
            let obj = t.asm(
                arch,
                &format!(
                    ".data\n.globl _OBJC_CLASS_$_Fixture\n_OBJC_CLASS_$_Fixture:.quad 0\n\
                     .section __DATA,{section},regular,no_dead_strip\n.quad _OBJC_CLASS_$_Fixture\n"
                ),
            );
            let archive = llvm_archive(&obj.with_extension("a"), &[&obj]);
            for reference in [false, true] {
                let (image, _) = t.link_ok(arch, reference, &[&main, &archive], &["-dylib", "-ObjC"]);
                assert!(image.has("_OBJC_CLASS_$_Fixture"), "{arch} {section} reference={reference}");
            }
        }
    }
}

/// The libLTO path is given explicitly so the same test works on Linux.
#[test]
fn mixed_archives_keep_native_members_force_loaded() {
    bald_test_support_host_tools::skip_unless!(macho_tools());
    let Some(libdir) = llvm_tool("llvm-config").arg("--libdir").output().ok().filter(|output| output.status.success())
    else {
        eprintln!("skipping: llvm-config is missing");
        return;
    };
    let libdir = PathBuf::from(String::from_utf8_lossy(&libdir.stdout).trim());
    let Some(library) = ["libLTO.so", "libLTO.dylib"].iter().map(|name| libdir.join(name)).find(|p| p.is_file()) else {
        eprintln!("skipping: no libLTO in {}", libdir.display());
        return;
    };
    let library = library.to_str().unwrap();
    let t = macos11_pairs();
    for arch in ["arm64", "x86_64"] {
        let main = t.asm(arch, MAIN);
        let bitcode = t.cc(arch, "int bitcode_member(void) { return 7; }\n", &["-emit-llvm"], "c");
        let native = t.asm(
            arch,
            ".text\n.globl _native,_OBJC_CLASS_$_Fixture\n_native:\n_OBJC_CLASS_$_Fixture:ret\n\
             .section __DATA,__objc_classlist,regular,no_dead_strip\n.quad _native\n",
        );
        let archive = llvm_archive(&native.with_extension("a"), &[&native, &bitcode]);
        let path = archive.to_str().unwrap();
        for mode in [&["-ObjC"][..], &["-all_load"], &["-force_load", path]] {
            let inputs: &[&Path] = if mode.len() == 2 { &[&main] } else { &[&main, &archive] };
            for reference in [false, true] {
                let flags = [&["-dylib"], mode, &["-lto_library", library]].concat();
                let (image, _) = t.link_ok(arch, reference, inputs, &flags);
                assert!(image.has("_native"), "{arch} {mode:?} reference={reference}");
            }
        }
    }
}

/// ld64.lld loads the compiler's runtime in full too, and then finds
/// duplicates; Apple's ld passes over it.
#[test]
fn all_load_and_objc_pass_over_the_compiler_runtime() {
    let Some(t) = crate::support::macos11_fixture() else { return };
    let user = t.asm("arm64", ".text\n.globl _helper,_f\n_helper: ret\n_f: bl _wanted\n ret\n");
    let runtime = t.asm(
        "arm64",
        ".text\n.globl _helper,_OBJC_CLASS_$_Fixture\n_helper:\n_OBJC_CLASS_$_Fixture: ret\n\
         .section __DATA,__objc_classlist,regular,no_dead_strip\n.quad _helper\n",
    );
    let wanted = t.asm("arm64", ".text\n.globl _wanted\n_wanted: ret\n");
    for name in ["libclang_rt.osx.a", "clang_rt.osx.a", "mylibclang_rt.osx.a"] {
        let archive = llvm_archive(&t.path(name), &[&runtime, &wanted]);
        for mode in [&["-all_load"][..], &["-ObjC"]] {
            let flags = [&["-dylib"], mode].concat();
            if name.starts_with("my") {
                t.link("arm64", false, &[&user, &archive], &flags, false);
            } else {
                let (image, _) = t.link_ok("arm64", false, &[&user, &archive], &flags);
                assert!(image.has("_wanted"), "{name} {mode:?}");
                assert!(!image.has("_OBJC_CLASS_$_Fixture"), "{name} {mode:?}");
            }
        }
        let force = archive.to_str().unwrap();
        t.link("arm64", false, &[&user], &["-dylib", "-force_load", force], false);
    }
}
