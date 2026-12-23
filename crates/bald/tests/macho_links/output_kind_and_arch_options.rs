use crate::support::{Ld64Pairs, MACOS13, command_string};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_macho::image::{LC_ID_DYLIB, symbol_table};
use bald_test_support_macho::lld_pairs::Image;
use bald_test_support_macho::macho::{exports_text, llvm_tool, objdump};
use std::ffi::OsStr;

const CPU_SUBTYPE_X86_64_LIB64: u32 = 0x8000_0003;
const MH_BINDS_TO_WEAK: u32 = 0x1_0000;

fn cpu_subtype(image: &Image) -> u32 {
    Le::get_at::<u32>(&image.data, 8)
}

/// A header name belongs to some section even without `__TEXT,__text`, if
/// there is one, so that it slides with the image. ld64.lld leaves these local names out.
#[test]
fn header_symbols_can_name_an_absent_text_section() {
    let Some(t) = Ld64Pairs::with_tools() else { return };
    let data = t.c("arm64", "int dd=5; int *pd=&dd;", &[]);
    for flags in [&["-dylib", "-dead_strip"][..], &["-bundle", "-dead_strip", "-no_exported_symbols"]] {
        for reference in [false, true] {
            let out = t.link_as(reference, "arm64", MACOS13, &[&data], flags, true);
            llvm_tool("llvm-readobj").arg("--symbols").arg(&out).checked_output();
            let image = Image::read(&out);
            assert!(image.section("__TEXT", "__text").is_none(), "{flags:?} reference={reference}");
            // `-no_exported_symbols` leaves nothing, not even a section.
            let expected = if flags.contains(&"-bundle") { (2, 0) } else { (0xe, 1) };
            for symbol in symbol_table(&image.data).into_iter().filter(|s| s.n_type & 0xe0 == 0) {
                if ["__mh_dylib_header", "__mh_bundle_header"].contains(&symbol.name.as_str()) {
                    assert_eq!((symbol.n_type & 0xe, symbol.n_sect), expected, "{flags:?} reference={reference}");
                }
            }
        }
    }
}

#[test]
fn bundle_loader_requires_bundle_output() {
    let Some(t) = Ld64Pairs::with_tools() else { return };
    let obj = t.c("arm64", "int main(void){return 0;}", &[]);
    let loader = t.path("loader");
    std::fs::copy(t.link_as(true, "arm64", MACOS13, &[&obj], &["-export_dynamic"], true), &loader).unwrap();
    let loader = loader.to_str().unwrap();
    for kind in ["-dylib", "-execute"] {
        for reference in [false, true] {
            t.fails(reference, &[&obj], &[kind, "-bundle_loader", loader]);
        }
    }
    for reference in [false, true] {
        t.link(reference, &[&obj], &["-bundle", "-bundle_loader", loader]);
    }
}

#[test]
fn final_output_and_dylinker_install_name_name_a_dylib() {
    let Some(t) = Ld64Pairs::with_tools() else { return };
    let obj = t.c("arm64", "int x;", &[]);
    for (flags, expected) in [
        (&["-final_output", "/f/g"][..], "/f/g"),
        (&["-dylinker_install_name", "/d"], "/d"),
        (&["-final_output", "/f/g", "-install_name", "/explicit"], "/explicit"),
        (&["-install_name", "/explicit", "-final_output", "/f/g"], "/explicit"),
    ] {
        for reference in [false, true] {
            let image = t.link(reference, &[&obj], &[&["-dylib"], flags].concat());
            let id = image.commands(LC_ID_DYLIB);
            assert_eq!(command_string(id[0]), expected, "{flags:?} reference={reference}");
        }
    }
}

/// The x86_64 CPU subtype of a dynamic executable carries LIB64; a dylib's
/// and a pre-10.5 executable's do not.
#[test]
fn x86_64_dynamic_executables_set_lib64() {
    let Some(t) = Ld64Pairs::with_tools() else { return };
    let obj = t.c("x86_64", "int main(void){return 0;}", &[]);
    for (flags, expected) in [
        (&[][..], CPU_SUBTYPE_X86_64_LIB64),
        (&["-no_pie"], CPU_SUBTYPE_X86_64_LIB64),
        (&["-dylib"], 3),
        (&["-platform_version", "macos", "10.4", "10.4"], 3),
    ] {
        for reference in [false, true] {
            let image = Image::read(&t.link_as(reference, "x86_64", MACOS13, &[&obj], flags, true));
            assert_eq!(cpu_subtype(&image), expected, "{flags:?} reference={reference}");
        }
    }
}

#[test]
fn an_explicit_arch_is_not_upgraded_by_one_special_object() {
    let Some(t) = Ld64Pairs::with_tools() else { return };
    let mut ordinary = None;
    for (arch, special, expected) in [("arm64", "arm64e", 0), ("x86_64", "x86_64h", CPU_SUBTYPE_X86_64_LIB64)] {
        let main = t.c(arch, "int global; void *ptr=&global; int main(void){return global;}", &[]);
        let extra = t.c(special, "int extra(void){return 1;}", &[]);
        for reference in [false, true] {
            // As ld64, bald refuses Haswell code in a plain x86_64 image and
            // arm64e code in an arm64 one, unless told to allow it;
            // ld64.lld links both.
            for (flags, linked) in [(&[][..], reference), (&["-allow_sub_type_mismatches"][..], true)] {
                let image = t.link_as(reference, arch, MACOS13, &[&main, &extra], flags, linked);
                if !linked {
                    continue;
                }
                assert_eq!(cpu_subtype(&Image::read(&image)), expected, "{arch} {special} reference={reference}");
            }
        }
        ordinary = Some(main);
    }
    let ordinary = ordinary.unwrap();
    for arch in ["i386", "armv7", "arm64_32", "foo"] {
        for reference in [false, true] {
            t.link_as(reference, arch, MACOS13, &[&ordinary], &[], false);
        }
    }
    for reference in [false, true] {
        // As in Apple's ld, the object gives a target the options leave out; ld64.lld refuses.
        t.run(reference, &["-dylib", ordinary.to_str().unwrap(), "-o", "noarch"].map(OsStr::new), !reference);
        if !reference {
            let image = std::fs::read(t.path("noarch")).unwrap();
            assert_eq!(image[4..8], 0x0100_0007u32.to_le_bytes(), "CPU_TYPE_X86_64");
        }
    }
}

#[test]
fn an_executables_own_weak_slots_coalesce() {
    let Some(t) = Ld64Pairs::with_tools() else { return };
    for arch in ["arm64", "x86_64"] {
        let obj = t.c(
            arch,
            "__attribute__((weak)) int wv=1; __attribute__((weak)) int wf(void){return 2;} int *pw=&wv; \
             int(*pf)(void)=wf; int main(void){return *pw+pf();}",
            &[],
        );
        for reference in [false, true] {
            let out = t.link_as(reference, arch, MACOS13, &[&obj], &["-no_fixup_chains"], true);
            assert!(Image::read(&out).header_flags() & MH_BINDS_TO_WEAK != 0, "{arch} reference={reference}");
            let weak = objdump(&["--macho", "--weak-bind"], &out);
            assert!(weak.contains("_wv") && weak.contains("_wf"), "{arch} reference={reference}:\n{weak}");
        }
    }
}

/// An executable exports all but strong definitions with Rust's mangled
/// names, which nothing looks up; `-export_dynamic` and export lists, and
/// dylibs, keep those too (ld64 always does).
#[test]
fn executables_leave_out_rust_names() {
    let Some(t) = Ld64Pairs::with_tools() else { return };
    let source = "int v0(void) __asm__(\"__RNvCs1_4unit3one\"); int v0(void) { return 1; }\n\
        int legacy(void) __asm__(\"__ZN4unit3two17h0123456789abcdefE\"); int legacy(void) { return 2; }\n\
        __attribute__((weak)) int weak(void) __asm__(\"__RNvCs1_4unit4weak\"); int weak(void) { return 3; }\n\
        int host_api(void) { return 4; }\nvoid *_Znwm(unsigned long n) { return 0; }\n\
        int main(void) { return v0() + legacy() + weak(); }";
    let obj = t.c("arm64", source, &[]);
    let rust = ["__RNvCs1_4unit3one", "__ZN4unit3two17h0123456789abcdefE"];
    for (flags, exported) in [
        (&[][..], false),
        (&["-export_dynamic"], true),
        (&["-exported_symbol", "_*"], true),
        (&["-dylib"], true),
        (&["-bundle"], true),
    ] {
        let exports = exports_text(&t.link_as(false, "arm64", MACOS13, &[&obj], flags, true));
        for name in rust {
            assert_eq!(exports.contains(name), exported, "{flags:?}:\n{exports}");
        }
        for name in ["_host_api", "__Znwm", "__RNvCs1_4unit4weak", "_main"] {
            assert!(exports.contains(name), "{flags:?} {name}:\n{exports}");
        }
    }
}
