//! Mach-O common symbols: an archive's data definition is extracted for a
//! common, as in ld64, and `-commons` chooses between a common and a dylib
//! export, the last option winning.

use crate::support::macho_tools;
use bald_test_support_host_tools::asm_links::AsmLinks;

const MACOS: [&str; 6] = ["-arch", "x86_64", "-platform_version", "macos", "11.0", "11.0"];
const TARGET: &str = "x86_64-apple-macos";

/// Once undefined names are resolved, ld64 searches archives for every name
/// still only a common (rdar://5894163) and loads the first member defining
/// it as data, which overrides the common. A definition in code, or another
/// common, loads nothing. ld64.lld keeps the common, so an initialized
/// definition in a static library read as zero.
#[test]
fn a_common_extracts_an_archive_data_definition() {
    let Some(t) = macho_tools().then(AsmLinks::new) else { return };
    let common = t.obj_for("common", TARGET, &[], ".comm _value,8,3\n");
    for (name, definition, extracted) in [
        ("data", ".data\n.globl _value\n_value: .quad 123\n", true),
        ("code", ".text\n.globl _value\n_value: ret\n", false),
        ("tentative", ".comm _value,16,3\n", false),
    ] {
        let member = t.obj_for(name, TARGET, &[], &format!("{definition}.globl _{name}_other\n_{name}_other = 1\n"));
        let archive = format!("{name}.a");
        t.tool("llvm-ar", &["rcs", &archive, &member]);
        t.link_ok(&t.bald("bald"), &[&MACOS[..], &["-dylib", &common, &archive]].concat());
        let symbols = t.tool("llvm-readobj", &["--symbols", "out"]);
        assert_eq!(symbols.contains("Section: __data"), extracted, "{name}: {symbols}");
        assert_eq!(symbols.contains(&format!("_{name}_other")), extracted, "{name}: {symbols}");
    }
}

/// Each archive's first member defining a common is asked, whatever its
/// directory is called: `p (1)/code.a(code.o)` is not a member of `p `.
#[test]
fn archives_in_a_directory_with_parentheses_are_told_apart() {
    let Some(t) = macho_tools().then(AsmLinks::new) else { return };
    let common = t.obj_for("common", TARGET, &[], ".comm _value,8,3\n");
    let code = t.obj_for("code", TARGET, &[], ".text\n.globl _value\n_value: ret\n");
    let data = t.obj_for("data", TARGET, &[], ".data\n.globl _value\n_value: .quad 123\n");
    for directory in ["plain", "p (1)"] {
        std::fs::create_dir(t.path(directory)).unwrap();
        let [first, second] = [("code", &code), ("data", &data)].map(|(name, object)| {
            let archive = format!("{directory}/{name}.a");
            t.tool("llvm-ar", &["rcs", &archive, object]);
            archive
        });
        t.link_ok(&t.bald("bald"), &[&MACOS[..], &["-dylib", &common, &first, &second]].concat());
        let symbols = t.tool("llvm-readobj", &["--symbols", "out"]);
        assert!(symbols.contains("Section: __data"), "{directory}: {symbols}");
    }
}

/// A dylib keeps an archive after it from defining what it exports, also once
/// an earlier archive's member was loaded for a common, in bitcode links too.
#[test]
fn an_overridden_common_leaves_later_names_to_their_dylib() {
    let Some(t) = macho_tools().then(AsmLinks::new) else { return };
    t.write(
        "lib.tbd",
        "--- !tapi-tbd\ntbd-version: 4\ntargets: [ x86_64-macos ]\ninstall-name: /usr/lib/libshared.dylib\n\
         exports:\n  - targets: [ x86_64-macos ]\n    symbols: [ _shared ]\n...\n",
    );
    let user = t.obj_for("user", TARGET, &[], ".comm _value,8,3\n.data\n.quad _shared\n");
    let [first, second] = ["value", "shared"].map(|name| {
        let member = t.obj_for(name, TARGET, &[], &format!(".data\n.globl _{name}\n_{name}: .quad 123\n"));
        let archive = format!("{name}.a");
        t.tool("llvm-ar", &["rcs", &archive, &member]);
        archive
    });
    t.write("bitcode.c", "int bitcode;\n");
    t.tool("clang", &["-target", TARGET, "-O1", "-flto", "-c", "bitcode.c", "-o", "bitcode.o"]);
    for objects in [&[&*user][..], &[&user, "bitcode.o"]] {
        t.link_ok(&t.bald("bald"), &[&MACOS[..], &["-dylib"], objects, &[&first, "lib.tbd", &second]].concat());
        let symbols = t.tool("llvm-nm", &["out"]);
        assert!(symbols.contains("U _shared") && symbols.contains("D _value"), "{objects:?}: {symbols}");
    }
}

#[test]
fn commons_option_chooses_between_the_common_and_a_dylib_export() {
    let Some(t) = macho_tools().then(AsmLinks::new) else { return };
    let common = t.obj_for("common", TARGET, &[], ".comm _value,8,3\n.data\n.quad _value\n");
    t.write(
        "lib.tbd",
        "--- !tapi-tbd\ntbd-version: 4\ntargets: [ x86_64-macos ]\ninstall-name: /usr/lib/libvalue.dylib\n\
         exports:\n  - targets: [ x86_64-macos ]\n    symbols: [ _value ]\n...\n",
    );
    let args = [&MACOS[..], &["-dylib", &common, "lib.tbd"]].concat();
    let bald = t.bald("bald");
    for (flags, imported) in [
        (&[][..], false),
        (&["-commons", "use_dylibs"][..], true),
        (&["-commons", "use_dylibs", "-commons", "ignore_dylibs"][..], false),
    ] {
        t.link_ok(&bald, &[&args[..], flags].concat());
        let symbols = t.tool("llvm-nm", &["out"]);
        assert_eq!(symbols.contains("U _value"), imported, "{flags:?}: {symbols}");
    }
    t.link_fails(&bald, &[&args[..], &["-commons", "error"]].concat(), "_value");
}

/// The option decides a common in bitcode too, which code generation must
/// not make private to the image, or drop, first.
#[test]
fn commons_option_applies_to_bitcode() {
    let Some(t) = macho_tools().then(AsmLinks::new) else { return };
    t.write(
        "lib.tbd",
        "--- !tapi-tbd\ntbd-version: 4\ntargets: [ x86_64-macos ]\ninstall-name: /usr/lib/libvalue.dylib\n\
         exports:\n  - targets: [ x86_64-macos ]\n    symbols: [ _value ]\n...\n",
    );
    t.write("get.c", "int value; int get(void) { return value; }\n");
    t.write("main.c", "extern int get(void); int start(void) { return get(); }\n");
    let bald = t.bald("bald");
    for lto in ["-flto=full", "-flto=thin"] {
        for name in ["get", "main"] {
            let (source, object) = (format!("{name}.c"), format!("{name}.o"));
            t.tool("clang", &["-target", TARGET, "-O1", "-fcommon", lto, "-c", &source, "-o", &object]);
        }
        let args = [&MACOS[..], &["-e", "_start", "get.o", "main.o", "lib.tbd"]].concat();
        for (treatment, imported) in [("ignore_dylibs", false), ("use_dylibs", true)] {
            t.link_ok(&bald, &[&args[..], &["-commons", treatment]].concat());
            let symbols = t.tool("llvm-nm", &["out"]);
            assert_eq!(symbols.contains("U _value"), imported, "{lto} {treatment}: {symbols}");
        }
        t.link_fails(&bald, &[&args[..], &["-commons", "error"]].concat(), "_value");
    }
}
