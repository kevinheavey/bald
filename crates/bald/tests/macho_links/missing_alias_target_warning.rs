//! A missing `-alias` target follows ld64.lld's policy: a warning naming
//! it, not an error.

use crate::support::macho_tools;
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_lld::{Flavor, reference_lld_path};

#[test]
fn missing_alias_target_is_a_warning() {
    let Some(t) = macho_tools().then(AsmLinks::new) else { return };
    let object = t.obj_for("mac", "x86_64-apple-macos", &[], ".text\n.globl _test\n_test: ret\n");
    let args = [
        "-arch",
        "x86_64",
        "-platform_version",
        "macos",
        "11.0",
        "11.0",
        "-dylib",
        &object,
        "-alias",
        "_missing",
        "_alias",
    ];
    for (linker, names) in [(reference_lld_path(Flavor::Ld64Lld), false), (t.bald("bald"), true)] {
        let output = t.link(&linker, &args);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{linker:?}: {stderr}");
        assert!(stderr.to_lowercase().contains("warning"), "{linker:?}: {stderr}");
        assert!(!names || stderr.contains("_missing"), "{linker:?}: {stderr}");
    }
}

/// A reference to an alias whose target `-undefined dynamic_lookup` leaves
/// to the loader imports the target: no image defines the alias name.
#[test]
fn alias_of_a_dynamic_lookup_name_imports_its_target() {
    let Some(t) = macho_tools().then(AsmLinks::new) else { return };
    let object =
        t.obj_for("dyn", "x86_64-apple-macos", &[], ".text\n.globl _main\n_main: call _am\ncall _missing\nret\n");
    let out = t.path("dyn.out");
    let out = out.to_str().unwrap();
    let args =
        ["-arch", "x86_64", "-platform_version", "macos", "11.0", "11.0", "-dylib", "-undefined", "dynamic_lookup"];
    let output = t.link(&t.bald("bald"), &[&args[..], &[&object, "-alias", "_missing", "_am", "-o", out]].concat());
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let imports = t.tool("llvm-nm", &["-u", out]);
    assert_eq!(imports.split_whitespace().collect::<Vec<_>>(), ["_missing"], "{imports}");
}

/// An alias of the header symbol is a defined symbol like any other: in the
/// symbol table as well as the exports.
#[test]
fn alias_of_the_header_symbol_is_in_the_symbol_table() {
    let Some(t) = macho_tools().then(AsmLinks::new) else { return };
    let object = t.obj_for("hdr", "x86_64-apple-macos", &[], ".text\n.globl _main\n_main: ret\n");
    let out = t.path("hdr.out");
    let out = out.to_str().unwrap();
    let args = ["-arch", "x86_64", "-platform_version", "macos", "11.0", "11.0", "-dylib", &object, "-o", out];
    let output = t.link(&t.bald("bald"), &[&args[..], &["-alias", "__mh_dylib_header", "_hdr"]].concat());
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let symbols = t.tool("llvm-nm", &["-m", out]);
    assert!(symbols.lines().any(|line| line.ends_with(" external _hdr")), "{symbols}");
}

/// An alias chain tens of thousands long, as an `-alias_list` or an
/// object's N_INDR symbols can give: resolved without deep recursion (which
/// overflowed the stack) or a pass per link (which took minutes).
#[test]
fn long_alias_chains_resolve() {
    let Some(t) = macho_tools().then(AsmLinks::new) else { return };
    let object = t.obj_for("chain", "x86_64-apple-macos", &[], ".text\n.globl _a50000\n_a50000: ret\n");
    // Each alias names the next one as its base; only the last is defined.
    let list: String = (0..50_000).map(|i| format!("_a{} _a{i}\n", i + 1)).collect();
    t.write("aliases.txt", &list);
    let out = t.path("chain.dylib");
    let out = out.to_str().unwrap();
    let args = ["-arch", "x86_64", "-platform_version", "macos", "11.0", "11.0", "-dylib", &object, "-o", out];
    let output = t.link(&t.bald("bald"), &[&args[..], &["-alias_list", "aliases.txt"]].concat());
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let exports = t.tool("llvm-nm", &["-g", out]);
    assert!(exports.lines().any(|line| line.ends_with(" _a0")), "the chain's first alias is missing");
}
