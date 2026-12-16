#![cfg(any(target_os = "linux", windows))]
use std::path::{Path, PathBuf};

use crate::support::{link_with_puts, target};
use bald_test_support_macho::image::symbol_table;
use bald_test_support_macho::macho::Md;
/// ld64 and ld64.lld 23 resolve the undefined names of the loaded objects
/// against the archives in command-line order (ld64.lld extracts a member as
/// soon as its archive is read and the name is still undefined; ld64 walks the
/// undefined names in the order they appeared and searches the libraries in
/// order). With `main.o libfast.a libdefault.a`, where `main.o` calls `hook`
/// and `other`, `libfast.a(fast.o)` defines a strong `hook` and
/// `libdefault.a(default.o)` a `__attribute__((weak))` default `hook` beside
/// `other`, both load `fast.o` for `hook` and `default.o` for `other`, and the
/// strong `hook` wins. The same happens with both members in one archive.
#[test]
fn archive_members_are_extracted_in_command_line_order() {
    let Some(t) = Md::with_tools() else { return };
    for arch in ["arm64", "x86_64"] {
        let tgt = target(arch);
        let cc =
            |name: &str, src: &str| t.compile(&["clang", "-target", &tgt], &format!("{name}_{arch}.c"), src, &["-O1"]);
        let main = cc("main", "int hook(void), other(void);\nint main(void) { return hook() + other(); }\n");
        let fast = cc("fast", "int fast_marker;\nint hook(void) { return 43; }\n");
        let default =
            cc("default", "__attribute__((weak)) int hook(void) { return 42; }\nint other(void) { return 0; }\n");
        let libfast = t.archive(&format!("libfast_{arch}.a"), &[&fast]);
        let libdefault = t.archive(&format!("libdefault_{arch}.a"), &[&default]);
        let libboth = t.archive(&format!("libboth_{arch}.a"), &[&fast, &default]);
        for (tag, inputs) in [("two", vec![&main, &libfast, &libdefault]), ("one", vec![&main, &libboth])] {
            let inputs: Vec<&Path> = inputs.into_iter().map(PathBuf::as_path).collect();
            let (path, out) = link_with_puts(&t, &format!("{tag}_{arch}"), arch, &inputs, &[], "1319");
            assert!(out.status.success(), "{arch} {tag}: {}", String::from_utf8_lossy(&out.stderr));
            let names: Vec<_> = symbol_table(&std::fs::read(&path).unwrap()).into_iter().map(|s| s.name).collect();
            assert!(
                names.iter().any(|n| n == "_fast_marker"),
                "{arch} {tag}: `_hook` is undefined when the first archive providing it is searched, so ld64 and \
                 ld64.lld 23 load fast.o (strong `hook`, exit 43); bald loaded only default.o for `_other` and \
                 called its weak default: {names:?}"
            );
        }
    }
}

/// ld64 and ld64.lld 23 dead-strip before identical code folding: a function
/// nothing live references is removed, and only live functions take part in
/// folding. In an executable linked `-dead_strip --icf=all`, two unreferenced
/// global functions whose bodies equal a live one (`unused_a`, `unused_b` and
/// `used`) are therefore gone from the symbol table and the export trie
/// (ld64.lld 23: `<<dead>>` in the `-map`).
#[test]
fn dead_functions_folded_into_live_ones_are_still_stripped() {
    let Some(t) = Md::with_tools() else { return };
    for arch in ["arm64", "x86_64"] {
        let tgt = target(arch);
        let obj = t.compile(
            &["clang", "-target", &tgt],
            &format!("fold_{arch}.c"),
            "int unused_a(int x) { return x * 7 + 3; }\nint unused_b(int x) { return x * 7 + 3; }\n\
             int used(int x) { return x * 7 + 3; }\n\
             int main(int c, char **v) { int (*volatile p)(int) = used; return p(c); }\n",
            &["-O1"],
        );
        let (path, out) =
            link_with_puts(&t, &format!("fold_{arch}"), arch, &[&obj], &["-dead_strip", "--icf=all"], "1319");
        assert!(out.status.success(), "{arch}: {}", String::from_utf8_lossy(&out.stderr));
        let names: Vec<_> = symbol_table(&std::fs::read(&path).unwrap()).into_iter().map(|s| s.name).collect();
        assert!(names.iter().any(|n| n == "_used"), "{arch}: {names:?}");
        assert!(
            !names.iter().any(|n| n == "_unused_a" || n == "_unused_b"),
            "{arch}: nothing references _unused_a/_unused_b, so ld64.lld 23 dead-strips them before folding; \
             bald kept them as (exported) aliases of _used: {names:?}"
        );
    }
}

/// A thin archive's members are separate files, mapped at addresses that
/// vary from run to run. Placing them as an object after the archive asks
/// must follow the members' order in the archive, as a regular archive's
/// do, not their addresses: the output was different from one link to the
/// next.
#[test]
fn thin_archive_members_are_placed_in_archive_order() {
    let Some(t) = Md::with_tools() else { return };
    let tgt = target("arm64");
    let cc = |name: &str, src: &str| t.compile(&["clang", "-target", &tgt], &format!("{name}.c"), src, &["-O1"]);
    let members: Vec<PathBuf> =
        (0..12).map(|i| cc(&format!("m{i}"), &format!("int f{i}(int x) {{ return x * {i} + 3; }}\n"))).collect();
    let calls: String = (0..12).map(|i| format!(" + f{i}(c)")).collect();
    let decls: String = (0..12).map(|i| format!("int f{i}(int);\n")).collect();
    let main = cc("main", &format!("{decls}int main(int c, char **v) {{ return 0{calls}; }}\n"));
    // An object after the archive makes members rank by input order.
    let late = cc("late", "int late(void) { return 1; }\n");
    let member_paths: Vec<&Path> = members.iter().map(PathBuf::as_path).collect();
    let regular = t.archive("libregular.a", &member_paths);
    let thin = t.path("libthin.a");
    let status = bald_test_support_macho::macho::llvm_tool("llvm-ar")
        .arg("rc")
        .arg("--thin")
        .arg(&thin)
        .args(&member_paths)
        .status()
        .unwrap();
    assert!(status.success(), "llvm-ar --thin");
    let functions = |path: &Path| -> Vec<(u64, String)> {
        let mut symbols: Vec<_> = symbol_table(&std::fs::read(path).unwrap())
            .into_iter()
            .filter(|s| s.name.starts_with("_f"))
            .map(|s| (s.n_value, s.name))
            .collect();
        symbols.sort();
        symbols
    };
    let link = |name: &str, archive: &Path| {
        let (path, out) = link_with_puts(&t, name, "arm64", &[&main, archive, &late], &[], "1319");
        assert!(out.status.success(), "{name}: {}", String::from_utf8_lossy(&out.stderr));
        path
    };
    let expected = functions(&link("regular", &regular));
    let first = std::fs::read(link("thin", &thin)).unwrap();
    assert_eq!(functions(&t.path("thin")), expected);
    for _ in 0..10 {
        assert!(std::fs::read(link("thin", &thin)).unwrap() == first, "thin-archive links differ");
    }
}
