#![cfg(any(target_os = "linux", windows))]
use std::path::{Path, PathBuf};

use crate::support::{link_with_puts, macho_tools, target};
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_macho::image::{read_at_vmaddr, symbol_table};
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

/// ld64 and ld64.lld 23 keep the weak copy whose definitions were published
/// first: an input's own definitions come before those of the archive members
/// it fetches, and a member's before those of the members it fetches in turn.
/// With `libl.a main.o`, where `libl.a` holds `p.o` (weak `f_val` = 11,
/// defines `k`, calls `h`) and `q.o` (weak `f_val` = 12, defines `h`), and
/// `main.o` calls `k`, the copy kept is `main.o`'s own (1), or `p.o`'s (11)
/// when `main.o` defines none. Bald ordered the objects as their loads
/// finished, after the members they fetched, so `q.o`'s copy won.
#[test]
fn weak_copies_follow_load_order_when_archives_come_first() {
    let Some(t) = Md::with_tools() else { return };
    for arch in ["arm64", "x86_64"] {
        let tgt = target(arch);
        let cc =
            |name: &str, src: &str| t.compile(&["clang", "-target", &tgt], &format!("{name}_{arch}.c"), src, &["-O1"]);
        let p = cc("wp", "__attribute__((weak)) int f_val = 11;\nvoid h(void);\nvoid k(void) { h(); }\n");
        let q = cc("wq", "__attribute__((weak)) int f_val = 12;\nvoid h(void) {}\n");
        let own =
            cc("wown", "__attribute__((weak)) int f_val = 1;\nvoid k(void);\nint main(void) { k(); return f_val; }\n");
        let plain = cc("wplain", "extern int f_val;\nvoid k(void);\nint main(void) { k(); return f_val; }\n");
        let lib = t.archive(&format!("libweakorder_{arch}.a"), &[&p, &q]);
        for (tag, main, expected) in [("own", &own, 1), ("plain", &plain, 11)] {
            let (path, out) = link_with_puts(&t, &format!("weakorder_{tag}_{arch}"), arch, &[&lib, main], &[], "1319");
            assert!(out.status.success(), "{arch} {tag}: {}", String::from_utf8_lossy(&out.stderr));
            let image = std::fs::read(&path).unwrap();
            let symbol = symbol_table(&image).into_iter().find(|s| s.name == "_f_val").expect("_f_val");
            let bytes = read_at_vmaddr(&image, symbol.n_value, 4).expect("_f_val bytes");
            let value = i32::from_le_bytes(bytes.try_into().unwrap());
            assert_eq!(value, expected, "{arch} {tag}: the wrong weak copy of f_val was kept");
        }
    }
}

const ARM64: [&str; 6] = ["-arch", "arm64", "-platform_version", "macos", "11.0", "11.0"];

/// A member `b.o` asks for auto-links an archive, so members are chosen
/// again. The first member is still read after `b.o`, whose weak copy wins
/// and whose definition makes a second member unneeded. Choosing again, bald
/// read it at its archive's place, before `b.o`.
#[test]
fn choosing_members_again_keeps_the_order_they_were_read_in() {
    let Some(t) = macho_tools().then(AsmLinks::new) else { return };
    let object = |name: &str, source: &str| {
        t.obj_for(name, "arm64-apple-macos11", &[], &format!("{source}.subsections_via_symbols\n"))
    };
    let weak = |value: u32| format!(".globl _w\n.weak_definition _w\n_w: .long {value}\n");
    let main = object("main", ".text\n.globl _main\n_main: ret\n");
    let b =
        object("b", &format!(".data\n.globl _keep\n_keep: .quad _m\n.globl _r\n_r: .long 11\n.p2align 2\n{}", weak(2)));
    let m = object(
        "m",
        &format!(".linker_option \"-lauto\"\n.data\n.globl _m\n_m: .quad _r\n.quad _auto\n.p2align 2\n{}", weak(1)),
    );
    let n = object("n", ".data\n.globl _n\n_n:\n.globl _r\n_r: .long 12\n");
    let auto = object("auto", ".data\n.globl _auto\n_auto: .long 7\n");
    t.tool("llvm-ar", &["rcs", "--format=darwin", "libm.a", &m, &n]);
    t.tool("llvm-ar", &["rcs", "--format=darwin", "libauto.a", &auto]);
    t.link_ok(&t.bald("bald"), &[&ARM64[..], &["-dylib", "-L.", &main, "libm.a", &b]].concat());
    let image = std::fs::read(t.path("out")).unwrap();
    let symbols = symbol_table(&image);
    assert!(!symbols.iter().any(|symbol| symbol.name == "_n"), "the second member is not needed");
    let kept = symbols.iter().find(|symbol| symbol.name == "_w").expect("_w").n_value;
    assert_eq!(read_at_vmaddr(&image, kept, 4).unwrap(), 2u32.to_le_bytes(), "b.o is read first");
}

/// With bitcode in the link too, members load in the order references ask
/// for them, so the same weak copies win and the same members load as when
/// every input is native.
#[test]
fn bitcode_does_not_change_which_members_and_weak_copies_a_link_takes() {
    let Some(t) = macho_tools().then(AsmLinks::new) else { return };
    let object = |name: &str, source: &str| {
        t.obj_for(name, "arm64-apple-macos11", &[], &format!(".data\n.p2align 3\n{source}.subsections_via_symbols\n"))
    };
    let weak = |name: &str, value: u32| {
        format!(".globl _{name}\n.weak_definition _{name}\n.p2align 2\n_{name}: .long {value}\n")
    };
    // The last member loads first, then the first for _c, then the second for _f.
    let m1 = object("m1", &format!("{}{}.globl _m1\n.p2align 3\n_m1: .quad _f\n", weak("b", 11), weak("c", 12)));
    let m2 = object("m2", &(weak("c", 22) + &weak("f", 23)));
    let m3 = object("m3", &format!("{}{}.globl _m3\n.p2align 3\n_m3: .quad _c\n", weak("a", 30), weak("b", 31)));
    t.tool("llvm-ar", &["rcs", "--format=darwin", "libm.a", &m1, &m2, &m3]);
    // _x's member loads the one with _y before _z's, whose own _y it then
    // needs no other member for.
    let x = object("x", ".globl _x\n_x: .quad _y\n");
    let y = object("y", &(weak("y", 41) + ".globl _only\n_only: .long 1\n"));
    let z = object("z", &(weak("y", 42) + ".globl _z\n.p2align 3\n_z: .quad _x\n"));
    t.tool("llvm-ar", &["rcs", "--format=darwin", "libx.a", &y, &z, &x]);
    t.write("main.c", "extern int a; extern void *x, *z;\nint main(void) { return a + (x == z); }\n");
    let bald = t.bald("bald");
    let mut taken = Vec::new();
    for flags in [&[][..], &["-flto"][..]] {
        let compile = ["-target", "arm64-apple-macos11", "-O1", "-c", "main.c", "-o", "main.o"];
        t.tool("clang", &[&compile[..], flags].concat());
        t.link_ok(&bald, &[&ARM64[..], &["main.o", "libm.a", "libx.a", "-dylib"]].concat());
        let image = std::fs::read(t.path("out")).unwrap();
        let mut values: Vec<_> = (symbol_table(&image).into_iter())
            .filter(|symbol| ["_a", "_b", "_c", "_f", "_y", "_only"].contains(&symbol.name.as_str()))
            .map(|symbol| (symbol.name, read_at_vmaddr(&image, symbol.n_value, 4).unwrap()[0]))
            .collect();
        values.sort_unstable();
        taken.push(values);
    }
    let weak: Vec<_> = taken[0].iter().take(4).map(|(name, value)| (name.as_str(), *value)).collect();
    assert_eq!(weak, [("_a", 30), ("_b", 31), ("_c", 12), ("_f", 23)]);
    assert_eq!(taken[0], taken[1]);
}

/// Only an exported list keeps an unused auto-hidden function: an unexported
/// one says nothing of it, and `-dead_strip` drops it with what it refers to.
#[test]
fn an_unexported_list_does_not_keep_unused_auto_hidden_functions() {
    let Some(t) = macho_tools().then(AsmLinks::new) else { return };
    let source = ".text\n.globl _used\n.p2align 2\n_used: ret\n.globl _hidden\n.weak_def_can_be_hidden _hidden\n\
                  .p2align 2\n_hidden: b _missing\n.subsections_via_symbols\n";
    let object = t.obj_for("hidden", "arm64-apple-macos11", &[], source);
    let bald = t.bald("bald");
    let args = [&ARM64[..], &["-dylib", "-dead_strip", &object]].concat();
    for flags in [&[][..], &["-unexported_symbol", "_other"][..]] {
        t.link_ok(&bald, &[&args[..], flags].concat());
        assert!(!t.tool("llvm-nm", &["out"]).contains("_hidden"), "{flags:?}");
    }
    t.link_fails(&bald, &[&args[..], &["-exported_symbol", "_hidden"]].concat(), "_missing");
}
