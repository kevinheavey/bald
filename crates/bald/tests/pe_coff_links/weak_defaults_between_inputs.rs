//! Weak definitions whose names other inputs define, reference or use the
//! targets of.

use crate::support::{assert_exit_codes, exit_code, link_both, linked_images};
use bald_test_support_base::bald_as;
use bald_test_support_pe::pe::{P, run};
use std::path::{Path, PathBuf};
use std::process::Command;

fn gnu_link(t: &P, linker: &str, image: &Path, args: &[&str]) {
    run(Command::new(bald_as(t.dir.path(), linker))
        .current_dir(t.dir.path())
        .args(["--no-fork", "--subsystem", "console", "-o"])
        .arg(image)
        .args(args)
        .env("BALD_CACHE", "0"));
}

/// Bitcode's strong `t` replaces a native weak alias `t` of `t_t`, which
/// stays a public function.
#[test]
fn a_weak_alias_that_loses_to_bitcode_leaves_its_target() {
    let Some(t) = P::with_tools() else { return };
    let target = "x86_64-pc-windows-msvc";
    let alias = "int t_t(void) { return 5; }\nint t(void) __attribute__((weak, alias(\"t_t\")));\n";
    let user = "int t(void); int t_t(void);\nint start(void) { return t() * 10 + t_t(); }\n";
    let user = t.cc_flags(target, "user.c", user, &["-O1"]);
    let strong = t.cc_flags(target, "strong.c", "int t(void) { return 9; }\n", &["-O1", "-flto"]);
    for (name, flags) in [("plain", &["-O1"][..]), ("comdat", &["-O1", "-ffunction-sections"])] {
        let alias = t.cc_flags(target, &format!("{name}.c"), alias, flags);
        let options = ["/entry:start", "/subsystem:console", "/nodefaultlib"].map(PathBuf::from);
        let args: Vec<&PathBuf> = [&alias, &strong, &user].into_iter().chain(&options).collect();
        let [reference, bald] = linked_images(link_both(&t, name, "exe", &args));
        assert_exit_codes(&reference, &bald, 95, format_args!("{name}"));
    }
}

/// Native and bitcode objects that share a class: its `??_E` is a weak alias
/// of `??_G`, whose first copy wins.
#[test]
fn a_class_shared_with_bitcode_keeps_its_deleting_destructor() {
    let Some(t) = P::with_tools() else { return };
    let class = "inline void operator delete(void *) noexcept {}
inline void operator delete(void *, unsigned long long) noexcept {}
struct B { int *n; B(int *n) : n(n) {} virtual ~B() { *n += 3; } virtual int id() { return 4; } };
";
    let user = "int use(int); B *volatile p;
extern \"C\" int start() { int n = 0; { B b(&n); p = &b; n += p->id(); } return n * 10 + use(1); }\n";
    let other = "B *volatile q;
int use(int x) { int n = 0; { B b(&n); q = &b; n += q->id() + x; q->~B(); } return n; }\n";
    let target = "x86_64-pc-windows-msvc";
    let flags = ["-O1", "-fno-rtti", "-fno-exceptions"];
    let options = ["/entry:start", "/subsystem:console", "/nodefaultlib"].map(PathBuf::from);
    for lto in ["-flto", "-flto=thin"] {
        for bitcode_first in [false, true] {
            let compile = |name: &str, source: &str, bitcode: bool| {
                let flags: Vec<&str> = flags.into_iter().chain(bitcode.then_some(lto)).collect();
                t.cc_flags(target, name, &format!("{class}{source}"), &flags)
            };
            let user = compile("user.cpp", user, bitcode_first);
            let other = compile("other.cpp", other, !bitcode_first);
            let args: Vec<&PathBuf> = [&user, &other].into_iter().chain(&options).collect();
            let [reference, bald] = linked_images(link_both(&t, "shared", "exe", &args));
            assert_exit_codes(&reference, &bald, 81, format_args!("{lto} {bitcode_first}"));
        }
    }
}

/// `--whole-archive` loads a member once: a reference GNU ld does not take a
/// weak definition for goes on to later archives, not to the same member.
#[test]
fn a_whole_archive_member_with_a_weak_definition_loads_once() {
    let Some(t) = P::requiring(&["llvm-ar"], "clang, llvm-readobj or llvm-ar missing") else { return };
    let target = "x86_64-w64-windows-gnu";
    let compile = |name: &str, source: &str| t.cc_flags(target, name, source, &["-O1", "-ffunction-sections"]);
    compile("user.c", "int f(void); int g(void);\nint start(void) { return f() * 10 + g(); }\n");
    let whole = compile("whole.c", "__attribute__((weak)) int f(void) { return 1; }\nint g(void) { return 3; }\n");
    let later = compile("later.c", "int f(void) { return 2; }\n");
    for (name, member) in [("libwhole.a", &whole), ("liblater.a", &later)] {
        run(Command::new("llvm-ar").arg("rcs").arg(t.path(name)).arg(member));
    }
    let image = t.path("whole.exe");
    let whole = ["-e", "start", "user.obj", "--whole-archive", "libwhole.a", "--no-whole-archive"];
    for (rest, code) in [(&["liblater.a"][..], 23), (&[], 13), (&["libwhole.a"], 13)] {
        gnu_link(&t, "x86_64-w64-mingw32-ld", &image, &[&whole[..], rest].concat());
        if let Some(exit) = exit_code(&image) {
            assert_eq!(exit, code, "{rest:?}");
        }
    }
}

/// One ThinLTO module's optional reference does not hide the weak definition
/// in another, as it does not in one module of full LTO.
#[test]
fn thin_lto_optional_references_find_weak_definitions() {
    let Some(t) = P::with_tools() else { return };
    let user = "extern int hook(void) __attribute__((weak));\nint start(void) { return hook ? hook() : 1; }\n";
    for (arch, linker, entry) in
        [("x86_64", "x86_64-w64-mingw32-ld", "start"), ("i686", "i686-w64-mingw32-ld", "_start")]
    {
        let target = format!("{arch}-w64-windows-gnu");
        for lto in ["-flto", "-flto=thin"] {
            t.cc_flags(&target, "user.c", user, &["-O1", lto]);
            t.cc_flags(&target, "hook.c", "__attribute__((weak)) int hook(void) { return 7; }\n", &["-O1", lto]);
            for inputs in [["user.obj", "hook.obj"], ["hook.obj", "user.obj"]] {
                let image = t.path(&format!("{arch}.exe"));
                gnu_link(&t, linker, &image, &["-e", entry, inputs[0], inputs[1]]);
                if let Some(exit) = exit_code(&image) {
                    assert_eq!(exit, 7, "{arch} {lto} {inputs:?}");
                }
            }
        }
    }
}
