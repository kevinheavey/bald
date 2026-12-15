#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]
#![forbid(unsafe_code)]

//! Direct observations across the plugin boundary. These check the
//! recorded resolution, the actual binding and the consumer independently.
use bald_validate_elf::{dynamic, parse_pie};
use std::fs;
use std::os::unix::fs::symlink;
use std::path::Path;
use std::process::Command;

fn run(dir: &Path, tool: &str, args: &[&str]) -> String {
    let out = Command::new(tool).env("LC_ALL", "C").args(args).current_dir(dir).output().unwrap();
    assert!(out.status.success(), "{tool} {args:?}: {out:?}");
    String::from_utf8(out.stdout).unwrap()
}

fn fixture() -> tempfile::TempDir {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let linker = fs::canonicalize(std::env::var_os("BALD_INTERNAL_TEST_LTO_LINKER").unwrap()).unwrap();
    for name in ["ld.bfd", "ld.lld", "ld"] {
        symlink(&linker, dir.join(name)).unwrap();
    }
    for (source, contents) in [
        ("unused.c", "int main(void){ return 0; }"),
        ("foo.c", "extern int foo(void); int main(void){ return foo(); }"),
        ("real.c", "extern int __real_foo(void); int main(void){ return __real_foo(); }"),
        ("call.c", "extern int probe(void); int main(void){ return probe(); }"),
        ("probe.c", "extern int foo(void); int probe(void){ return foo(); }"),
        ("wrapper.c", "int __wrap_foo(void){ return 33; }"),
        ("provider.c", "int foo(void){ return 11; }"),
        ("version.map", "V { global: foo; };"),
        ("member.c", "int foo(void){ return 22; } int from_archive = 1;"),
    ] {
        fs::write(dir.join(source), contents).unwrap();
    }
    run(dir, "clang", &["-O2", "-c", "unused.c", "foo.c", "real.c", "call.c", "member.c"]);
    run(dir, "clang", &["-O2", "-flto=full", "-c", "probe.c", "wrapper.c"]);
    run(dir, "clang", &["-O2", "-flto=full", "-c", "foo.c", "-o", "ir.o"]);
    run(
        dir,
        "clang",
        &[
            "-shared",
            "-fPIC",
            "-nostdlib",
            "provider.c",
            "-Wl,-soname,libV.so,--version-script=version.map",
            "-o",
            "libV.so",
        ],
    );
    run(dir, "ar", &["crs", "liblater.a", "member.o"]);
    tmp
}

struct Link {
    decisions: String,
    symbols: Vec<Vec<u8>>,
    needed: Vec<Vec<u8>>,
    version: bool,
    result: i32,
}

impl Link {
    fn check(&self, keep: bool, result: i32) {
        let mut expected = vec![b"libc.so.6".to_vec()];
        if keep {
            expected.insert(0, b"libV.so".to_vec());
        }
        assert_eq!(self.needed, expected);
        assert_eq!(self.result, result);
        assert_eq!(self.version, result == 11);
        assert_eq!(self.symbols.iter().any(|name| name == b"from_archive"), result == 22);
    }
}

fn link(dir: &Path, flavor: &str, inputs: &[&str]) -> Link {
    let _ = fs::remove_file(dir.join("app.resolution.txt"));
    let gcc = flavor == "gcc";
    let mut args = vec!["-B./", "-pie", "-Wl,--no-incremental,--no-fork,--as-needed", "-o", "app"];
    if gcc {
        args.extend(["-flto", "-O2"]);
    } else {
        args.extend([flavor, "-flto=full", "-Wl,--save-temps"]);
    }
    args.extend_from_slice(inputs);
    run(dir, if gcc { "gcc" } else { "clang" }, &args);
    let data = fs::read(dir.join("app")).unwrap();
    let image = parse_pie(&data).unwrap();
    let mut tables = dynamic::read(&image, |name| {
        matches!(
            name,
            b".dynstr"
                | b".dynsym"
                | b".dynamic"
                | b".hash"
                | b".gnu.hash"
                | b".rela.dyn"
                | b".rela.plt"
                | b".got.plt"
                | b".got"
                | b".interp"
                | b".gnu.version"
                | b".gnu.version_r"
        )
    })
    .unwrap();
    let needed = tables
        .tags
        .take_needed()
        .into_iter()
        .map(|at| dynamic::string(tables.strings.data, at).unwrap().to_vec())
        .collect();
    let listing = run(dir, "readelf", &["--dyn-syms", "-W", "app"]);
    let version = listing.lines().any(|line| line.split_ascii_whitespace().nth(7) == Some("foo@V"));
    let symbols = image.symbols.iter().filter(|s| s.section != 0).map(|s| s.name.to_vec()).collect();
    let decisions = fs::read_to_string(dir.join("app.resolution.txt")).unwrap_or_default();
    let result =
        Command::new(dir.join("app")).env_clear().env("LD_LIBRARY_PATH", dir).status().unwrap().code().unwrap();
    Link { decisions, symbols, needed, version, result }
}

#[test]
#[ignore = "requires Clang, LTO-enabled Bald, LLVMgold, GNU readelf and glibc"]
fn ir_demand_before_and_after_optimization_and_archive_selection() {
    let tmp = fixture();
    let dir = tmp.path();
    for driver in ["-fuse-ld=bfd", "-fuse-ld=lld"] {
        // Identical IR. Only the native consumer determines whether
        // optimization removes the sole use of the shared library.
        for (main, live) in [("call.o", true), ("unused.o", false)] {
            let out = link(dir, driver, &[main, "probe.o", "libV.so"]);
            out.check(live || driver == "-fuse-ld=bfd", if live { 11 } else { 0 });
            let flags = if live { "plx" } else { "pl" };
            assert_eq!(out.decisions, format!("probe.o\n-r=probe.o,probe,{flags}\n-r=probe.o,foo,\n"));
            assert_eq!(out.symbols.iter().any(|s| s == b"probe"), live);
        }
        for main in ["foo.o", "ir.o"] {
            let first = link(dir, driver, &[main, "libV.so", "liblater.a"]);
            let last = link(dir, driver, &[main, "liblater.a", "libV.so"]);
            first.check(true, 11);
            last.check(false, 22);
            if main == "ir.o" {
                assert!(first.decisions.lines().any(|line| line == "-r=ir.o,foo,"));
                assert!(last.decisions.lines().any(|line| line == "-r=ir.o,foo,l"));
            }
        }
    }
}

#[test]
#[ignore = "requires Clang, GCC, LTO-enabled Bald, LLVMgold, GNU readelf and glibc"]
fn unused_wrapper_is_ir_only_until_an_original_or_gnu_real_reference() {
    let tmp = fixture();
    let dir = tmp.path();
    run(dir, "gcc", &["-O2", "-flto", "-c", "wrapper.c", "-o", "gcc.o"]);
    for driver in ["gcc", "-fuse-ld=bfd", "-fuse-ld=lld"] {
        let wrapper = if driver == "gcc" { "gcc.o" } else { "wrapper.o" };
        for (main, exit, live) in
            [("unused.o", 0, false), ("foo.o", 33, true), ("real.o", 11, driver != "-fuse-ld=lld")]
        {
            let out = link(dir, driver, &[main, wrapper, "-Wl,--wrap=foo", "libV.so"]);
            out.check(exit == 11, exit);
            if driver != "gcc" {
                let flags = if live { "plx" } else { "pl" };
                assert_eq!(out.decisions, format!("wrapper.o\n-r=wrapper.o,__wrap_foo,{flags}\n"), "{driver} {main}");
            }
            assert_eq!(out.symbols.iter().any(|s| s == b"__wrap_foo"), live, "{driver} {main}");
        }
    }
}

#[test]
#[ignore = "requires Clang, LTO-enabled Bald, LLVMgold, GNU readelf and glibc"]
fn lowering_a_memcpy_intrinsic_still_reaches_its_ir_wrapper() {
    let tmp = fixture();
    let dir = tmp.path();
    fs::write(
        dir.join("copy.c"),
        r#"
        void *copy(void *d, const void *s, unsigned long n) {return __builtin_memcpy(d,s,n);}
        void *__wrap_memcpy(void *d, const void *s, unsigned long n) {*(char*)d=44; return d;}
    "#,
    )
    .unwrap();
    fs::write(
        dir.join("mem.c"),
        r#"
        extern void *copy(void *, const void *, unsigned long);
        int main(void) {char dst[8]={0}; copy(dst,"abc",4); return dst[0];}
    "#,
    )
    .unwrap();
    run(dir, "clang", &["-O2", "-flto=full", "-c", "copy.c"]);
    run(dir, "clang", &["-O2", "-c", "mem.c"]);
    let out = link(dir, "-fuse-ld=bfd", &["mem.o", "copy.o", "-Wl,--wrap=memcpy"]);
    out.check(false, 44);
    assert_eq!(out.decisions, "copy.o\n-r=copy.o,copy,plx\n-r=copy.o,__wrap_memcpy,plx\n");
}

#[test]
#[ignore = "requires Clang, LTO-enabled Bald, LLVMgold, GNU readelf and glibc"]
fn gnu_wrap_barriers_distinguish_originals_from_unused_wrappers_across_modules() {
    let tmp = fixture();
    let dir = tmp.path();
    fs::write(
        dir.join("other.c"),
        r#"
        int __wrap_unused(void) { return 19; }
        int __wrap_other(void) { return 23; }
    "#,
    )
    .unwrap();
    fs::write(
        dir.join("both.c"),
        r#"
        extern int foo(void), other(void);
        int main(void) { return foo() + other(); }
    "#,
    )
    .unwrap();
    run(dir, "clang", &["-O2", "-flto=full", "-c", "both.c", "other.c"]);
    for flags in ["-Wl,--wrap=foo,--wrap=other", "-Wl,--wrap=other,--wrap=unused,--wrap=foo"] {
        let link = link(dir, "-fuse-ld=bfd", &["wrapper.o", "other.o", "both.o", flags]);
        link.check(false, 56);
        assert!(!link.symbols.iter().any(|s| s == b"__wrap_unused"));
    }
}
