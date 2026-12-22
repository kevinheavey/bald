#![cfg(target_os = "linux")]

use bald_test_support_base::cross::Cross;

/// A gcc `inline thread_local` (an STB_GNU_UNIQUE TLS object in a COMDAT
/// `.tdata` group) defined both by a `-Bsymbolic` library and by the program.
const UNIQUE_TLS_LIB: &str = "inline thread_local int tl0 = 500;\nint libget() { return tl0++; }\n";
const UNIQUE_TLS_MAIN: &str = r#"#include <cstdio>
inline thread_local int tl0 = 500;
int libget();
int main() { int a = libget(); int b = tl0++; int c = libget(); std::printf("%d %d %d\n", a, b, c); }
"#;

#[test]
fn s390x_gnu_exported_executable_tls_keeps_symbolic_tpoff() {
    let Some(mut c) = Cross::glibc::<true>(
        "s390x-linux-gnu-",
        &["qemu-s390x-static", "qemu-s390x"],
        "/usr/s390x-linux-gnu",
        "skipping: no s390x-linux-gnu g++ / qemu-s390x / sysroot",
    ) else {
        return;
    };
    c.env.push(("BALD_CACHE", "0".to_string()));
    c.write("lu.cc", UNIQUE_TLS_LIB);
    c.write("mu.cc", UNIQUE_TLS_MAIN);
    c.cxx(&["-O1", "-fPIC", "-shared", "-Wl,-Bsymbolic", "lu.cc", "-o", "liblu.so"]);
    c.cxx(&["-O1", "-fPIC", "mu.cc", "-L.", "-llu", "-o", "m"]);
    let tpoff = c.dynamic_relocations("m", "R_390_TLS");
    let (out, code) = c.run("m", &[]);
    assert_eq!(
        (out.as_str(), code, tpoff.iter().any(|r| r == "R_390_TLS_TPOFF tl0")),
        ("500 501 502\n", Some(0), true),
        "GNU ld 2.42 keeps an IE slot with R_390_TLS_TPOFF tl0 so the unique TLS object is shared; bald's relocations: {tpoff:?}"
    );
}

/// LLD 23 binds a `-Bsymbolic` library's GNU-unique thread-locals locally:
/// that library keeps its own C++ `inline thread_local` instance (no TLS
/// record names it), while GNU ld shares one through the loader's unique
/// table. ld.lld 18 named the module word only.
#[test]
fn lld_bsymbolic_library_keeps_its_own_unique_thread_local() {
    use bald_test_support_drivers::{scratch_dir, uncached_in};
    if !bald_test_support_base::elf_tools::available("g++") {
        println!("skipping: g++ not available");
        return;
    }
    let dir = &scratch_dir();
    let bin = dir.join("bin");
    std::fs::create_dir_all(&bin).unwrap();
    bald_test_support_base::bald_as(&bin, "ld.lld");
    let b = format!("-B{}", bin.display());
    for (name, text) in [
        ("la.cc", "inline thread_local int tl0 = 500;\nint aget() { return tl0++; }\n"),
        ("lb.cc", "inline thread_local int tl0 = 500;\nint bget() { return tl0++; }\n"),
        (
            "m.cc",
            "#include <cstdio>\nint aget(); int bget();\n\
             int main() { int a = aget(); int b = bget(); int c = aget(); std::printf(\"%d %d %d\\n\", a, b, c); }\n",
        ),
    ] {
        std::fs::write(dir.join(name), text).unwrap();
    }
    let link = |args: &[&str], what: &str| {
        let out = uncached_in("g++", dir).arg(&b).arg("-fuse-ld=lld").args(args).output().unwrap();
        assert!(out.status.success(), "{what}: {}", String::from_utf8_lossy(&out.stderr));
    };
    link(&["-O1", "-fPIC", "-shared", "-Wl,-Bsymbolic", "la.cc", "-o", "liba.so"], "liba.so");
    link(&["-O1", "-fPIC", "-shared", "lb.cc", "-o", "libb.so"], "libb.so");
    link(&["-O1", "m.cc", "-L.", "-lb", "-la", "-o", "m"], "m");
    let relocs = std::process::Command::new("readelf").args(["-rW"]).arg(dir.join("liba.so")).output().unwrap();
    let named: Vec<_> =
        String::from_utf8_lossy(&relocs.stdout).lines().filter(|l| l.contains("tl0")).map(str::to_owned).collect();
    assert!(named.is_empty(), "no dynamic record names liba.so's tl0, as in LLD 23: {named:?}");
    let out = std::process::Command::new(dir.join("m")).env("LD_LIBRARY_PATH", dir).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&out.stdout), "500 500 501\n", "liba.so keeps its own tl0, as with LLD 23");
}
