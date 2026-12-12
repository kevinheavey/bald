use crate::support::gnu_ld;
use crate::support::have_mingw_tools;
use crate::support::mingw_cc;
use crate::support::{CONSTRUCTOR_RUNTIME, constructor_images, constructor_imports};
use bald_test_support_base::bald_as;
use bald_test_support_drivers::write_fixture;
use bald_test_support_lld::{Flavor, reference_lld};
use bald_test_support_pe::constructors::constructor_order;
use bald_test_support_pe::pe::{P, pe_command, run};
use std::path::{Path, PathBuf};
use std::process::Command;

/// Compile MSVC-target C `source` as `name` into `<stem>.obj` with `flags`.
fn msvc_cc(t: &P, name: &str, source: &str, flags: &[&str]) -> PathBuf {
    let path = write_fixture(t.path(name), source);
    let object = path.with_extension("obj");
    run(Command::new("clang")
        .args(["--target=x86_64-pc-windows-msvc", "-O1", "-c", "-fno-stack-protector"])
        .args(flags)
        .arg(&path)
        .arg("-o")
        .arg(&object));
    object
}

/// `.CRT$XCU` constructor source printing `ctor <label>`.
fn constructor(label: &str) -> String {
    format!(
        "#pragma section(\".CRT$XCU\",read)\nvoid say(const char*);\n\
         static void ctor_{label}(void) {{ say(\"ctor {label}\"); }}\n\
         __declspec(allocate(\".CRT$XCU\")) __attribute__((used)) static void (*ctor_ptr_{label})(void) = ctor_{label};\n"
    )
}

fn run_both(images: &[PathBuf; 2]) -> Option<[(i32, String); 2]> {
    let mut reference = pe_command(&images[0])?;
    let mut actual = pe_command(&images[1]).unwrap();
    Some([&mut reference, &mut actual].map(|command| {
        let output = command.output().unwrap();
        (output.status.code().unwrap_or(-1), String::from_utf8_lossy(&output.stdout).replace('\r', ""))
    }))
}

/// lld-link appends the LTO output object to the object list when LTO finishes;
/// archive members that only the generated code needs (the `memset`/`memcpy`
/// libcalls LLVM introduces, which are not in the IR symbol table) are loaded
/// afterwards and so follow it: constructors run `ctor n`, `ctor lto`, `ctor
/// memcpy`. The same happens on i386.
#[test]
fn lto_output_precedes_libcall_members_it_loads() {
    let Some(t) = P::requiring(&["llvm-lib", "llvm-dlltool"], "clang, llvm-lib or llvm-dlltool missing") else {
        return;
    };
    let runtime = msvc_cc(&t, "rt.c", CONSTRUCTOR_RUNTIME, &[]);
    let kernel32 = constructor_imports(&t);
    let native = msvc_cc(&t, "n.c", &(constructor("n") + "int impl_n(void) { return 1; }\n"), &[]);
    let libcalls = msvc_cc(
        &t,
        "mc.c",
        &(constructor("memcpy")
            + "void *memcpy(void *d, const void *s, unsigned long long n) \
               { char *a = d; const char *b = s; while (n--) *a++ = *b++; return d; }\n\
               void *memset(void *d, int c, unsigned long long n) \
               { char *a = d; while (n--) *a++ = (char)c; return d; }\n"),
        &["-fno-builtin"],
    );
    let library = t.llvm_lib("lib.lib", &[&native, &libcalls]);
    let main = msvc_cc(
        &t,
        "q.c",
        &(constructor("lto")
            + "struct big { char b[4096]; };\nstruct big g1, g2;\nint impl_n(void);\n\
               __attribute__((noinline)) void cp(struct big *a, struct big *b) { *a = *b; }\n\
               int pmain(void) { cp(&g1, &g2); return impl_n() + g1.b[3]; }\n"),
        &["-flto"],
    );
    let images = constructor_images(&t, "libcall", &[&runtime, &main, &library, &kernel32]);
    for image in &images {
        assert_eq!(constructor_order(image), ["n", "lto", "memcpy"]);
    }
    let Some([expected, actual]) = run_both(&images) else {
        return;
    };
    assert_eq!(expected, (1, "ctor n\nctor lto\nctor memcpy\n".to_owned()), "reference");
    assert_eq!(actual, expected, "a libcall member loaded by the LTO output follows it");
}

/// The MinGW driver passes `-u` to the COFF driver as `-includeoptional:`,
/// which LLD applies only after every input has been read (it only includes the
/// symbol if it is lazy at that point). With `-u impl_g rt.obj lib.lib p.obj`,
/// `p.obj`'s reference to `impl_c` loads `lib.lib(c.obj)` first: constructors
/// `ctor c`, `ctor g`.
#[test]
fn mingw_lld_optional_include_follows_input_references() {
    let Some(t) = P::requiring(&["llvm-lib", "llvm-dlltool"], "clang, llvm-lib or llvm-dlltool missing") else {
        return;
    };
    let runtime = msvc_cc(&t, "rt.c", CONSTRUCTOR_RUNTIME, &[]);
    let kernel32 = constructor_imports(&t);
    let members: Vec<PathBuf> = ["c", "g"]
        .iter()
        .map(|letter| {
            msvc_cc(
                &t,
                &format!("{letter}.c"),
                &(constructor(letter) + &format!("int impl_{letter}(void) {{ return 1; }}\n")),
                &[],
            )
        })
        .collect();
    let members: Vec<&Path> = members.iter().map(PathBuf::as_path).collect();
    let library = t.llvm_lib("lib.lib", &members);
    let user = msvc_cc(&t, "p.c", "int impl_c(void);\nint pmain(void) { return impl_c(); }\n", &[]);
    let link = bald_as(t.dir.path(), "ld.lld");
    let mut bald = Command::new(&link);
    bald.env("BALD_CACHE", "0");
    let images = [(reference_lld(Flavor::LdLld), "ref"), (bald, "bald")].map(|(mut command, who)| {
        let out = t.path(&format!("optional.{who}.exe"));
        let output = command
            .current_dir(t.dir.path())
            .args(["-m", "i386pep", "-e", "mainCRTStartup", "--subsystem", "console", "-u", "impl_g", "-o"])
            .arg(&out)
            .arg(format!("-Map={}", out.with_extension("map").display()))
            .arg(&runtime)
            .arg(&library)
            .arg(&user)
            .arg(&kernel32)
            .output()
            .unwrap();
        assert!(output.status.success(), "{who}: {}", String::from_utf8_lossy(&output.stderr));
        out
    });
    for image in &images {
        assert_eq!(constructor_order(image), ["c", "g"]);
    }
    let Some([expected, actual]) = run_both(&images) else {
        return;
    };
    assert_eq!(expected, (1, "ctor c\nctor g\n".to_owned()), "reference");
    assert_eq!(actual, expected, "the -u member loads after the inputs' references");
}

/// `liba.a(a.o)` defines `a1` and needs `b1` from `libb.a(b.o)`, which needs
/// `a2` from `liba.a(a2.o)`: GNU ld rescans the group and links.
#[test]
fn gnu_group_survives_command_line_symbol_objects() {
    let Some(t) = have_mingw_tools(&["x86_64-w64-mingw32-gcc", "x86_64-w64-mingw32-ar"]).then(P::new) else { return };
    let start = mingw_cc(&t, "s.c", "int a1(void);\nint start(void) { return a1(); }\n");
    let a = mingw_cc(&t, "a.c", "int b1(void);\nint a1(void) { return b1(); }\n");
    let a2 = mingw_cc(&t, "a2.c", "int a2(void) { return 5; }\n");
    let b = mingw_cc(&t, "b.c", "int a2(void);\nint b1(void) { return a2(); }\n");
    run(Command::new("x86_64-w64-mingw32-ar").current_dir(t.dir.path()).arg("rcs").arg("liba.a").arg(&a).arg(&a2));
    run(Command::new("x86_64-w64-mingw32-ar").current_dir(t.dir.path()).arg("rcs").arg("libb.a").arg(&b));
    let link = bald_as(t.dir.path(), "x86_64-w64-mingw32-ld");
    for extra in [["-u", "a1"], ["--defsym", "FOO=0"]] {
        let [reference, actual] = [gnu_ld().as_path(), link.as_path()].map(|linker: &Path| {
            Command::new(linker)
                .env("BALD_CACHE", "0")
                .current_dir(t.dir.path())
                .args(["-e", "start", "-o", "out.exe"])
                .args(extra)
                .arg(&start)
                .args(["-L.", "--start-group", "-la", "-lb", "--end-group"])
                .output()
                .unwrap()
        });
        assert!(reference.status.success(), "reference {extra:?}: {}", String::from_utf8_lossy(&reference.stderr));
        assert!(
            actual.status.success(),
            "bald rejects what GNU ld links with {extra:?}: {}",
            String::from_utf8_lossy(&actual.stderr)
        );
    }
}
