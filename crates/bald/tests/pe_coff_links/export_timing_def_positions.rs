use crate::support::cc;
use crate::support::constructor_order_by;
use crate::support::gnu_ld;
use crate::support::have_mingw_tools;
use crate::support::mingw_cc;
use crate::support::{constructor_images, constructor_imports, constructor_member, constructor_runtime};
use bald_test_support_base::bald_as;
use bald_test_support_pe::pe::{P, pe_command, run};
use std::path::{Path, PathBuf};
use std::process::Command;

fn run_constructors(images: &[PathBuf; 2]) -> Option<[(i32, String); 2]> {
    let mut reference = pe_command(&images[0])?;
    let mut actual = pe_command(&images[1]).unwrap();
    Some([&mut reference, &mut actual].map(|command| {
        let output = command.env("WINEDEBUG", "-all").output().unwrap();
        (output.status.code().unwrap_or(-1), String::from_utf8_lossy(&output.stdout).replace('\r', ""))
    }))
}

/// lld-link compiles all bitcode after symbol resolution and appends the LTO
/// output object after every native input, archive members included, so the
/// native `d.obj` constructor runs first: `ctor d`, `ctor e`. Loose objects
/// (`main.obj e.obj d.obj`) match; the same happens with `e.obj` in a separate
/// library before or after `d.obj`'s, with a bitcode `main.obj`, on i386, and
/// through the MinGW `ld.lld -m i386pep` driver.
#[test]
fn lto_output_follows_native_archive_members() {
    let Some(t) = P::requiring(&["llvm-lib", "llvm-dlltool"], "clang, llvm-lib or llvm-dlltool missing") else {
        return;
    };
    let runtime = constructor_runtime(&t);
    let kernel32 = constructor_imports(&t);
    let native = constructor_member(&t, "d", &[]);
    let bitcode = constructor_member(&t, "e", &["-flto"]);
    let library = t.llvm_lib("lib.lib", &[&native, &bitcode]);
    let main =
        cc(&t, "m.c", "int impl_d(void);\nint impl_e(void);\nint pmain(void) { return impl_d() + impl_e(); }\n", &[]);
    let images = constructor_images(&t, "lto", &[&runtime, &main, &library, &kernel32]);
    for image in &images {
        assert_eq!(constructor_order(image, Some('e')), "de", "native before generated constructor pointers");
    }
    let Some([expected, actual]) = run_constructors(&images) else { return };
    assert_eq!(expected, (2, "ctor d\nctor e\n".to_owned()), "reference");
    assert_eq!(actual, expected, "constructor order of the native member and the LTO output");
}

/// `s.o -lp y.o --start-group -lp --end-group`: `libp.a(bp.o)` defines `f_b`,
/// which only `y.o` references. GNU ld scans each command-line occurrence of an
/// archive on its own: the first `-lp` comes before any reference and loads
/// nothing, the second one (in the group, after `y.o`) loads `bp.o`, and the
/// link succeeds.
#[test]
fn gnu_archive_repeated_in_a_later_group_is_scanned_there() {
    let Some(t) = have_mingw_tools(&["x86_64-w64-mingw32-gcc", "x86_64-w64-mingw32-ar"]).then(P::new) else { return };
    let start = mingw_cc(&t, "s.c", "int start(void) { return 0; }\n");
    let user = mingw_cc(&t, "y.c", "int f_b(void);\nint yb(void) { return f_b(); }\n");
    let provider = mingw_cc(&t, "bp.c", "int f_b(void) { return 3; }\n");
    run(Command::new("x86_64-w64-mingw32-ar").current_dir(t.dir.path()).arg("rcs").arg("libp.a").arg(&provider));
    let link = bald_as(t.dir.path(), "x86_64-w64-mingw32-ld");
    let [reference, actual] = [gnu_ld().as_path(), link.as_path()].map(|linker: &Path| {
        Command::new(linker)
            .env("BALD_CACHE", "0")
            .current_dir(t.dir.path())
            .args(["-e", "start", "-o", "out.exe"])
            .arg(&start)
            .args(["-L.", "-lp"])
            .arg(&user)
            .args(["--start-group", "-lp", "--end-group"])
            .output()
            .unwrap()
    });
    assert!(reference.status.success(), "reference: {}", String::from_utf8_lossy(&reference.stderr));
    assert!(actual.status.success(), "bald rejects what GNU ld links: {}", String::from_utf8_lossy(&actual.stderr));
}

/// lld-link loads a lazy archive member as soon as an undefined symbol meets
/// it, in the order a file's symbol table lists the undefined symbols; for
/// bitcode that is the IR symbol table order (`llvm-nm -p`: `impl_g impl_c
/// impl_b impl_a`), so the constructors run g, c, b, a. The same happens when
/// the bitcode is itself an archive member loaded after the library was read
/// (`rt.obj abc.lib q.lib` and `q.lib abc.lib` with bitcode `q.lib(q.obj)`),
/// with ThinLTO, on i386 and through `ld.lld -m i386pep`.
#[test]
fn bitcode_references_load_lazy_members_in_symbol_table_order() {
    let Some(t) = P::requiring(&["llvm-lib", "llvm-dlltool"], "clang, llvm-lib or llvm-dlltool missing") else {
        return;
    };
    let runtime = constructor_runtime(&t);
    let kernel32 = constructor_imports(&t);
    let members: Vec<PathBuf> = ["g", "c", "b", "a"].iter().map(|letter| constructor_member(&t, letter, &[])).collect();
    let members: Vec<&Path> = members.iter().map(PathBuf::as_path).collect();
    let library = t.llvm_lib("abc.lib", &members);
    let main = cc(
        &t,
        "q.c",
        "int impl_g(void);\nint impl_c(void);\nint impl_b(void);\nint impl_a(void);\n\
         int pmain(void) { return impl_g() + impl_c() + impl_b() + impl_a(); }\n",
        &["-flto"],
    );
    let images = constructor_images(&t, "order", &[&runtime, &library, &main, &kernel32]);
    for image in &images {
        assert_eq!(constructor_order(image, None), "gcba", "bitcode reference order in actual constructor pointers");
    }
    let Some([expected, actual]) = run_constructors(&images) else { return };
    assert_eq!(expected, (4, "ctor g\nctor c\nctor b\nctor a\n".to_owned()), "reference");
    assert_eq!(actual, expected, "constructor order of the members the bitcode loads");
}

fn constructor_order(image: &Path, generated: Option<char>) -> String {
    constructor_order_by(image, |symbol, member| {
        let symbol = if symbol.starts_with("ctor_ptr") {
            "ctor_ptr"
        } else if symbol == "ctor" || symbol.starts_with("ctor.") {
            "ctor"
        } else {
            return None;
        };
        let label =
            if member.contains("lto") || member.contains("LTO") { generated? } else { member.chars().next()? };
        Some((symbol, label))
    })
}
