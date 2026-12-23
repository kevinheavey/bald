#![cfg(not(windows))]
//! Data bounds a shared library reads through `.dynsym` must still cover
//! data a relink moves.
use bald_test_support_base::elf_core::{TestDir, output_ok, run};
use bald_test_support_elf::elf_harness::driver;

#[test]
fn shared_library_reads_of_bss_bounds_cover_grown_bss() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let scan = t.path("scan.c");
    std::fs::write(
        &scan,
        "extern char __bss_start[] __attribute__((weak)), _end[] __attribute__((weak));\n\
         int in_bss(void *p) { return (char *)p >= __bss_start && (char *)p < _end; }\n",
    )
    .unwrap();
    let library = t.path("libscan.so");
    output_ok(
        std::process::Command::new("cc").args(["-shared", "-fPIC", "-o"]).arg(&library).arg(&scan),
        "scan library",
    );
    let main = t.obj(
        "main.c",
        "extern int counter[]; int bump(void); int in_bss(void *);\n\
         int main(void) { return bump() * 10 + in_bss(counter); }\n",
        &["-O1"],
    );
    let link = |edit: &str, cache: &std::path::Path| {
        let object = t.path("edit.o");
        let source = t.path("edit.c");
        std::fs::write(&source, edit).unwrap();
        output_ok(std::process::Command::new("cc").args(["-c", "-O1", "-o"]).arg(&object).arg(&source), "edit");
        let exe = t.path("out");
        output_ok(
            driver(&t, "cc")
                .args(["-no-pie", "-Wl,--incremental,--no-fork"])
                .arg(&main)
                .arg(&object)
                .arg(&library)
                .arg(format!("-Wl,-rpath,{}", t.path("").display()))
                .arg("-o")
                .arg(&exe)
                .env("BALD_CACHE", cache),
            "incremental link",
        );
        run(&exe).status.code()
    };
    let cache = t.path("cache");
    assert_eq!(link("int counter[4]; int bump(void) { return ++counter[0]; }", &cache), Some(11));
    // The array outgrows its slot, so a re-placement would move it out of
    // the old [__bss_start, _end) the library binds to.
    assert_eq!(link("int counter[400]; int bump(void) { return counter[0] += 2; }", &cache), Some(21));
    assert_eq!(link("int counter[400]; int bump(void) { return counter[0] += 2; }", &t.path("cold")), Some(21));
}

/// Who reads the bounds.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Reader {
    /// A library of the link.
    Library,
    /// A plugin that the link never sees.
    Plugin,
    /// The object that the edit changes.
    Edited,
}

/// `inside` tells whether an address is inside the range that ends at the bounds.
const TEXT_READER: &str = "extern char etext[], _etext[];\n\
     int inside(void *p) { return (char *)p < etext && (char *)p < _etext; }\n";
const DATA_READER: &str = "extern char __data_start[], _edata[], __bss_start[], _end[];\n\
     int inside(void *p) { char *c = p; return (c >= __data_start && c < _edata) || (c >= __bss_start && c < _end); }\n";
const LOAD_PLUGIN: &str = "#include <dlfcn.h>\n\
     static int inside(void *p) {\n\
       void *plugin = dlopen(PLUGIN, RTLD_NOW);\n\
       return plugin ? ((int (*)(void *))dlsym(plugin, \"inside\"))(p) : 2;\n\
     }\n";

/// What an edit adds, the reader that checks it, and the source for a size.
type Added = (&'static str, &'static str, fn(usize) -> String);

/// An edit adds a function or a variable that no longer fits in the original
/// ranges. A patch cannot move the bounds, so whoever reads them needs a full link.
#[test]
fn bounds_that_someone_can_read_cover_what_an_edit_adds() {
    if TestDir::x86_64().is_none() {
        return;
    }
    let added: [Added; 3] = [
        ("code", TEXT_READER, |n| {
            format!(
                "int added{n}(int a) {{ __asm__ volatile(\".rept {n}; nop; .endr\"); return a; }}\n\
                 int check(void) {{ return inside((void *)added{n}); }}\n"
            )
        }),
        ("data", DATA_READER, |n| format!("char added[{n}] = {{1}};\nint check(void) {{ return inside(added); }}\n")),
        ("bss", DATA_READER, |n| format!("char added[{n}];\nint check(void) {{ return inside(added); }}\n")),
    ];
    for flavor in ["bfd", "lld"] {
        for reader in [Reader::Library, Reader::Plugin, Reader::Edited] {
            // `-E` exports none of these names from an LLD link.
            if flavor == "lld" && reader == Reader::Plugin {
                continue;
            }
            for pie in ["-pie", "-no-pie"] {
                for (what, bounds, added) in added {
                    let why = format!("{flavor} {reader:?} {pie} {what}");
                    let Some(mut t) = TestDir::x86_64() else { return };
                    let folder = t.path(flavor);
                    std::fs::create_dir(&folder).unwrap();
                    bald_test_support_base::bald_as(&folder, &format!("ld.{flavor}"));
                    let source = t.write("reader.c", bounds);
                    let library = t.path("libreader.so");
                    let mut compile = std::process::Command::new("cc");
                    compile.args(["-shared", "-fPIC", "-Wl,-soname,libreader.so", "-o"]).arg(&library).arg(&source);
                    output_ok(&mut compile, "reader");
                    let main =
                        t.obj("main.c", "int check(void);\nint main(void) { return check(); }\n", &["-O1", "-fPIE"]);
                    let ask = match reader {
                        Reader::Library => "int inside(void *);\n".to_owned(),
                        Reader::Plugin => LOAD_PLUGIN.replace("PLUGIN", &format!("{:?}", library.to_str().unwrap())),
                        Reader::Edited => bounds.to_owned(),
                    };
                    let link = |size: usize| {
                        let source = t.write("edit.c", format!("{ask}{}", added(size)));
                        let object = t.path("edit.o");
                        let mut compile = std::process::Command::new("cc");
                        compile.args(["-c", "-O1", "-fPIE", "-ffunction-sections", "-fdata-sections", "-o"]);
                        output_ok(compile.arg(&object).arg(&source), "edit");
                        let exe = t.path("out");
                        let mut command = std::process::Command::new("cc");
                        command.arg(format!("-B{}/", folder.display())).arg(format!("-fuse-ld={flavor}")).arg(pie);
                        command.args(["-Wl,--incremental,--no-fork,--stats"]).arg(&main).arg(&object);
                        match reader {
                            Reader::Library => {
                                command.arg(&library).arg(format!("-Wl,-rpath,{}", t.path("").display()));
                            }
                            // `-u` defines the names for the text, which GNU ld only provides.
                            Reader::Plugin => {
                                command.args(["-rdynamic", "-Wl,-u,etext,-u,_etext", "-ldl"]);
                            }
                            Reader::Edited => {}
                        }
                        command.arg("-o").arg(&exe).env("BALD_CACHE", t.path("cache"));
                        let out = command.output().unwrap();
                        let log = String::from_utf8_lossy(&out.stderr).into_owned();
                        assert!(out.status.success(), "{why}: {log}");
                        (run(&exe).status.code(), log)
                    };
                    assert_eq!(link(8).0, Some(1), "{why}: first link");
                    let (code, log) = link(6000);
                    assert_eq!(code, Some(1), "{why}: {log}");
                    // The proof saw the bound; the relink did not fail for another reason.
                    assert!(
                        log.contains("which moved code or data would escape") || log.contains("cannot describe"),
                        "{why}: {log}"
                    );
                }
            }
        }
    }
}

/// Exported bounds do not stop patches that stay inside them, nor does a
/// program's own variable of the same name.
#[test]
fn exported_bounds_leave_other_edits_patchable() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.obj("main.c", "int check(void);\nint main(void) { return check(); }\n", &["-O1"]);
    for (own, first, second) in [
        // GNU mode's `-rdynamic` exports `_end`, but no name for the end of the text.
        (
            "",
            "int check(void) { return 1; }\n",
            "int add(int a) { __asm__ volatile(\".rept 6000; nop; .endr\"); return a; }\nint check(void) { return add(2); }\n",
        ),
        // LLD mode exports no bound, so this `end` is the only one.
        (
            "int end = 1;\n",
            "char data[8] = {1};\nint check(void) { return data[0]; }\n",
            "char data[6000] = {2};\nint check(void) { return data[0]; }\n",
        ),
    ] {
        let flavor = if own.is_empty() { "bfd" } else { "lld" };
        let folder = t.path(flavor);
        std::fs::create_dir(&folder).unwrap();
        bald_test_support_base::bald_as(&folder, &format!("ld.{flavor}"));
        let link = |edit: &str| {
            let (source, object, exe) = (t.write("edit.c", format!("{own}{edit}")), t.path("edit.o"), t.path("out"));
            output_ok(std::process::Command::new("cc").args(["-c", "-O1", "-o"]).arg(&object).arg(&source), "edit");
            let mut command = std::process::Command::new("cc");
            command.arg(format!("-B{}/", folder.display())).arg(format!("-fuse-ld={flavor}"));
            command.args(["-rdynamic", "-Wl,--incremental,--no-fork,--stats"]).arg(&main).arg(&object);
            let out =
                command.arg("-o").arg(&exe).env("BALD_CACHE", t.path(&format!("cache-{flavor}"))).output().unwrap();
            let log = String::from_utf8_lossy(&out.stderr).into_owned();
            assert!(out.status.success(), "{log}");
            (run(&exe).status.code(), log)
        };
        assert_eq!(link(first).0, Some(1));
        let (code, log) = link(second);
        assert_eq!(code, Some(2), "{log}");
        assert!(log.contains("replace-link:"), "{flavor}: {log}");
    }
}
