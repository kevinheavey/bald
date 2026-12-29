#![cfg(not(windows))]
use bald_test_support_base::elf_core::{TestDir, run};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;
use bald_test_support_elf::elf_harness::driver;
use std::path::PathBuf;

fn check(old: &str, new: &str, script: Option<&str>, expected: i32) {
    check_as("-static", old, new, script, expected);
}

fn check_as(kind: &str, old: &str, new: &str, script: Option<&str>, expected: i32) {
    let Some(mut t) = TestDir::x86_64() else { return };
    let flags = ["-O1", "-ffunction-sections", "-fasynchronous-unwind-tables", "-fPIC", "-fcf-protection=none"];
    let main = t.obj("main.c", "int g(void); int main(void){return g();}", &flags);
    let edit = t.obj("edit.c", old, &flags);
    let mut inputs: Vec<PathBuf> = vec![main, edit];
    if let Some(text) = script {
        let path = write_fixture(t.path("provide.ld"), text);
        inputs.push(path);
    }
    for (source, cold) in [(None, false), (Some(new), false), (None, true)] {
        if let Some(source) = source {
            t.obj("edit.c", source, &flags);
        }
        let exe = t.path(if cold { "fresh" } else { "out" });
        driver(&t, "cc")
            .args([kind, "-Wl,--incremental,--no-fork,--eh-frame-hdr"])
            .args(&inputs)
            .arg("-o")
            .arg(&exe)
            .env("BALD_CACHE", if cold { "0".into() } else { t.path("cache") })
            .checked_as("binding relink");
        if source.is_some() || cold {
            assert_eq!(run(&exe).status.code(), Some(expected));
        }
    }
}
#[test]
fn weak_reference_activates_provide() {
    check(
        "int k=42; int g(void){return 1;}",
        "int k=42; extern int supplied __attribute__((weak)); int g(void){return &supplied ? supplied : 7;}",
        Some("PROVIDE(supplied = k);"),
        42,
    );
}
#[test]
fn object_definition_replaces_provided_alias() {
    check(
        "int f(void){return 1;} int alias(void); int g(void){return alias();}",
        "int f(void){return 1;} int alias(void){return 42;} int g(void){return alias();}",
        Some("PROVIDE(alias = f);"),
        42,
    );
}
#[test]
fn default_version_can_be_removed() {
    check("int impl(void){return 1;} __asm__(\".symver impl,g@@V1\");", "int g(void){return 42;}", None, 42);
}
#[test]
fn new_weak_eh_frame_header_reference() {
    check(
        "int g(void){return 1;}",
        "extern char __GNU_EH_FRAME_HDR[] __attribute__((weak)); int g(void){return __GNU_EH_FRAME_HDR ? 42 : 7;}",
        None,
        42,
    );
}

/// GNU ld's script defines the first name, and both of Bald's modes the other.
#[test]
fn new_weak_references_to_section_bounds() {
    for name in ["__tdata_start", ".startof..text"] {
        check(
            "int g(void){return 1;}",
            &format!("extern char at[] __asm__(\"{name}\") __attribute__((weak)); int g(void){{return at ? 42 : 7;}}"),
            None,
            42,
        );
    }
}

/// The patch of a dynamic image left these to the loader, which has none.
#[test]
fn new_weak_references_to_names_of_the_link_in_dynamic_images() {
    for (kind, name) in
        ["-pie", "-no-pie"].iter().flat_map(|kind| [(kind, "__ehdr_start"), (kind, "__init_array_start")])
    {
        check_as(
            kind,
            "int g(void){return 1;}",
            &format!("extern char {name}[] __attribute__((weak)); int g(void){{return {name} ? 42 : 7;}}"),
            None,
            42,
        );
    }
}

#[test]
fn new_archive_reference_observes_command_order() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let flags = ["-O1", "-ffunction-sections", "-fasynchronous-unwind-tables"];
    let main = t.obj("main.c", "int g(void); int main(void){return g();}", &flags);
    let edit = t.obj("edit.c", "int g(void){return 1;}", &flags);
    let a = t.obj("a.c", "int zf(void){return 11;}", &flags);
    let b = t.obj("b.c", "int zf(void){return 42;}", &flags);
    t.archive("libA.a", &[&a], "rcs");
    t.archive("libB.a", &[&b], "rcs");
    let inputs = [main, t.path("libA.a"), edit, t.path("libB.a")];
    for changed in [false, true] {
        if changed {
            t.obj("edit.c", "int zf(void); int g(void){return zf();}", &flags);
        }
        let exe = t.path("out");
        driver(&t, "cc")
            .args(["-static", "-Wl,--incremental,--no-fork,--eh-frame-hdr"])
            .args(&inputs)
            .arg("-o")
            .arg(&exe)
            .env("BALD_CACHE", t.path("cache"))
            .checked_as("archive binding relink");
        assert_eq!(run(&exe).status.code(), Some(if changed { 42 } else { 1 }));
    }
}

#[test]
fn default_version_can_move_between_implementations() {
    check(
        "int a(void){return 1;} int b(void){return 42;} __asm__(\".symver a,g@@V1\"); __asm__(\".symver b,g@V2\");",
        "int a(void){return 1;} int b(void){return 42;} __asm__(\".symver a,g@V1\"); __asm__(\".symver b,g@@V2\");",
        None,
        42,
    );
}

/// `--no-gnu-unique` makes unique symbols global (weak in LLD's links), those
/// of an edited object too, so the loader does not pin the library for them.
#[test]
fn patches_write_no_unique_symbols_under_no_gnu_unique() {
    let unique = |name: &str| {
        format!(
            "__asm__(\".pushsection .data.{name},\\\"aw\\\"; .balign 8; .type {name},@gnu_unique_object; \
             .size {name},8; {name}: .quad 3; .popsection\");"
        )
    };
    for (mode, binding) in [("ld.bfd", " GLOBAL "), ("ld.lld", " WEAK ")] {
        let Some(mut t) = TestDir::x86_64() else { return };
        let flags = ["-O1", "-ffunction-sections", "-fasynchronous-unwind-tables", "-fPIC"];
        let first = t.obj("first.c", &format!("{}int a(void){{return 1;}}", unique("u")), &flags);
        let edit = t.obj("edit.c", "int g(void){return 1;}", &flags);
        let dir = t.path("");
        let link = |out: &str, cache: &str| {
            let output = bald_test_support_elf::elf_harness::bald_ld()
                .args(["-flavor", mode])
                .args([
                    "-shared",
                    "--incremental",
                    "--no-gnu-unique",
                    "--hash-style=gnu",
                    "--eh-frame-hdr",
                    "--no-fork",
                    "--stats",
                ])
                .args([&first, &edit])
                .arg("-o")
                .arg(dir.join(out))
                .env("BALD_CACHE", cache)
                .checked_as("unique relink");
            String::from_utf8_lossy(&output.stderr).into_owned()
        };
        let cache = t.path("cache").display().to_string();
        link("out", &cache);
        link("out", &cache);
        t.obj("edit.c", &format!("{}int g(void){{return 2;}} int h(void){{return 3;}}", unique("v")), &flags);
        let log = link("out", &cache);
        assert!(log.contains("replace-link:"), "{mode}: {log}");
        link("fresh", "0");
        for out in ["out", "fresh"] {
            let symbols = bald_test_support_elf::elf_harness::readelf_ok(&["-W", "-s"], &t.path(out));
            assert!(!symbols.contains("UNIQUE"), "{mode} {out}: {symbols}");
            let plain = |name: &str| symbols.lines().filter(|l| l.contains(binding) && l.ends_with(name)).count();
            assert_eq!((plain(" u"), plain(" v")), (2, 2), "{mode} {out}: {symbols}");
        }
    }
}

/// `--undefined-glob` keeps each definition it matches in an archive from
/// section garbage collection, one that an edit adds too, and
/// `--gc-keep-exported` every global one.
#[test]
fn definitions_an_edit_adds_are_kept_by_options() {
    for (option, all) in [("--undefined-glob=keep_*", false), ("--gc-keep-exported", true)] {
        keeps_added_definitions(option, all);
    }
}

fn keeps_added_definitions(option: &str, all: bool) {
    let Some(mut t) = TestDir::x86_64() else { return };
    let flags = ["-O1", "-ffunction-sections", "-fasynchronous-unwind-tables"];
    let main = t.obj("main.c", "int g(void); void _start(void){ g(); }", &flags);
    let dir = t.path("");
    let archive = dir.join("edit.a");
    let mut edit = |source: &str| {
        let object = t.obj("edit.c", source, &flags);
        let _ = std::fs::remove_file(&archive);
        std::process::Command::new("ar").arg("rcs").arg(&archive).arg(object).checked_as("archive");
    };
    edit("int g(void){return 1;} int keep_a(void){return 5;}");
    let link = |out: &str, cache: &str| {
        let output = bald_test_support_elf::elf_harness::bald_ld()
            .args(["-flavor", "ld.bfd", "--incremental", "--gc-sections", option])
            .args(["--eh-frame-hdr", "--no-fork", "--stats"])
            .args([main.as_ref(), archive.as_path()])
            .arg("-o")
            .arg(dir.join(out))
            .env("BALD_CACHE", cache)
            .checked_as("glob relink");
        String::from_utf8_lossy(&output.stderr).into_owned()
    };
    let cache = dir.join("cache").display().to_string();
    link("out", &cache);
    link("out", &cache);
    let more =
        "int g(void){return 2;} int keep_a(void){return 6;} int keep_b(void){return 7;} int other(void){return 8;}";
    edit(more);
    let log = link("out", &cache);
    link("fresh", "0");
    for out in ["out", "fresh"] {
        let symbols = bald_test_support_elf::elf_harness::readelf_ok(&["-W", "-s"], &dir.join(out));
        let has = |name: &str| symbols.lines().any(|l| l.ends_with(name));
        assert!(has(" keep_a") && has(" keep_b") && has(" other") == all, "{option} {out}: {symbols}\n{log}");
    }
}

/// A link defines `end` for a reference alone, and LLD `_end` too: an edit
/// that drops the last one takes it out of the names the image exports.
#[test]
fn an_exported_bound_goes_with_its_last_reference() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let flags = ["-O1", "-fPIE"];
    for (flavor, name, goes) in
        [("ld.lld", "_end", true), ("ld.lld", "etext", true), ("ld.bfd", "end", true), ("ld.bfd", "_end", false)]
    {
        let main = t.obj("main.c", "int g(void); void _start(void){ g(); }", &flags);
        let library = t.obj("library.c", "int unused(void){ return 1; }", &["-fPIC"]);
        let dir = t.path(&format!("{flavor}{name}"));
        std::fs::create_dir(&dir).unwrap();
        bald_test_support_elf::elf_harness::bald_ld()
            .args(["-shared", "--no-fork", "-o"])
            .arg(dir.join("libx.so"))
            .arg(library)
            .checked_as("library");
        let mut link = |source: &str, out: &str, cache: &str| {
            let edit = t.obj("edit.c", source, &flags);
            let output = bald_test_support_elf::elf_harness::bald_ld()
                .args(["-flavor", flavor, "-pie", "-E", "--incremental", "--eh-frame-hdr", "--no-fork", "--stats"])
                .args([&main, &edit, &dir.join("libx.so")])
                .arg("-o")
                .arg(dir.join(out))
                .env("BALD_CACHE", cache)
                .checked_as("bound relink");
            String::from_utf8_lossy(&output.stderr).into_owned()
        };
        let cache = dir.join("cache").display().to_string();
        let uses = format!("extern char {name}[]; int w; int g(void){{ return (char *)&w < {name}; }}");
        link(&uses, "out", &cache);
        link(&uses, "out", &cache);
        let edited = "int w; int g(void){ return w + 2; }";
        let log = link(edited, "out", &cache);
        link(edited, "fresh", "0");
        for out in ["out", "fresh"] {
            let symbols = bald_test_support_elf::elf_harness::readelf_ok(&["-W", "--dyn-syms"], &dir.join(out));
            let exported = symbols.lines().any(|l| l.ends_with(&format!(" {name}")));
            assert_eq!(exported, !goes, "{flavor} {name} {out}: {symbols}\n{log}");
        }
    }
}

/// LLD warns of a name in `--keep-unique` or `--symbol-ordering-file` that
/// nothing defines, and fails with `--fatal-warnings`: so does the link after
/// the edit that removes it.
#[test]
fn a_removed_name_the_options_list_is_reported() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let flags = ["-O1", "-ffunction-sections"];
    let main = t.obj("main.c", "int g(void); void _start(void){ g(); }", &flags);
    let order = t.path("order");
    std::fs::write(&order, "f1\nf3\n").unwrap();
    let order = format!("--symbol-ordering-file={}", order.display());
    let calls = t.path("calls");
    std::fs::write(&calls, "g f1 9\ng f3 5\n").unwrap();
    let calls = format!("--call-graph-ordering-file={}", calls.display());
    let (out, cache) = (t.path("out"), t.path("cache"));
    let link = |option: &str, edit: &std::path::Path| {
        bald_test_support_elf::elf_harness::bald_ld()
            .args(["-flavor", "ld.lld", "--incremental", "--icf=all", option, "--fatal-warnings"])
            .args(["--eh-frame-hdr", "--no-fork"])
            .args([main.as_path(), edit])
            .arg("-o")
            .arg(&out)
            .env("BALD_CACHE", &cache)
            .output()
            .unwrap()
    };
    let source = |name: &str| {
        format!(
            "int {name}(void){{return 7;}} int (*volatile p)(void) = {name}; static __attribute__((noinline)) int f3(void){{return *(volatile int *)4;}} int g(void){{ return p() + f3(); }}"
        )
    };
    for (option, message) in [
        ("--keep-unique=f1", "could not find symbol f1 to keep unique"),
        (order.as_str(), "symbol ordering file: no such symbol: f1"),
        (calls.as_str(), "call-graph ordering file: no such symbol: f1"),
    ] {
        for _ in 0..2 {
            let edit = t.obj("edit.c", &source("f1"), &flags);
            assert!(link(option, &edit).status.success());
        }
        let edit = t.obj("edit.c", &source("f2"), &flags);
        let output = link(option, &edit);
        let log = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success() && log.contains(message), "{log}");
    }
}

/// With `--gc-sections`, ld.lld warns of a symbol in an ordering file that
/// is discarded. An edit that drops its last reference discards it.
#[test]
fn a_discarded_name_in_an_ordering_file_is_reported() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let flags = ["-O1", "-ffunction-sections"];
    let listed = t.obj("listed.c", "int f(void){ return 7; } int h(void){ return 9; }", &flags);
    let (order, calls) = (t.path("order"), t.path("calls"));
    std::fs::write(&order, "f\n").unwrap();
    std::fs::write(&calls, "_start f 9\n").unwrap();
    let (out, cache) = (t.path("out"), t.path("cache"));
    let options = [
        format!("--symbol-ordering-file={}", order.display()),
        format!("--call-graph-ordering-file={}", calls.display()),
    ];
    for option in &options {
        let link = |main: &std::path::Path| {
            bald_test_support_elf::elf_harness::bald_ld()
                .args(["-flavor", "ld.lld", "--incremental", "--gc-sections", option, "--fatal-warnings"])
                .args(["--eh-frame-hdr", "--no-fork"])
                .args([main, &listed])
                .arg("-o")
                .arg(&out)
                .env("BALD_CACHE", &cache)
                .output()
                .unwrap()
        };
        let source = |name: &str| format!("int {name}(void); int h(void); void _start(void){{ {name}(); h(); }}");
        for _ in 0..2 {
            let main = t.obj("main.c", &source("f"), &flags);
            assert!(link(&main).status.success());
        }
        let main = t.obj("main.c", &source("h"), &flags);
        let output = link(&main);
        let log = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success() && log.contains("unable to order discarded symbol: f"), "{log}");
    }
}

/// With `-z nodynamic-undefined-weak` the link binds a weak name nothing
/// defines to zero, whatever is loaded later. The relink took libc's own weak
/// imports, such as `__cxa_finalize`, for names it leaves to the loader.
#[test]
fn a_weak_name_bound_to_zero_stays_so_beside_weak_imports_of_libc() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let flags = ["-O1", "-ffunction-sections", "-fPIC", "-fcf-protection=none"];
    let main = "__attribute__((weak)) int e1(void); int g(void); int main(void){ return e1 ? e1() : g(); }";
    let main = t.obj("main.c", main, &flags);
    let later = t.obj("later.c", "int e1(void){ return 1; } int e2(void){ return 2; }", &flags);
    let preload = t.path("later.so");
    driver(&t, "cc").arg("-shared").arg(&later).arg("-o").arg(&preload).checked_as("library loaded later");
    let edit = t.obj("edit.c", "int g(void){ return 7; }", &flags);
    let exe = t.path("out");
    for (source, status) in [
        ("int g(void){ return 7; }", 7),
        ("int g(void){ return 8; } int more(int x){ return x * 3; }", 8),
        ("__attribute__((weak)) int e2(void); int g(void){ return e2 ? e2() : 9; }", 9),
    ] {
        t.obj("edit.c", source, &flags);
        driver(&t, "cc")
            .args(["-pie", "-Wl,--incremental,--no-fork,--eh-frame-hdr,-z,nodynamic-undefined-weak"])
            .args([&main, &edit])
            .arg("-o")
            .arg(&exe)
            .env("BALD_CACHE", t.path("cache"))
            .checked_as("weak binding relink");
        let ran = std::process::Command::new(&exe).env("LD_PRELOAD", &preload).status().unwrap();
        assert_eq!(ran.code(), Some(status));
    }
}

/// `--defsym` replaces an object's own definition of the name. An edit of
/// both that object and one that calls the name bound the call to the object's.
#[test]
fn a_name_that_defsym_defines_stays_replaced_after_edits() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let flags = ["-O1", "-ffunction-sections", "-fPIC", "-fcf-protection=none"];
    let main = t.obj("main.c", "int g(void); int main(void){ return g(); }", &flags);
    let exe = t.path("out");
    for (own, g, status) in [
        ("", "return 1;", 1),
        ("int name(void){ return 9; }", "return name() + 1;", 8),
        ("int more(void){ return 3; } int name(void){ return more() * 5; }", "return name() * 2;", 14),
    ] {
        let other = t.obj("other.c", &format!("int real(void){{ return 7; }} {own}"), &flags);
        let edit = t.obj("edit.c", &format!("int name(void); int g(void){{ {g} }}"), &flags);
        driver(&t, "cc")
            .args(["-pie", "-Wl,--incremental,--no-fork,--eh-frame-hdr,--defsym=name=real"])
            .args([&main, &other, &edit])
            .arg("-o")
            .arg(&exe)
            .env("BALD_CACHE", t.path("cache"))
            .checked_as("replaced definition relink");
        assert_eq!(run(&exe).status.code(), Some(status), "{own} {g}");
    }
}
