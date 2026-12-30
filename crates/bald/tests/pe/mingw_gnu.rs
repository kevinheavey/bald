use bald_test_support_base::bald_executable;
use bald_test_support_base::elf_tools::available;
use bald_test_support_drivers::write_fixture;
use bald_test_support_drivers::{CheckedCommand, command_in, uncached_in};
use bald_test_support_lld::{Flavor, reference_lld_path};
use bald_test_support_pe::pe::gcc_bald_command as gcc_bald;
use bald_test_support_pe::pe::{P, assert_ok, has, mingw_tool, pe_command, run, stderr};
use std::process::Command;

/// An address from a three-column llvm-nm row.
fn symbol_address(symbols: &str, name: &str) -> u64 {
    symbols
        .lines()
        .find_map(|line| {
            let mut words = line.split_whitespace();
            let address = words.next()?;
            let _kind = words.next()?;
            (words.next()? == name && words.next().is_none()).then(|| u64::from_str_radix(address, 16).unwrap())
        })
        .unwrap_or_else(|| panic!("no {name}: {symbols}"))
}

/// Whether `tool` runs, and a PE runner is at hand.
fn have(tool: &str) -> bool {
    if !available(tool) || (cfg!(not(windows)) && !available("wine")) {
        eprintln!("skipping: {tool} and/or a PE runner not installed");
        return false;
    }
    true
}

/// Compile `source` (named `name`) with `compiler` and its `flags` in `t`.
fn compile(t: &P, compiler: &str, name: &str, source: &str, flags: &[&str]) {
    std::fs::write(t.path(name), source).unwrap();
    run(command_in(compiler, t.dir.path()).args(flags).args(["-c", name]));
}

/// The standard output of `image` run in `t`'s own Wine prefix.
fn output(t: &P, image: &str) -> String {
    let out = pe_command(&t.path(image))
        .expect("PE runner")
        .env("WINEPREFIX", t.path("wineprefix"))
        .current_dir(t.dir.path())
        .output()
        .unwrap();
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// GCC marks typeinfo COMDATs SAME_SIZE where clang marks them ANY. Like
/// lld's MinGW mode (and GNU ld, which never compares selections), a
/// GNU-style link merges the two rather than refusing the mix.
#[test]
fn gcc_and_clang_typeinfo_comdats_merge() {
    bald_test_support_host_tools::skip_unless!(have("x86_64-w64-mingw32-g++") && have("clang++"));
    let t = P::new();
    let header = "#include <typeinfo>\n\
        struct Poly { virtual ~Poly() {} virtual int f() { return 1; } };\n\
        inline const char *tn() { return typeid(Poly).name(); }\n";
    compile(
        &t,
        "x86_64-w64-mingw32-g++",
        "a.cpp",
        &format!("{header}const char *ga() {{ Poly p; return tn(); }}\n"),
        &["-O1"],
    );
    compile(
        &t,
        "clang++",
        "b.cpp",
        &format!(
            "{header}#include <stdio.h>\nconst char *ga();\n\
             int main() {{ printf(\"%s %s\\n\", ga(), tn()); return 0; }}\n"
        ),
        &["--target=x86_64-w64-mingw32", "-O1"],
    );
    run(&mut gcc_bald("x86_64-w64-mingw32-g++", t.dir.path(), &["-static", "a.o", "b.o", "-o", "m.exe"]));
    assert_eq!(output(&t, "m.exe"), "4Poly 4Poly\r\n");
}

/// `dlltool -y` delay-import libraries: the header member keeps its
/// descriptor in `.text$2`, its `.idata$5`/`.idata$4` heads must precede the
/// members' entries and the tail's terminators follow them, whatever the
/// order archive extraction found them in.
#[test]
fn dlltool_delay_import_libraries_keep_their_tables_in_order() {
    for arch in ["x86_64", "i686"] {
        let gcc = format!("{arch}-w64-mingw32-gcc");
        let dlltool = mingw_tool(arch, "dlltool");
        if !have(&gcc) || !have(&dlltool) {
            continue;
        }
        let t = P::new();
        compile(&t, &gcc, "d.c", "int dfunc(int x) { return x * 11; }\nint dfunc2(void) { return 5; }\n", &[]);
        run(command_in(&gcc, t.dir.path()).args(["-shared", "d.o", "-o", "d.dll"]));
        std::fs::write(t.path("d.def"), "LIBRARY d.dll\nEXPORTS\n  dfunc\n  dfunc2\n").unwrap();
        run(command_in(&dlltool, t.dir.path()).args(["-d", "d.def", "-y", "libdd.a"]));
        compile(
            &t,
            &gcc,
            "m.c",
            "#include <stdio.h>\nint dfunc(int); int dfunc2(void);\n\
             int main() { printf(\"%d %d\\n\", dfunc(2), dfunc2()); return 0; }\n",
            &[],
        );
        run(&mut gcc_bald(&gcc, t.dir.path(), &["m.o", "-L.", "-ldd", "-o", "m.exe"]));
        assert_eq!(output(&t, "m.exe"), "22 5\r\n", "{arch}");
    }
}

/// windres objects each carry a whole `.rsrc` directory. Several merge
/// into one tree, as GNU ld and lld's MinGW mode merge them, instead of
/// the first directory hiding the rest; conflicting resource contents are
/// lld's error, and lld-link-style links refuse the merge as lld-link does.
#[test]
fn resource_objects_merge_into_one_directory() {
    let gcc = "x86_64-w64-mingw32-gcc";
    let windres = mingw_tool("x86_64", "windres");
    bald_test_support_host_tools::skip_unless!(have(gcc) && have(&windres));
    let t = P::new();
    for (name, text) in [("a", "1 \"one\""), ("b", "33 \"thirty-three\"")] {
        std::fs::write(t.path(&format!("{name}.rc")), format!("STRINGTABLE {{ {text} }}\n")).unwrap();
        run(command_in(&windres, t.dir.path()).args([&format!("{name}.rc"), "-o", &format!("{name}.o")]));
    }
    compile(
        &t,
        gcc,
        "m.c",
        "#include <windows.h>\n#include <stdio.h>\nint main() { char b[64];\n\
         int one = LoadStringA(0, 1, b, 64); printf(\"1:%s \", one ? b : \"-\");\n\
         int other = LoadStringA(0, 33, b, 64); printf(\"33:%s\\n\", other ? b : \"-\");\n\
         return 0; }\n",
        &[],
    );
    run(&mut gcc_bald(gcc, t.dir.path(), &["m.o", "a.o", "b.o", "-o", "m.exe"]));
    assert_eq!(output(&t, "m.exe"), "1:one 33:thirty-three\r\n");
    // Identical repeated input coalesces. Real content conflicts below
    // still receive the strict LLD resource diagnostic.
    gcc_bald(gcc, t.dir.path(), &["m.o", "a.o", "a.o", "-o", "d.exe"]).checked_output();
    assert_eq!(output(&t, "d.exe"), "1:one 33:-\r\n");
    let reference = gcc_bald(gcc, t.dir.path(), &["m.o", "a.o", "a.o", "-o", "reference.exe"]);
    command_in(mingw_tool("x86_64", "ld"), t.dir.path()).args(reference.get_args()).checked_output();
    assert_eq!(output(&t, "reference.exe"), "1:one 33:-\r\n");
    std::fs::write(t.path("conflict.rc"), r#"STRINGTABLE { 1 "different" }"#).unwrap();
    run(command_in(&windres, t.dir.path()).args(["conflict.rc", "-o", "conflict.o"]));
    let conflict = gcc_bald(gcc, t.dir.path(), &["m.o", "a.o", "conflict.o", "-o", "conflict.exe"]);
    for mut command in [Command::new(bald_executable()), Command::new(reference_lld_path(Flavor::LdLld)), {
        let mut command = Command::new(bald_executable());
        command.args(["-flavor", "gnu"]);
        command
    }] {
        let error = command.current_dir(t.dir.path()).args(conflict.get_args()).output().unwrap();
        assert!(!error.status.success(), "LLD must reject conflicting resources");
        assert!(
            String::from_utf8_lossy(&error.stderr).contains(
                "duplicate resource: type STRINGTABLE (ID 6)/name ID 1/language 1033, in a.o and in conflict.o"
            ),
            "{error:?}"
        );
    }
    let error = command_in(bald_executable(), t.dir.path())
        .args(["/entry:main", "/subsystem:console", "/out:l.exe", "a.o", "b.o"])
        .output()
        .unwrap();
    assert!(
        String::from_utf8_lossy(&error.stderr)
            .contains("b.o: more than one resource obj file not allowed, already got a.o"),
        "{error:?}"
    );
}

/// `-u`, `--wrap` and `--defsym` in a MinGW link, as GNU ld takes them:
/// `-u` pulls the archive member defining a name (and names nothing
/// defines are no error), `--wrap` sends undefined references to
/// `__wrap_` and `__real_` ones to the archive's definition, and
/// `--defsym` defines an alias and an absolute symbol.
#[test]
fn undefined_wrap_and_defsym_options_apply_to_pe() {
    for arch in ["x86_64", "i686"] {
        let gcc = format!("{arch}-w64-mingw32-gcc");
        let ar = mingw_tool(arch, "ar");
        if !have(&gcc) || !have(&ar) {
            continue;
        }
        let c = if arch == "i686" { "_" } else { "" };
        let t = P::new();
        compile(
            &t,
            &gcc,
            "member.c",
            "#include <stdio.h>\n\
             __attribute__((constructor)) static void c(void) { puts(\"member\"); }\n\
             int member_fn(void) { return 1; }\nint foo(void) { return 1; }\n",
            &[],
        );
        run(command_in(&ar, t.dir.path()).args(["rc", "libm.a", "member.o"]));
        compile(
            &t,
            &gcc,
            "m.c",
            "#include <stdio.h>\nint __real_foo(void);\n\
             int __wrap_foo(void) { return 100 + __real_foo(); }\nint foo(void);\n\
             int ten(void) { return 10; }\nextern int alias_fn(void); extern char abs_sym[];\n\
             int main() { printf(\"%d %d %#x\\n\", foo(), alias_fn(), (unsigned)(size_t)abs_sym);\n\
             return 0; }\n",
            &[],
        );
        let alias = format!("-Wl,--defsym,{c}alias_fn={c}ten");
        let absolute = format!("-Wl,--defsym,{c}abs_sym=0x1234");
        run(&mut gcc_bald(
            &gcc,
            t.dir.path(),
            &["m.o", "-L.", "-lm", "-Wl,--wrap,foo", &alias, &absolute, "-Wl,-u,unknown_name", "-o", "m.exe"],
        ));
        assert_eq!(output(&t, "m.exe"), "member\r\n101 10 0x1234\r\n", "{arch}");
        // Without `-u` nothing pulls the member, and its constructor stays out.
        compile(&t, &gcc, "e.c", "int main() { return 0; }\n", &[]);
        let member_fn = format!("-Wl,-u,{c}member_fn");
        for (args, expected) in [(vec!["e.o", "-L.", "-lm"], ""), (vec!["e.o", "-L.", &member_fn, "-lm"], "member\r\n")]
        {
            run(&mut gcc_bald(&gcc, t.dir.path(), &[args.as_slice(), &["-o", "e.exe"]].concat()));
            assert_eq!(output(&t, "e.exe"), expected, "{arch}");
        }
        let error = gcc_bald(&gcc, t.dir.path(), &["e.o", "-Wl,--defsym,x=main+1", "-o", "x.exe"]).output().unwrap();
        assert!(!error.status.success(), "PE --defsym must reject arithmetic expressions");
        assert!(
            String::from_utf8_lossy(&error.stderr).contains("--defsym takes only numeric assignments or a symbol name"),
            "{error:?}"
        );
    }
}

/// `--export-all-symbols` and `--output-def` on an executable, as GNU ld
/// and lld's MinGW driver take them: the image exports its own symbols
/// (the CRT's excluded) for plugins to find, and the definition file lists
/// them without a LIBRARY line.
#[test]
fn executables_export_all_symbols() {
    let gcc = "x86_64-w64-mingw32-gcc";
    let Some(t) = have(gcc).then(P::new) else { return };
    compile(
        &t,
        gcc,
        "m.c",
        "#include <stdio.h>\n#include <windows.h>\nint plugin_api(void) { return 7; }\n\
         int main() { printf(\"%d\\n\", GetProcAddress(GetModuleHandleA(0), \"plugin_api\") != 0);\n\
         return 0; }\n",
        &[],
    );
    run(&mut gcc_bald(gcc, t.dir.path(), &["m.o", "-Wl,--export-all-symbols,--output-def,m.def", "-o", "m.exe"]));
    assert_eq!(output(&t, "m.exe"), "1\r\n");
    assert_eq!(std::fs::read_to_string(t.path("m.def")).unwrap(), "EXPORTS\n    main @1\n    plugin_api @2\n");
}

/// A GCC `-flto` object holds only GIMPLE, which bald cannot compile for
/// PE: it is reported as such rather than read as an empty object (and the
/// link failing on an undefined entry). Fat LTO objects link from their
/// machine code. On i386 the slim marker is `___gnu_lto_slim`.
#[test]
fn gcc_lto_objects_are_reported() {
    for gcc in ["x86_64-w64-mingw32-gcc", "i686-w64-mingw32-gcc"] {
        if !have(gcc) {
            continue;
        }
        let t = P::new();
        let source = "#include <stdio.h>\nint main() { puts(\"lto\"); return 0; }\n";
        compile(&t, gcc, "m.c", source, &["-flto"]);
        let error = gcc_bald(gcc, t.dir.path(), &["m.o", "-o", "m.exe"]).output().unwrap();
        assert!(
            String::from_utf8_lossy(&error.stderr)
                .contains("m.o: GCC LTO (-flto) input, but no linker plugin is available for PE"),
            "{gcc}: {error:?}"
        );
        compile(&t, gcc, "m.c", source, &["-flto", "-ffat-lto-objects"]);
        run(&mut gcc_bald(gcc, t.dir.path(), &["m.o", "-o", "m.exe"]));
        assert_eq!(output(&t, "m.exe"), "lto\r\n");
    }
}

/// GNU ld counts a weak external, reference or definition, as no definition
/// when it searches archives: a strong reference elsewhere still pulls the
/// member that defines the name, and the member's definition wins. (Only
/// lld-link lets the weak alias keep the member out.)
#[test]
fn weak_externals_do_not_keep_archive_members_out() {
    let (gcc, ar) = ("x86_64-w64-mingw32-gcc", mingw_tool("x86_64", "ar"));
    bald_test_support_host_tools::skip_unless!(have(gcc) && have(&ar));
    let t = P::new();
    compile(&t, gcc, "mem.c", "int chosen(void) { return 7; }\n", &[]);
    run(command_in(&ar, t.dir.path()).args(["rc", "libchosen.a", "mem.o"]));
    compile(
        &t,
        gcc,
        "main.c",
        "#include <stdio.h>\nint chosen(void); int w(void);\n\
         int main() { printf(\"%d %d\\n\", chosen(), w()); return 0; }\n",
        &[],
    );
    compile(
        &t,
        gcc,
        "wref.c",
        "extern int chosen(void) __attribute__((weak));\n\
         int w(void) { return chosen ? chosen() : 1; }\n",
        &[],
    );
    compile(
        &t,
        gcc,
        "wdef.c",
        "__attribute__((weak)) int chosen(void) { return 1; }\n\
         int w(void) { return chosen(); }\n",
        &[],
    );
    for weak in ["wref.o", "wdef.o"] {
        let args = ["main.o", weak, "-L.", "-lchosen", "-o", "gnu.exe"];
        run(command_in(gcc, t.dir.path()).args(args));
        let gnu = output(&t, "gnu.exe");
        assert_eq!(gnu, "7 7\r\n", "GNU ld with {weak}");
        let args = ["main.o", weak, "-L.", "-lchosen", "-o", "bald.exe"];
        run(&mut gcc_bald(gcc, t.dir.path(), &args));
        assert_eq!(output(&t, "bald.exe"), gnu, "{weak}");
    }
}

/// An optional reference does not make another object's strong one optional:
/// GNU ld reports the name that nothing defines, in either input order.
#[test]
fn optional_references_do_not_satisfy_strong_ones() {
    for triple in ["x86_64-w64-mingw32", "i686-w64-mingw32"] {
        let gcc = &format!("{triple}-gcc");
        if !have(gcc) {
            eprintln!("skipping: {gcc} not installed");
            continue;
        }
        let t = P::new();
        let main = "__attribute__((weak)) int gone(int); int other(void);\n\
                    int main(void) { return (gone ? gone(1) : 40) + other(); }\n";
        compile(&t, gcc, "main.c", main, &[]);
        compile(&t, gcc, "call.c", "int gone(int); int other(void) { return gone(1); }\n", &[]);
        let table = "int gone(int); int (*table[])(int) = { gone }; int other(void) { return table[0](1); }\n";
        compile(&t, gcc, "table.c", table, &[]);
        compile(&t, gcc, "none.c", "int other(void) { return 2; }\n", &[]);
        for strong in ["call.o", "table.o"] {
            for objects in [["main.o", strong], [strong, "main.o"]] {
                let args = [objects[0], objects[1], "-o", "missing.exe"];
                let gnu = command_in(gcc, t.dir.path()).args(args).output().unwrap();
                assert!(!gnu.status.success() && stderr(&gnu).contains("undefined reference to `gone'"), "{gnu:?}");
                let bald = gcc_bald(gcc, t.dir.path(), &args).output().unwrap();
                assert!(!bald.status.success(), "{triple} {objects:?}: bald calls a null `gone`");
                let error = stderr(&bald);
                assert!(error.contains("undefined symbol `") && error.contains("gone`"), "{objects:?}: {error}");
            }
        }
        run(&mut gcc_bald(gcc, t.dir.path(), &["main.o", "none.o", "-o", "optional.exe"]));
        // Nor does a relink after an edit that adds the first strong one.
        for strong in ["call.o", "table.o"] {
            for (object, links) in [("none.o", true), (strong, false), ("none.o", true)] {
                std::fs::copy(t.path(object), t.path("edited.o")).unwrap();
                let args = ["main.o", "edited.o", "-Wl,--no-fork,--incremental", "-o", "edited.exe"];
                let bald = gcc_bald(gcc, t.dir.path(), &args).output().unwrap();
                assert_eq!(bald.status.success(), links, "{triple} {object}: {}", stderr(&bald));
            }
        }
    }
}

/// A member that defines a name weakly does not end GNU ld's search either:
/// a later member's strong definition is loaded too, and wins.
#[test]
fn members_with_weak_definitions_do_not_end_the_archive_search() {
    let gcc = "x86_64-w64-mingw32-gcc";
    bald_test_support_host_tools::skip_unless!(have(gcc) && have("clang") && available("llvm-ar"));
    let t = P::new();
    let object = |name: &str, source: &str| compile(&t, "clang", name, source, &["--target=x86_64-w64-mingw32"]);
    // Clang names the fallback after a strong symbol of the file.
    let weak = |value: u32| {
        format!("int own{value}(void) {{ return 0; }}\n__attribute__((weak)) int chosen(void) {{ return {value}; }}\n")
    };
    object("main.c", "#include <stdio.h>\nint chosen(void);\nint main() { printf(\"%d\\n\", chosen()); return 0; }\n");
    object("w1.c", &weak(1));
    object("w2.c", &weak(2));
    object("strong.c", "int chosen(void) { return 7; }\n");
    for (name, members) in [
        ("libweak.a", &["w1.o"][..]),
        ("libboth.a", &["w1.o", "strong.o"]),
        ("libthree.a", &["w1.o", "w2.o", "strong.o"]),
        ("libstrong.a", &["strong.o"]),
    ] {
        // LLVM's other index for COFF objects names one member for each symbol,
        // which hides the strong definition from GNU ld too.
        run(command_in("llvm-ar", t.dir.path()).args(["--format=gnu", "rcs", name]).args(members));
    }
    for libraries in [
        &["-lboth"][..],
        &["-lthree"],
        &["-lweak", "-lstrong"],
        &["-Wl,--start-group", "-lstrong", "-lweak", "-Wl,--end-group"],
        &["w2.o", "-lboth"],
    ] {
        let args = |out| [&["main.o", "-L.", "-o", out], libraries].concat();
        run(command_in(gcc, t.dir.path()).args(args("gnu.exe")));
        assert_eq!(output(&t, "gnu.exe"), "7\r\n", "GNU ld with {libraries:?}");
        run(&mut gcc_bald(gcc, t.dir.path(), &args("bald.exe")));
        assert_eq!(output(&t, "bald.exe"), "7\r\n", "{libraries:?}");
    }
}

/// So GNU ld also reads the archive again from the front for a name that the
/// members behind the one that asks only define weakly.
#[test]
fn a_weak_definition_behind_the_member_that_asks_leads_back_to_the_front() {
    let (gcc, ar) = ("x86_64-w64-mingw32-gcc", mingw_tool("x86_64", "ar"));
    bald_test_support_host_tools::skip_unless!(have(gcc) && have("clang") && have(&ar));
    let t = P::new();
    let object = |name: &str, source: &str| compile(&t, "clang", name, source, &["--target=x86_64-w64-mingw32"]);
    object("main.c", "#include <stdio.h>\nint ask(void);\nint main() { printf(\"%d\\n\", ask()); return 0; }\n");
    object("ask.c", "int chosen(void); int ask(void) { return 10 * chosen(); }\n");
    for value in 1..=2 {
        let weak = "__attribute__((weak)) int chosen(void)";
        object(
            &format!("w{value}.c"),
            &format!("int own{value}(void) {{ return 0; }}\n{weak} {{ return {value}; }}\n"),
        );
    }
    object("strong.c", "int chosen(void) { return 7; }\n");
    for (name, members) in
        [("libfront.a", &["strong.o", "ask.o", "w1.o"][..]), ("libmixed.a", &["w1.o", "strong.o", "ask.o", "w2.o"])]
    {
        run(command_in(&ar, t.dir.path()).args(["rcs", name]).args(members));
        let library = format!("-l{}", &name[3..name.len() - 2]);
        let args = |out| ["main.o", "-L.", &library, "-o", out].map(str::to_owned);
        run(command_in(gcc, t.dir.path()).args(args("gnu.exe")));
        assert_eq!(output(&t, "gnu.exe"), "70\r\n", "GNU ld with {name}");
        let args = args("bald.exe");
        run(&mut gcc_bald(gcc, t.dir.path(), &args.each_ref().map(String::as_str)));
        assert_eq!(output(&t, "bald.exe"), "70\r\n", "{name}");
    }
}

/// GNU ld reads an archive from front to back, and again while members ask
/// for more. So of several members with a name, it loads the next one after
/// the member that asks, or the first one for an object. `libstdc++.a` has
/// hundreds of such names.
#[test]
fn a_member_takes_the_next_definition_in_its_archive() {
    let (gcc, ar) = ("x86_64-w64-mingw32-gcc", mingw_tool("x86_64", "ar"));
    bald_test_support_host_tools::skip_unless!(have(gcc) && have(&ar));
    let t = P::new();
    let object = |name: &str, source: &str| compile(&t, gcc, name, source, &[]);
    for value in 1..=3 {
        object(&format!("chosen{value}.c"), &format!("int chosen(void) {{ return {value}; }}\n"));
    }
    object("ask.c", "int chosen(void); int ask(void) { return 10 * chosen(); }\n");
    let main = |calls: &str| {
        format!(
            "#include <stdio.h>\nint ask(void); int chosen(void);\n\
             int main() {{ printf(\"%d\\n\", {calls}); return 0; }}\n"
        )
    };
    object("member.c", &main("ask()"));
    object("object.c", &main("ask() + chosen()"));
    for (name, members) in [
        ("libnext.a", &["chosen1.o", "ask.o", "chosen2.o", "chosen3.o"][..]),
        ("libback.a", &["chosen1.o", "chosen2.o", "ask.o"]),
    ] {
        run(command_in(&ar, t.dir.path()).args(["rcs", name]).args(members));
    }
    for (inputs, expected) in [
        (&["member.o", "-lnext"][..], "20\r\n"),
        (&["object.o", "-lnext"], "11\r\n"),
        (&["member.o", "-lback"], "10\r\n"),
        (&["member.o", "-Wl,--start-group", "-lnext", "-lback", "-Wl,--end-group"], "20\r\n"),
        (&["member.o", "-lnext", "-lnext"], "20\r\n"),
    ] {
        let args = |out| [&["-L.", "-o", out], inputs].concat();
        run(command_in(gcc, t.dir.path()).args(args("gnu.exe")));
        assert_eq!(output(&t, "gnu.exe"), expected, "GNU ld with {inputs:?}");
        run(&mut gcc_bald(gcc, t.dir.path(), &args("bald.exe")));
        assert_eq!(output(&t, "bald.exe"), expected, "{inputs:?}");
    }
    // Relinks too, though each edit only changes which names an object asks for.
    for (object, expected) in [("member.o", "20\r\n"), ("object.o", "11\r\n"), ("member.o", "20\r\n")] {
        std::fs::copy(t.path(object), t.path("edited.o")).unwrap();
        run(&mut gcc_bald(
            gcc,
            t.dir.path(),
            &["edited.o", "-L.", "-lnext", "-Wl,--no-fork,--incremental", "-o", "edited.exe"],
        ));
        assert_eq!(output(&t, "edited.exe"), expected, "relinked with {object}");
    }
}

/// A library member can define a name before an object further on in the
/// command line does. The name is then settled when the next library is read.
#[test]
fn a_member_settles_a_name_that_a_later_object_defines() {
    let (gcc, ar) = ("x86_64-w64-mingw32-gcc", mingw_tool("x86_64", "ar"));
    bald_test_support_host_tools::skip_unless!(have(gcc) && have(&ar));
    let t = P::new();
    for (name, source) in [
        ("main.c", "#include <stdio.h>\nint f(void); int two(void);\nint main() { printf(\"%d\\n\", f() + two()); }\n"),
        ("first.c", "int f(void) { return 1; }\nint x(void) { return 1; }\n"),
        ("two.c", "int x(void); int two(void) { return 2 * x(); }\n"),
        (
            "side.c",
            "#include <stdio.h>\n__attribute__((constructor)) static void run(void) { puts(\"side\"); }\nint x(void) { return 5; }\n",
        ),
        ("last.c", "int x(void) { return 9; }\n"),
    ] {
        compile(&t, gcc, name, source, &[]);
    }
    for (name, member) in [("libfirst.a", "first.o"), ("libside.a", "side.o")] {
        run(command_in(&ar, t.dir.path()).args(["rcs", name, member]));
    }
    let args =
        |out| ["main.o", "-L.", "-lfirst", "two.o", "-lside", "last.o", "-Wl,--allow-multiple-definition", "-o", out];
    run(command_in(gcc, t.dir.path()).args(args("gnu.exe")));
    assert_eq!(output(&t, "gnu.exe"), "3\r\n", "GNU ld");
    run(&mut gcc_bald(gcc, t.dir.path(), &args("bald.exe")));
    assert_eq!(output(&t, "bald.exe"), "3\r\n");
}

/// GNU ld walks an archive's index when it reaches the archive and loads
/// each still-undefined name's member in index order, so that member's
/// `selectany` copy wins whatever order `main` references the names in.
#[test]
fn archive_members_load_in_index_order() {
    let (gcc, ar) = ("x86_64-w64-mingw32-gcc", mingw_tool("x86_64", "ar"));
    bald_test_support_host_tools::skip_unless!(have(gcc) && have(&ar));
    let t = P::new();
    for (name, value, function) in [("ga.c", 111, "fa"), ("gb.c", 222, "fb")] {
        let source = format!(
            "__declspec(selectany) int shared_val = {value};\n\
             int {function}(void) {{ return shared_val; }}\n"
        );
        compile(&t, gcc, name, &source, &[]);
    }
    compile(
        &t,
        gcc,
        "main.c",
        "#include <stdio.h>\nint fb(void); int fa(void); extern int shared_val;\n\
         int main() { printf(\"%d %d %d\\n\", fb(), fa(), shared_val); return 0; }\n",
        &[],
    );
    run(command_in(&ar, t.dir.path()).args(["rc", "libsel.a", "ga.o", "gb.o"]));
    let args = ["main.o", "-L.", "-lsel", "-o", "gnu.exe"];
    run(command_in(gcc, t.dir.path()).args(args));
    let gnu = output(&t, "gnu.exe");
    assert_eq!(gnu, "111 111 111\r\n", "GNU ld");
    let args = ["main.o", "-L.", "-lsel", "-o", "bald.exe"];
    run(&mut gcc_bald(gcc, t.dir.path(), &args));
    assert_eq!(output(&t, "bald.exe"), gnu);
}

/// The exit code of `image` run in `t`'s own Wine prefix.
fn exit_code(t: &P, image: &str) -> Option<i32> {
    let out = pe_command(&t.path(image))
        .expect("PE runner")
        .env("WINEPREFIX", t.path("wineprefix"))
        .env("WINEDEBUG", "-all")
        .current_dir(t.dir.path())
        .output()
        .unwrap();
    out.status.code()
}

/// `strip --strip-unneeded` removes the symbols of `.pdata$F`, so that nothing names its group. Debian's `libstdc++.a` is like that.
/// GNU ld keeps the unwind row of `F`. LLD drops it, and an exception through `F` ends the program. Bald keeps it under every name.
#[test]
fn exceptions_pass_functions_whose_unwind_group_has_no_symbol() {
    let gxx = "x86_64-w64-mingw32-g++";
    bald_test_support_host_tools::skip_unless!(have(gxx) && has("x86_64-w64-mingw32-strip"));
    let t = P::new();
    let library = "template <class F> __attribute__((noinline)) int through(F f) { return f() + 1; }\n\
                   int call(int (*f)()) { return through(f); }\n";
    compile(&t, gxx, "lib.cpp", library, &["-O1"]);
    run(command_in("x86_64-w64-mingw32-strip", t.dir.path()).args(["--strip-unneeded", "lib.o"]));
    let main = "int call(int (*f)());\nstatic int thrower() { throw 7; }\n\
                int main() { try { return call(thrower); } catch (int n) { return n; } }\n";
    compile(&t, gxx, "main.cpp", main, &["-O1"]);
    for (index, (name, options)) in
        [("ld", &[][..]), ("ld", &["--gc-sections"]), ("ld.lld", &[]), ("ld.lld", &["--gc-sections"])]
            .into_iter()
            .enumerate()
    {
        let image = format!("m{index}.exe");
        let mut command = gcc_bald(gxx, t.dir.path(), &["-static", "main.o", "lib.o", "-o", &image]);
        #[cfg(unix)]
        std::os::unix::process::CommandExt::arg0(&mut command, name);
        run(command.args(options));
        assert_eq!(exit_code(&t, &image), Some(7), "{name} {options:?}");
    }
}

/// Without `-e`, GNU ld enters a DLL at `DllMainCRTStartup`
/// (`_DllMainCRTStartup@12` on x86) and an executable at the startup its
/// subsystem names, never the wide one a `wmain` or `wWinMain` suggests
/// (mingw's startup code calls those itself). Each run here exits with
/// the value of the startup that ran; the DLL's sets what its export
/// returns.
#[test]
fn default_entries_are_gnu_lds() {
    for (arch, emulation) in [("x86_64", "i386pep"), ("i686", "i386pe")] {
        let gcc = format!("{arch}-w64-mingw32-gcc");
        let ld = format!("{arch}-w64-mingw32-ld");
        if !have(&gcc) || !have(&ld) {
            return;
        }
        let t = P::new();
        compile(
            &t,
            &gcc,
            "dll.c",
            "static int flag;\n__declspec(dllexport) int get_flag(void) { return flag; }\n\
             int __stdcall DllMainCRTStartup(void *h, unsigned why, void *r)\n\
             { if (why == 1) flag = 42; return 1; }\n",
            &["-O1"],
        );
        compile(
            &t,
            &gcc,
            "exe.c",
            "__declspec(dllimport) int get_flag(void);\n\
             int mainCRTStartup(void) { return get_flag(); }\n",
            &["-O1"],
        );
        compile(
            &t,
            &gcc,
            "wide.c",
            "int wmain(void) { return 3; } int wWinMain(void) { return 4; }\n\
             int mainCRTStartup(void) { return 5; } int wmainCRTStartup(void) { return 6; }\n\
             int WinMainCRTStartup(void) { return 7; } int wWinMainCRTStartup(void) { return 8; }\n",
            &["-O1"],
        );
        let link = |linker: &str, args: &[&str]| {
            let mut command = if linker == "bald" {
                let mut command = Command::new(bald_executable());
                command.args(["-m", emulation]);
                command
            } else {
                Command::new(&ld)
            };
            run(command.current_dir(t.dir.path()).args(args));
        };
        for linker in ["bald", ld.as_str()] {
            let dll = format!("{linker}-f.dll");
            let lib = format!("{linker}-f.lib");
            link(linker, &["--shared", "-o", &dll, "--out-implib", &lib, "dll.o"]);
            let exe = format!("{linker}-dll.exe");
            link(linker, &["-o", &exe, "exe.o", &lib]);
            assert_eq!(exit_code(&t, &exe), Some(42), "{arch} {linker} DLL entry");
            for subsystem in ["console", "windows"] {
                let exe = format!("{linker}-{subsystem}.exe");
                link(linker, &["--subsystem", subsystem, "-o", &exe, "wide.o"]);
            }
        }
        for subsystem in ["console", "windows"] {
            let gnu = exit_code(&t, &format!("{ld}-{subsystem}.exe"));
            let bald = exit_code(&t, &format!("bald-{subsystem}.exe"));
            assert_eq!(bald, gnu, "{arch} {subsystem}");
        }
    }
}

/// ld.lld's MinGW driver options, which clang passes (`-mguard=cf` is
/// `--guard-cf`) and llvm-mingw users write: `--delayload=` delay-loads a
/// DLL, `--guard-cf`, `--dependent-load-flag=`, `--functionpadmin` and
/// `--Xlink=` (an lld-link option) are lld-link's.
#[test]
fn ld_lld_mingw_options_apply() {
    let gcc = "x86_64-w64-mingw32-gcc";
    bald_test_support_host_tools::skip_unless!(have(gcc) && has("llvm-dlltool"));
    let t = P::new();
    // A DLL of ours, delay-loaded through mingwex's __delayLoadHelper2. As
    // in lld, only short import members (llvm-dlltool's, not GNU ld's) can
    // be delay-loaded.
    compile(&t, gcc, "d.c", "int dfunc(int x) { return x * 11; }\n", &[]);
    run(command_in(gcc, t.dir.path()).args(["-shared", "d.o", "-o", "d.dll"]));
    std::fs::write(t.path("d.def"), "LIBRARY d.dll\nEXPORTS\n  dfunc\n").unwrap();
    run(command_in("llvm-dlltool", t.dir.path()).args(["-m", "i386:x86-64", "-d", "d.def", "-l", "libd.dll.a"]));
    compile(
        &t,
        gcc,
        "m.c",
        "#include <stdio.h>\nint dfunc(int);\n\
         int main() { printf(\"%d\\n\", dfunc(2)); return 0; }\n",
        &[],
    );
    let link = |image: &str, options: &[&str]| {
        let mut command = gcc_bald(gcc, t.dir.path(), &["m.o", "-L.", "-ld", "-o", image]);
        let output = command.args(options).output().unwrap();
        assert!(output.status.success(), "{options:?}: {}", String::from_utf8_lossy(&output.stderr));
        String::from_utf8_lossy(&output.stderr).into_owned()
    };
    for (image, options) in [
        ("d1.exe", &["--delayload=d.dll"][..]),
        ("d2.exe", &["-delayload", "d.dll"]),
        ("d3.exe", &["--Xlink=-delayload:d.dll"]),
    ] {
        link(image, options);
        let imports = run(Command::new("llvm-readobj").arg("--coff-imports").arg(t.path(image)));
        assert!(imports.contains("DelayImport {"), "{options:?}: {imports}");
        let o = pe_command(&t.path(image))
            .unwrap()
            .env("WINEPREFIX", t.path("wineprefix"))
            .current_dir(t.dir.path())
            .output()
            .unwrap();
        eprintln!("DEBUG {:?} {}", o.status, String::from_utf8_lossy(&o.stderr));
        assert_eq!(output(&t, image), "22\r\n", "{options:?}");
    }
    // Without a load configuration, lld-link warns for each as it applies.
    // Newer mingw-w64 runtimes (MSYS2's) define one in libmingwex.
    let guard = "Control Flow Guard is enabled but '_load_config_used' is missing";
    let mingwex = run(Command::new(gcc).arg("-print-file-name=libmingwex.a"));
    let has_load_config = has("llvm-nm")
        && run(Command::new("llvm-nm").arg("--defined-only").arg(mingwex.trim()))
            .lines()
            .any(|line| line.ends_with(" _load_config_used"));
    assert_eq!(link("g1.exe", &["--guard-cf"]).contains(guard), !has_load_config);
    assert_eq!(link("g2.exe", &["--no-guard-longjmp", "--guard-cf"]).contains(guard), !has_load_config);
    assert!(!link("g3.exe", &["--guard-cf", "--no-guard-cf"]).contains(guard));
    assert!(
        link("g4.exe", &["--guard-longjmp"])
            .contains("parameter --guard-longjmp only takes effect when used with --guard-cf")
    );
    // Also a warning only without a load configuration to carry it.
    assert_eq!(
        link("l.exe", &["--dependent-load-flag=0x800"]).contains("/dependentloadflag will have no effect"),
        !has_load_config
    );
    // GCC functions remain in place, but LLD 23 pads the import thunk.
    // Compare that movement with the reference, and check each actual call.
    let layout = |image: &str| {
        let symbols = run(Command::new("llvm-nm").arg(t.path(image)));
        let address = |name| symbol_address(&symbols, name);
        (address("main"), address("dfunc"), address("__imp_dfunc"))
    };
    let mut actual = Vec::new();
    let mut expected = Vec::new();
    for (index, options) in
        [&[][..], &["--functionpadmin"], &["--functionpadmin=16", "--Xlink=/functionpadmin:5"]].into_iter().enumerate()
    {
        let image = format!("p{index}.exe");
        link(&image, options);
        assert_eq!(output(&t, &image), "22\r\n", "{options:?}");
        actual.push(layout(&image));
        let image = format!("reference-p{index}.exe");
        let source = gcc_bald(gcc, t.dir.path(), &["m.o", "-L.", "-ld", "-o", &image]);
        command_in(reference_lld_path(Flavor::LdLld), t.dir.path())
            .args(source.get_args())
            .args(options)
            .checked_output();
        expected.push(layout(&image));
    }
    for index in [1, 2] {
        assert_eq!(actual[index].0, actual[0].0, "GCC main moved");
        assert_eq!(actual[index].2, actual[0].2, "import slot moved");
        assert_eq!(expected[index].0, expected[0].0, "reference main moved");
        assert_eq!(expected[index].2, expected[0].2, "reference import slot moved");
        assert_eq!(actual[index].1 - actual[0].1, expected[index].1 - expected[0].1, "import thunk padding");
    }
}

/// GNU ld's `--enable-long-section-names` (its default for images) and
/// `--disable-long-section-names`, which leaves each section header the
/// first 8 bytes of its name and writes no long one; and
/// `--warn-duplicate-exports`, which says which exports merged.
#[test]
fn gnu_long_section_names_and_duplicate_export_warnings() {
    let gcc = "x86_64-w64-mingw32-gcc";
    let ld = "x86_64-w64-mingw32-ld";
    bald_test_support_host_tools::skip_unless!(
        has(gcc) && has(ld) && has(&mingw_tool("x86_64", "objdump")),
        "skipping: MinGW binutils unavailable"
    );
    let t = P::new();
    compile(
        &t,
        gcc,
        "s.c",
        "__attribute__((section(\".mylongsection\"))) int v = 1;\n\
         int mainCRTStartup(void){ return v; }\nint foo(void){ return 2; }\n",
        &["-g"],
    );
    let names = |linker: &str, image: &str, option: &[&str]| {
        let mut command = Command::new(linker);
        if linker != ld {
            command.arg("--no-fork");
        }
        run(command
            .current_dir(t.dir.path())
            .args(["-m", "i386pep", "-e", "mainCRTStartup", "-o", image, "s.o"])
            .args(option));
        let headers = run(Command::new(mingw_tool("x86_64", "objdump")).arg("-h").arg(t.path(image)));
        let mut names: Vec<String> = headers
            .lines()
            .filter_map(|line| line.split_whitespace().nth(1))
            // GNU ld also keeps an empty `.idata`.
            .filter(|name| name.starts_with('.') && *name != ".idata")
            .map(str::to_owned)
            .collect();
        names.sort();
        names
    };
    let bald = bald_executable().to_str().unwrap().to_owned();
    for option in [&[][..], &["--enable-long-section-names"], &["--disable-long-section-names"]] {
        assert_eq!(names(&bald, "b.exe", option), names(ld, "l.exe", option), "{option:?}");
    }
    assert!(names(&bald, "b.exe", &["--disable-long-section-names"]).contains(&".mylongs".into()));
    // Duplicates merge either way; only the warning is new.
    std::fs::write(t.path("dup.def"), "EXPORTS\n foo\n foo @3\n").unwrap();
    std::fs::write(t.path("ord.def"), "EXPORTS\n foo @3\n foo @4\n").unwrap();
    for (definition, warning) in
        [("dup.def", "duplicate EXPORT: foo"), ("ord.def", "duplicate EXPORT with ordinals: foo (3 vs 4)")]
    {
        for linker in [bald.as_str(), ld] {
            let mut command = Command::new(linker);
            let output = command
                .current_dir(t.dir.path())
                .args(["-m", "i386pep", "--shared", "-o", "d.dll", "s.o", definition])
                .output()
                .unwrap();
            assert!(output.status.success(), "{linker} {definition}");
            assert!(!String::from_utf8_lossy(&output.stderr).contains(warning));
            let output = command.arg("--warn-duplicate-exports").output().unwrap();
            // Two explicit ordinals fail the link then.
            assert_eq!(output.status.success(), definition == "dup.def", "{linker} {definition}");
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(stderr.contains(warning), "{linker} {definition}: {stderr}");
        }
    }
}

/// Default naming flags change nothing. AMD64 also supports GNU's leading
/// underscore naming; the opposite i386 convention remains unsupported.
#[test]
fn leading_underscore_options_match_the_default_or_are_refused() {
    let gcc = "x86_64-w64-mingw32-gcc";
    bald_test_support_host_tools::skip_unless!(
        has(gcc) && has("i686-w64-mingw32-gcc"),
        "skipping: MinGW gcc unavailable"
    );
    let t = P::new();
    let source = "int mainCRTStartup(void){ return 42; }\n";
    compile(&t, gcc, "x.c", source, &["-o", "x.o"]);
    compile(&t, "i686-w64-mingw32-gcc", "i.c", source, &["-o", "i.o"]);
    for (emulation, object, entry, same, other) in [
        ("i386pep", "x.o", "mainCRTStartup", "--no-leading-underscore", "--leading-underscore"),
        ("i386pe", "i.o", "_mainCRTStartup", "--leading-underscore", "--no-leading-underscore"),
    ] {
        let link = |image: &str, option: &[&str]| {
            command_in(bald_executable(), t.dir.path())
                .args(["--no-fork", "-m", emulation, "-e", entry, "-o", image, object])
                .args(option)
                .output()
                .unwrap()
        };
        assert!(link("a.exe", &[]).status.success());
        assert!(link("b.exe", &[same]).status.success());
        assert_eq!(
            std::fs::read(t.path("a.exe")).unwrap(),
            std::fs::read(t.path("b.exe")).unwrap(),
            "{emulation} {same}"
        );
        let changed = link("c.exe", &[other]);
        if emulation == "i386pe" {
            assert!(!changed.status.success());
            assert!(String::from_utf8_lossy(&changed.stderr).contains("is not supported"));
        } else {
            assert_ok(&changed);
            command_in("x86_64-w64-mingw32-ld", t.dir.path())
                .args(["-m", emulation, "-e", entry, "-o", "reference.exe", object, other])
                .checked_output();
            let text = |image| bald_test_support_pe::pe::pe_section_bytes(&t.path(image), b".text");
            assert_eq!(text("a.exe"), text("c.exe"), "naming does not rewrite the input function");
        }
    }
}

/// GNU ld's `--exclude-modules-for-implib`: the named objects (loose, or an
/// archive member by its own name) export nothing automatically and travel
/// whole in the import library, where a client finds their code; and
/// `--use-nul-prefixed-import-tables`, which only shapes GNU ld's
/// long-format members, changes nothing in Bald's short ones.
#[test]
fn exclude_modules_for_implib_ship_the_objects_in_the_import_library() {
    let gcc = "x86_64-w64-mingw32-gcc";
    let ld = "x86_64-w64-mingw32-ld";
    bald_test_support_host_tools::skip_unless!(have(gcc) && has(ld) && has(&mingw_tool("x86_64", "ar")));
    let t = P::new();
    compile(&t, gcc, "d.c", "int foo(void){ return 1; }\n", &[]);
    compile(&t, gcc, "hm.c", "int helper(void){ return 7; }\n", &[]);
    compile(&t, gcc, "u.c", "int helper(void);\nint useh(void){ return helper(); }\n", &[]);
    run(command_in(mingw_tool("x86_64", "ar"), t.dir.path()).args(["rcs", "libh.a", "hm.o"]));
    compile(
        &t,
        gcc,
        "c.c",
        "#include <stdio.h>\nint foo(void); int helper(void);\n\
         int main(){ printf(\"%d\\n\", foo() + helper()); return 0; }\n",
        &[],
    );
    let bald = bald_executable().to_str().unwrap().to_owned();
    for inputs in [&["d.o", "hm.o"][..], &["d.o", "u.o", "libh.a"]] {
        let mut exports = Vec::new();
        for linker in [bald.as_str(), ld] {
            run(command_in(linker, t.dir.path())
                .args(["-m", "i386pep", "--shared", "-o", "d.dll", "--out-implib", "libd.a"])
                .args(["--exclude-modules-for-implib=hm.o", "--use-nul-prefixed-import-tables"])
                .args(inputs));
            let table = run(Command::new("llvm-readobj").arg("--coff-exports").arg(t.path("d.dll")));
            exports.push(table.lines().filter(|line| line.contains("Name:")).map(str::to_owned).collect::<Vec<_>>());
            let members = run(command_in(mingw_tool("x86_64", "ar"), t.dir.path()).args(["t", "libd.a"]));
            assert!(members.lines().any(|member| member == "hm.o"), "{linker}: {members}");
            if inputs.len() == 2 {
                run(command_in(gcc, t.dir.path()).args(["c.o", "libd.a", "-o", "c.exe"]));
                assert_eq!(output(&t, "c.exe"), "8\r\n", "{linker}");
            }
        }
        assert_eq!(exports[0], exports[1], "{inputs:?}");
        assert!(!exports[0].iter().any(|line| line.contains("helper")));
    }
}

/// A `.def` file's `IMPORTS`, as GNU ld reads them: `internal = dll.name`,
/// `dll.name` and `internal = dll.ordinal`, which import from the DLL as an
/// import library would, on x86-64 and i386.
#[test]
fn definition_imports_import_as_gnu_ld_does() {
    for arch in ["x86_64", "i686"] {
        let gcc = format!("{arch}-w64-mingw32-gcc");
        if !have(&gcc) {
            continue;
        }
        let t = P::new();
        write_fixture(
            t.path("d.c"),
            "int foo(void){ return 1; }\nint bar(void){ return 20; }\nint qux(void){ return 300; }\n",
        );
        write_fixture(t.path("d.def"), "LIBRARY d.dll\nEXPORTS\n foo @1\n bar @2\n qux @3\n");
        run(command_in(&gcc, t.dir.path()).args(["-shared", "d.c", "d.def", "-o", "d.dll"]));
        compile(
            &t,
            &gcc,
            "m.c",
            "#include <stdio.h>\nint myfoo(void); int bar(void); int baz(void);\n\
             int main(){ printf(\"%d\\n\", myfoo() + bar() + baz()); return 0; }\n",
            &[],
        );
        write_fixture(t.path("m.def"), "IMPORTS\n myfoo = d.foo\n d.bar\n baz = d.3\n");
        run(&mut gcc_bald(&gcc, t.dir.path(), &["m.o", "m.def", "-o", "m.exe"]));
        assert_eq!(output(&t, "m.exe"), "321\r\n", "{arch}");
    }
}

/// GNU ld refuses an AMD64 REL32 or ADDR32NB to an absolute symbol out of
/// the field's reach ("relocation truncated to fit"); lld-link truncates.
#[test]
fn gnu_refuses_truncated_absolute_relocations() {
    let gas = mingw_tool("x86_64", "as");
    bald_test_support_host_tools::skip_unless!(has(&gas), "skipping: MinGW binutils unavailable");
    let t = P::new();
    let assemble = |name: &str, source: &str| {
        write_fixture(t.path(name), source);
        run(command_in(&gas, t.dir.path()).args([name, "-o", &name.replace(".s", ".o")]));
    };
    assemble("rel.s", ".globl mainCRTStartup\n.text\nmainCRTStartup: call far\n ret\n");
    assemble("rva.s", ".globl mainCRTStartup\n.text\nmainCRTStartup: ret\n.data\n.rva far\n");
    // COFF symbol values are 32 bits: far is far below the image base.
    assemble("abs.s", ".globl far\n.set far, 0x0\n");
    // Reachable from the image at 0x140000000 (as a 32-bit value wrapped).
    assemble("near.s", ".globl far\n.set far, 0xc0001100\n");
    let link = |gnu: bool, inputs: &[&str]| {
        let mut command = if gnu {
            let mut command = Command::new(bald_executable());
            command.args(["--no-fork", "-m", "i386pep", "-e", "mainCRTStartup", "-o", "g.exe"]);
            command
        } else {
            let mut command = t.as_lld_link();
            command.args(["/entry:mainCRTStartup", "/subsystem:console", "/out:l.exe"]);
            command
        };
        command.current_dir(t.dir.path()).args(inputs).output().unwrap()
    };
    for (object, name) in [("rel.o", "IMAGE_REL_AMD64_REL32"), ("rva.o", "IMAGE_REL_AMD64_ADDR32NB")] {
        let out = link(true, &[object, "abs.o"]);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{object} linked");
        assert!(stderr.contains(&format!("relocation truncated to fit: {name} against symbol `far'")), "{stderr}");
        let out = link(false, &[object, "abs.o"]);
        assert!(!out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    }
    let out = link(true, &["rel.o", "near.o"]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
}

/// A call to an unresolved weak function (`if (f) f();`) reaches GCC's
/// absolute-zero fallback, which BFD treats as undefweak: no reach check.
#[test]
fn gnu_calls_to_undefined_weak_functions_link() {
    let gcc = "x86_64-w64-mingw32-gcc";
    let Some(t) = have(gcc).then(P::new) else { return };
    compile(
        &t,
        gcc,
        "m.c",
        "#include <stdio.h>\nextern int opt_fn(void) __attribute__((weak));\n\
         int main() { printf(\"%d\\n\", opt_fn ? opt_fn() : -1); return 0; }\n",
        &[],
    );
    run(&mut gcc_bald(gcc, t.dir.path(), &["m.o", "-o", "m.exe"]));
    assert_eq!(output(&t, "m.exe"), "-1\r\n");
}

/// GNU ld takes no weak definition for a weak reference that comes first and
/// falls back to null, as in LLVM's objects. The name is then undefined in the
/// whole link, also where the file that calls it has the definition, and the
/// call gets the low 32 bits of its distance to null.
#[test]
fn gnu_calls_to_weak_definitions_after_a_null_reference_link() {
    let t = P::new();
    let object = |name: &str, body: &str| t.assemble(name, "x86_64-w64-windows-gnu", body);
    object("start", ".text\n.globl start\nstart: leaq g(%rip), %rax\nret\n.weak f\n.data\n.quad f\n");
    let caller = |value: u32| {
        format!(
            ".section .text$f,\"xr\"\n.weak f\nf: movl $1, %eax\nret\n.text\n.globl g\ng: call f\naddl ${value}, %eax\nret\n"
        )
    };
    object("caller", &caller(11));
    let link = |program: &str| {
        let mut command =
            Command::new(if program == "gnu" { "x86_64-w64-mingw32-ld".into() } else { bald_executable() });
        if program != "gnu" {
            command.arg("--no-fork").env("BALD_INCREMENTAL", if program == "relink" { "1" } else { "0" });
        }
        let args = ["-m", "i386pep", "-e", "start", "--image-base", "0x140000000", "start.obj", "caller.obj", "-o"];
        let output = format!("{program}.exe");
        run(command.current_dir(t.dir.path()).args(args).arg(&output));
        let text = bald_test_support_pe::pe::pe_section_bytes(&t.path(&output), b".text");
        let call = text.windows(6).position(|bytes| bytes[0] == 0xe8 && bytes[5] == 0x83).expect("the call in `g`");
        let distance = u32::from_le_bytes(text[call + 1..call + 5].try_into().unwrap());
        assert_eq!((0x4000_1000 + call as u32 + 5).wrapping_add(distance), 0, "{program}");
    };
    if have("x86_64-w64-mingw32-ld") {
        link("gnu");
    }
    link("bald");
    link("relink");
    object("caller", &caller(12));
    link("relink");
}

/// GNU ld keeps the first weak definition of a name, whatever it says of the
/// search for others. An anti-dependency gives way to a later one only in
/// Microsoft's and LLD's rules.
#[test]
fn gnu_keeps_the_first_weak_definition_also_an_anti_dependency() {
    let t = P::new();
    let object = |name: &str, body: &str| t.assemble(name, "x86_64-w64-windows-gnu", body);
    object(
        "anti",
        ".globl start\nstart: call n\nret\n.weak_anti_dep n\n.set n, first\n.globl first\nfirst: movl $1, %eax\nret\n",
    );
    object("alias", ".weak n\n.set n, second\n.globl second\nsecond: movl $2, %eax\nret\n");
    for (objects, value) in [(["anti.obj", "alias.obj"], 1), (["alias.obj", "anti.obj"], 2)] {
        for gnu in [true, false] {
            if gnu && !available("x86_64-w64-mingw32-ld") {
                continue;
            }
            let program = if gnu { "x86_64-w64-mingw32-ld".into() } else { bald_executable() };
            let args = ["-m", "i386pep", "-e", "start", objects[0], objects[1], "-o", "out.exe"];
            run(command_in(program, t.dir.path()).args(args));
            let text = bald_test_support_pe::pe::pe_section_bytes(&t.path("out.exe"), b".text");
            let call = text.windows(6).position(|bytes| bytes[0] == 0xe8 && bytes[5] == 0xc3).expect("the call");
            let distance = i32::from_le_bytes(text[call + 1..call + 5].try_into().unwrap());
            let target = (call as i32 + 5 + distance) as usize;
            assert_eq!(text[target..target + 5], [0xb8, value, 0, 0, 0], "{objects:?}, GNU ld: {gnu}");
        }
    }
}

/// GNU mode retains detailed AMD64 overflow diagnostics. An i386 DISP32
/// wraps its distance to the target but, as in BFD, GNU mode refuses one
/// whose addend overflows that distance; ld.lld mode wraps it. x86 SECREL to
/// an absolute symbol holds its value and SECTION holds 0.
#[test]
fn gnu_relocation_reach_follows_bfd() {
    let t = P::new();
    // Bald run as MinGW's ld.lld: a symlink, or a copy where there are none.
    let ld_lld = t.path(&format!("ld.lld{}", std::env::consts::EXE_SUFFIX));
    #[cfg(unix)]
    std::os::unix::fs::symlink(bald_executable(), &ld_lld).unwrap();
    #[cfg(not(unix))]
    std::fs::copy(bald_executable(), &ld_lld).unwrap();
    let x64 = "x86_64-pc-windows-msvc";
    let x86 = "i686-pc-windows-msvc";
    let abs = |name: &str, triple: &str, symbol: &str, value: &str| {
        let source = format!(".globl {symbol}\n.set {symbol}, {value}\n");
        t.assemble(name, triple, &source);
    };
    abs("abs", x64, "abs_sym", "0x1234");
    abs("c0", x64, "abs_sym", "0xc0000000");
    abs("abs32", x86, "_abs_sym", "0x1234");
    let start = ".text\n.globl start\nstart: ret\n";
    let program = |name: &str, body: &str| t.assemble(name, x64, &format!("{start}{body}"));
    program("rel", "lea abs_sym(%rip), %rax\n");
    program("weak_rva", ".weak wu\n.data\n.rva wu\n");
    program("weak_rel", "lea wu(%rip), %rax\n.weak wu\n");
    program("rva_max", ".data\n.rva abs_sym+0x7fffffff\n");
    program("rva_low", ".data\n.rva abs_sym-0x10\n");
    program("secrel", ".data\n.secrel32 abs_sym+5\n.secidx abs_sym\n.short 0\n");
    let i386 = ".text\n.globl _start\n_start:\n call _far+0x7ffffff0\n ret\n";
    t.assemble("disp", x86, i386);
    t.assemble("far", x86, ".text\n.fill 32,1,0x90\n.globl _far\n_far: ret\n");
    let secrel32 = ".text\n.globl _start\n_start: ret\n.data\n.secrel32 _abs_sym+5\n.secidx _abs_sym\n.short 0\n";
    t.assemble("secrel32", x86, secrel32);
    let link = |program: &str, gnu: bool, inputs: &[&str]| {
        let i386 = inputs[0].ends_with("32") || inputs[0] == "disp";
        let mut command = Command::new(if gnu { bald_executable() } else { ld_lld.clone() });
        command
            .current_dir(t.dir.path())
            .args(["--no-fork", "-m", if i386 { "i386pe" } else { "i386pep" }])
            .args(["-e", if i386 { "_start" } else { "start" }, "-o"])
            .arg(format!("{program}.exe"));
        command.args(inputs.iter().map(|input| format!("{input}.obj")));
        command.output().unwrap()
    };
    for (inputs, refusal) in [
        (&["rel", "abs"][..], "IMAGE_REL_AMD64_REL32 against symbol `abs_sym' defined in *ABS*"),
        (&["weak_rva"], "IMAGE_REL_AMD64_ADDR32NB against undefined symbol `wu'"),
        (&["rva_max", "abs"], "IMAGE_REL_AMD64_ADDR32NB against symbol `abs_sym'"),
    ] {
        let out = link("g", true, inputs);
        assert!(!out.status.success(), "{inputs:?} linked");
        assert!(
            stderr(&out).contains(&format!("relocation truncated to fit: {refusal}")),
            "{inputs:?}: {}",
            stderr(&out)
        );
        // Both AMD64 displacements and absolute RVAs must preserve their
        // target in both modes.
        #[cfg(unix)]
        assert!(!link("l", false, inputs).status.success());
    }
    let out = link("disp-gnu", true, &["disp", "far"]);
    assert!(!out.status.success(), "an overflowing DISP32 addend linked");
    assert!(stderr(&out).contains("relocation truncated to fit: DISP32 against symbol `far'"), "{}", stderr(&out));
    #[cfg(unix)]
    assert_ok(&link("disp-lld", false, &["disp", "far"]));
    assert!(!link("w", true, &["weak_rel"]).status.success(), "a weak LEA must still reach null");
    for gnu in [false, true] {
        assert!(!link("r", gnu, &["rva_low", "c0"]).status.success(), "a negative RVA must not wrap");
    }
    let data = |image: &str| bald_test_support_pe::pe::pe_section_bytes(&t.path(image), b".data");
    for inputs in [&["secrel", "abs"], &["secrel32", "abs32"]] {
        assert_ok(&link("s", true, inputs));
        assert_eq!(data("s.exe")[..8], [0x39, 0x12, 0, 0, 0, 0, 0, 0], "{inputs:?}");
    }
}

/// GNU ld PE options bald once ignored or got wrong: `--version-script`,
/// `--require-defined`, `.def` sizes against the command line, numeric
/// `-e`, native checksums, `--output-def` internal names, i386's
/// `--enable-auto-image-base=VALUE`, `--no-default-excludes`, and the
/// GNU section placement/raw inputs, with `-r` and LLD-mode refusals.
#[test]
fn gnu_pe_option_semantics() {
    let (gcc, gcc32, objdump) = ("x86_64-w64-mingw32-gcc", "i686-w64-mingw32-gcc", mingw_tool("x86_64", "objdump"));
    bald_test_support_host_tools::skip_unless!(
        has(gcc) && has(gcc32) && has(&objdump),
        "skipping: MinGW toolchains unavailable"
    );
    let t = P::new();
    let dump = |image: &str| run(Command::new(&objdump).arg("-p").arg(t.path(image)));
    let exports = |image: &str| {
        let text = dump(image);
        let table = text.split("[Ordinal/Name Pointer] Table").nth(1).unwrap_or("");
        (table.lines().skip(1))
            .take_while(|line| !line.trim().is_empty())
            // Binutils 2.44 also prints an Ordinal/Hint/Name heading.
            .filter(|line| line.trim_start().starts_with('['))
            .filter_map(|line| line.split_whitespace().last())
            .map(str::to_owned)
            .collect::<Vec<_>>()
            .join(" ")
    };
    let field = |image: &str, key: &str| {
        let text = dump(image);
        (text.lines())
            .find(|line| line.starts_with(key))
            .map(|line| line[key.len()..].trim().to_owned())
            .unwrap_or_default()
    };
    let bald =
        |args: &[&str]| command_in(bald_executable(), t.dir.path()).arg("--no-fork").args(args).output().unwrap();
    let lib = "int api_open(void){ return 1; }\nint api_close(void){ return 2; }\n\
               int internal_helper(void){ return 3; }\nint internal_table = 4;\n\
               __declspec(dllexport) int explicit_internal(void){ return 5; }\n";
    compile(&t, gcc, "lib.c", lib, &[]);
    compile(&t, gcc32, "lib.c", lib, &["-o", "lib32.o"]);
    write_fixture(t.path("lib.ver"), "LIB_1.0 { global: api_*; local: *; };\n");
    for (emulation, object) in [("i386pep", "lib.o"), ("i386pe", "lib32.o")] {
        let out = bald(&[
            "-m",
            emulation,
            "--dll",
            "--export-all-symbols",
            "--version-script",
            "lib.ver",
            object,
            "-o",
            "v.dll",
            "-e",
            "0",
        ]);
        assert_ok(&out);
        assert_eq!(exports("v.dll"), "api_close api_open explicit_internal");
        assert_eq!(field("v.dll", "AddressOfEntryPoint"), "0".repeat(if emulation == "i386pe" { 8 } else { 16 }));
    }
    // --require-defined.
    let out = bald(&["-m", "i386pep", "--dll", "--require-defined=missing_sym", "lib.o", "-o", "r.dll"]);
    assert!(!out.status.success());
    assert!(stderr(&out).contains("missing_sym"), "{}", stderr(&out));
    assert_ok(&bald(&["-m", "i386pep", "--dll", "--require-defined=api_open", "lib.o", "-o", "r.dll"]));
    // GNU placement and raw inputs are supported; LLD keeps its refusals.
    write_fixture(t.path("blob.txt"), "blob");
    let out = bald(&["-m", "i386pep", "-r", "lib.o", "-o", "r.o"]);
    assert!(!out.status.success());
    assert!(stderr(&out).contains("relocatable output"), "{}", stderr(&out));
    let section_address = |image: &str, section: &str| {
        let text = run(Command::new(&objdump).arg("-h").arg(t.path(image)));
        text.lines()
            .find_map(|line| {
                let words: Vec<_> = line.split_whitespace().collect();
                (words.len() >= 4 && words[1] == section).then(|| u64::from_str_radix(words[3], 16).unwrap())
            })
            .unwrap_or_else(|| panic!("no {section}: {text}"))
    };
    for option in ["--section-start=.data=0x140100000", "-Tdata=0x140100000"] {
        let args = ["-m", "i386pep", option, "lib.o", "-e", "api_open", "-o", "placed.exe"];
        assert_ok(&bald(&args));
        command_in("x86_64-w64-mingw32-ld", t.dir.path())
            .args(&args[..args.len() - 1])
            .arg("reference-placed.exe")
            .checked_output();
        for image in ["placed.exe", "reference-placed.exe"] {
            assert_eq!(section_address(image, ".data"), 0x140100000);
            let data = bald_test_support_pe::pe::pe_section_bytes(&t.path(image), b".data");
            assert_eq!(&data[..4], &4u32.to_le_bytes());
        }
    }
    for (option, diagnostic) in [
        ("--section-start=.data=0x140001000", "sections overlap"),
        ("--section-start=.data=0x140100001", "not a multiple of its alignment"),
    ] {
        let out = bald(&["-m", "i386pep", option, "lib.o", "-e", "api_open", "-o", "bad.exe"]);
        assert!(!out.status.success());
        assert!(stderr(&out).contains(diagnostic), "{}", stderr(&out));
    }
    for image in ["binary-bald.exe", "binary-gnu.exe"] {
        let args =
            ["-m", "i386pep", "lib.o", "-b", "binary", "blob.txt", "-b", "pe-x86-64", "-e", "api_open", "-o", image];
        let out = if image == "binary-bald.exe" {
            bald(&args)
        } else {
            command_in("x86_64-w64-mingw32-ld", t.dir.path()).args(args).output().unwrap()
        };
        assert_ok(&out);
        let symbols = run(Command::new("llvm-nm").arg(t.path(image)));
        let address = |name| symbol_address(&symbols, name);
        let start = address("_binary_blob_txt_start");
        assert_eq!(address("_binary_blob_txt_end") - start, 4);
        assert_eq!(address("_binary_blob_txt_size"), 4);
        let base = u64::from_str_radix(&field(image, "ImageBase"), 16).unwrap();
        assert_eq!(bald_test_support_pe::pe::read_at_rva(&t.path(image), start - base, 4), b"blob");
        assert_eq!(
            bald_test_support_pe::pe::read_at_rva(&t.path(image), address("internal_table") - base, 4),
            4u32.to_le_bytes()
        );
    }
    for (args, message) in [
        (&["--section-start=.data=0x140100000", "lib.o", "-o", "s.exe"][..], "--section-start"),
        (&["-Tdata=0x140100000", "lib.o", "-o", "s.exe"], "unknown argument: -Tdata=0x140100000"),
        (&["lib.o", "-b", "binary", "blob.txt", "-b", "pe-x86-64", "-o", "b.exe"], "unknown argument: -b"),
    ] {
        let out = command_in(bald_executable(), t.dir.path())
            .args(["-flavor", "gnu", "--no-fork", "-m", "i386pep"])
            .args(args)
            .output()
            .unwrap();
        assert!(!out.status.success(), "LLD {args:?}");
        assert!(stderr(&out).contains(message), "LLD {args:?}: {}", stderr(&out));
    }
    // A `.def` file's sizes yield to the command line's; VERSION is ignored.
    write_fixture(
        t.path("e.def"),
        "NAME foo.exe\nSTACKSIZE 0x300000,0x3000\nHEAPSIZE 0x400000\nVERSION 2.5\nEXPORTS\napi_open\n",
    );
    assert_ok(&bald(&["-m", "i386pep", "--stack", "0x500000", "lib.o", "e.def", "-o", "e.exe", "-e", "api_open"]));
    assert_eq!(field("e.exe", "SizeOfStackReserve"), "0000000000500000");
    assert_eq!(field("e.exe", "SizeOfHeapReserve"), "0000000000400000");
    assert_eq!(field("e.exe", "MajorImageVersion"), "0");
    assert_ok(&bald(&["-m", "i386pep", "--heap", "0x600000", "lib.o", "e.def", "-o", "e.exe", "-e", "api_open"]));
    assert_eq!(field("e.exe", "SizeOfStackReserve"), "0000000000300000");
    assert_eq!(field("e.exe", "SizeOfStackCommit"), "0000000000003000");
    assert_eq!(field("e.exe", "SizeOfHeapReserve"), "0000000000600000");
    // A numeric entry is an address.
    assert_ok(&bald(&["-m", "i386pep", "lib.o", "-o", "n.exe", "-e", "0x140001010"]));
    assert_eq!(field("n.exe", "AddressOfEntryPoint"), "0000000000001010");
    // Native images carry a checksum.
    assert_ok(&bald(&["-m", "i386pep", "--subsystem", "native", "--dll", "-e", "api_open", "lib.o", "-o", "d.sys"]));
    assert_ne!(field("d.sys", "CheckSum"), "00000000");
    // i386: --kill-at's --output-def names the stdcall symbol.
    compile(&t, gcc32, "sc.c", "__attribute__((stdcall)) int Add(int a, int b) { return a + b; }\n", &["-o", "sc.o"]);
    assert_ok(&bald(&[
        "-m",
        "i386pe",
        "--dll",
        "--export-all-symbols",
        "--kill-at",
        "--output-def",
        "o.def",
        "sc.o",
        "-o",
        "k.dll",
        "-e",
        "0",
    ]));
    let def = std::fs::read_to_string(t.path("o.def")).unwrap();
    assert!(def.contains("Add = Add@8 @1"), "{def}");
    // i386's auto image base takes a start; --no-default-excludes is taken.
    assert_ok(&bald(&[
        "-m",
        "i386pe",
        "--dll",
        "--enable-auto-image-base=0x60000000",
        "--no-default-excludes",
        "lib32.o",
        "-o",
        "a.dll",
        "-e",
        "0",
    ]));
    assert_eq!(field("a.dll", "ImageBase"), "64d80000");
}

/// The `AddressOfEntryPoint` of the PE image at `path`.
fn entry_point(path: &std::path::Path) -> u32 {
    let bytes = std::fs::read(path).unwrap();
    let pe = u32::from_le_bytes(bytes[0x3c..0x40].try_into().unwrap()) as usize;
    u32::from_le_bytes(bytes[pe + 40..pe + 44].try_into().unwrap())
}

/// i386 DLL objects for the stdcall-fixup tests: a cdecl
/// `_DllMainCRTStartup`, and a stdcall `_sc@8`. `None` when the tools are
/// missing.
fn i386_fixup_dll() -> Option<(P, std::path::PathBuf)> {
    let gcc = "i686-w64-mingw32-gcc";
    let Some(reference) = bald_test_support_pe::pe::reference_mingw_ld() else {
        eprintln!("skipping: no MinGW GNU ld");
        return None;
    };
    if !available(gcc) {
        eprintln!("skipping: {gcc} not installed");
        return None;
    }
    let t = P::new();
    compile(
        &t,
        gcc,
        "fix.c",
        "__declspec(dllexport) int ex1(void) { return 1; }\n\
         int __stdcall sc(int a, int b) { return a + b; }\n\
         int DllMainCRTStartup(void *a, unsigned b, void *c) { return 1; }\n",
        &["-O1"],
    );
    Some((t, reference))
}

/// GNU ld never makes its default i386 DLL entry, `_DllMainCRTStartup@12`,
/// an undefined reference, so a cdecl `_DllMainCRTStartup` does not satisfy
/// it by stdcall fixup and the DLL has no entry point. Bald fixed the
/// default entry up to the cdecl function, with fixup warnings. (An
/// explicit `--entry=_DllMainCRTStartup@12` is fixed up by both.)
#[test]
fn i386_default_dll_entry_takes_no_stdcall_fixup() {
    let Some((t, reference)) = i386_fixup_dll() else { return };
    for fixup in [&[][..], &["--enable-stdcall-fixup"]] {
        let mut gnu = Command::new(&reference);
        run(gnu.current_dir(t.dir.path()).args(["-m", "i386pe", "-shared", "-o", "gnu.dll", "fix.o"]).args(fixup));
        let out = command_in(bald_executable(), t.dir.path())
            .args(["-m", "i386pe", "-shared", "-o", "bald.dll", "fix.o"])
            .args(fixup)
            .checked_output();
        assert_eq!(entry_point(&t.path("gnu.dll")), 0, "{fixup:?}");
        assert_eq!(entry_point(&t.path("bald.dll")), 0, "{fixup:?}: {}", stderr(&out));
        assert!(!stderr(&out).contains("_DllMainCRTStartup"), "{fixup:?}: {}", stderr(&out));
    }
}

/// A `.def` export resolved only by stdcall fixup (`sc` to `_sc@8`) keeps
/// its declared internal name in GNU's `--output-def`: `sc @2`, where Bald
/// wrote `sc = sc@8 @2`. The export tables already match.
#[test]
fn output_def_keeps_names_resolved_by_stdcall_fixup() {
    let Some((t, reference)) = i386_fixup_dll() else { return };
    write_fixture(t.path("fix.def"), "EXPORTS\n  ex1\n  sc\n");
    let args = |name: &str| {
        ["-m", "i386pe", "fix.o", "fix.def", "--entry=_DllMainCRTStartup", "--enable-stdcall-fixup", "-shared"]
            .into_iter()
            .map(str::to_owned)
            .chain(["-o".into(), format!("{name}/fix.dll"), "--output-def".into(), format!("{name}/fix.def")])
            .collect::<Vec<_>>()
    };
    for name in ["gnu", "bald"] {
        std::fs::create_dir_all(t.path(name)).unwrap();
    }
    run(command_in(&reference, t.dir.path()).args(args("gnu")));
    run(command_in(bald_executable(), t.dir.path()).args(args("bald")));
    let gnu = std::fs::read_to_string(t.path("gnu/fix.def")).unwrap();
    let bald = std::fs::read_to_string(t.path("bald/fix.def")).unwrap();
    assert_eq!(bald, gnu);
}

/// `m.o` (calling `foo`) and DLLs exporting `foo` for the ld.lld MinGW `-l`
/// search tests; `None` when the tools are missing.
fn lld_mingw_search_case() -> Option<P> {
    let gcc = "x86_64-w64-mingw32-gcc";
    if !available(gcc) || !has("llvm-dlltool") || !available("llvm-readobj") {
        eprintln!("skipping: {gcc}, llvm-dlltool or llvm-readobj not installed");
        return None;
    }
    let t = P::new();
    compile(&t, gcc, "a.c", "__declspec(dllexport) int foo(void) { return 1; }\n", &[]);
    compile(&t, gcc, "m.c", "extern int foo(void);\nint mainCRTStartup(void) { return foo(); }\n", &[]);
    Some(t)
}

/// Link `m.o` with Bald as `ld.lld -m i386pep` and `args`.
fn lld_mingw_link(t: &P, args: &[&str]) -> std::process::Output {
    command_in(bald_test_support_base::bald_as(t.dir.path(), "ld.lld"), t.dir.path())
        .env("BALD_INCREMENTAL", "0")
        .args(["-m", "i386pep", "-o", "out.exe", "m.o", "-e", "mainCRTStartup"])
        .args(args)
        .output()
        .unwrap()
}

/// In lld's MinGW driver `--dll-search-prefix` replaces `lib` in the DLL
/// step: `-lfoo` tries `<prefix>foo.dll`, then `foo.dll`, never
/// `libfoo.dll` (GNU ld tries all three). Bald used GNU's order: it imported
/// from `libfoo.dll` instead of `foo.dll`, and found `libfoo.dll` where lld
/// reports "unable to find library -lfoo".
#[test]
fn lld_mingw_dll_search_prefix_replaces_lib() {
    let Some(t) = lld_mingw_search_case() else { return };
    std::fs::create_dir_all(t.path("lib")).unwrap();
    for (dll, installed) in [("plain.dll", "lib/foo.dll"), ("prefixed.dll", "lib/libfoo.dll")] {
        run(command_in("x86_64-w64-mingw32-gcc", t.dir.path()).args(["-shared", "-o", dll, "a.o"]));
        std::fs::copy(t.path(dll), t.path(installed)).unwrap();
    }
    let args = ["-Llib", "-lfoo", "--dll-search-prefix=cyg"];
    let out = lld_mingw_link(&t, &args);
    assert_ok(&out);
    let imports = bald_test_support_pe::pe::readobj(&["--coff-imports"], &t.path("out.exe"));
    assert!(imports.contains("plain.dll") && !imports.contains("prefixed.dll"), "{imports}");
    std::fs::remove_file(t.path("lib/foo.dll")).unwrap();
    let out = lld_mingw_link(&t, &args);
    assert!(!out.status.success(), "found lib/libfoo.dll for -lfoo with --dll-search-prefix=cyg");
}

/// lld's MinGW driver warns once that `-rpath` has no effect, naming the
/// last one as given when its value is separate and as `--rpath` when
/// joined. Bald accepted it silently.
#[test]
fn lld_mingw_warns_that_rpath_has_no_effect() {
    let Some(t) = lld_mingw_search_case() else { return };
    let cases: [(&[&str], &str); 4] = [
        (&["-rpath", "x"], "-rpath"),
        (&["--rpath", "x"], "--rpath"),
        (&["-rpath=x", "-rpath", "y"], "-rpath"),
        (&["-rpath", "y", "-rpath=x"], "--rpath"),
    ];
    for (args, spelling) in cases {
        let out = lld_mingw_link(&t, &[&["a.o"], args].concat());
        assert_ok(&out);
        let warning = format!("warning: parameter {spelling} has no effect on PE/COFF targets");
        assert_eq!(stderr(&out).matches(&warning).count(), 1, "{args:?}: {}", stderr(&out));
    }
}

/// lld's MinGW driver takes the first library `-l` finds, whatever its
/// machine, and then fails on the conflict; only GNU ld skips an
/// incompatible library and searches on. Bald skipped it in ld.lld mode
/// too and linked against `x64/libfoo.dll.a`.
#[test]
fn lld_mingw_library_search_does_not_skip_other_machines() {
    let Some(t) = lld_mingw_search_case() else { return };
    for (dir, machine) in [("arm", "arm64"), ("x64", "i386:x86-64")] {
        std::fs::create_dir_all(t.path(dir)).unwrap();
        write_fixture(t.path(&format!("{dir}.def")), format!("LIBRARY {dir}.dll\nEXPORTS\nfoo\n"));
        run(command_in("llvm-dlltool", t.dir.path()).args([
            "-m",
            machine,
            "-d",
            &format!("{dir}.def"),
            "-l",
            &format!("{dir}/libfoo.dll.a"),
        ]));
    }
    let out = lld_mingw_link(&t, &["-Larm", "-Lx64", "-lfoo"]);
    assert!(!out.status.success(), "skipped arm/libfoo.dll.a: {}", stderr(&out));
}

/// A GNU MinGW link in a fresh `P` of `x86_64-w64-mingw32-gcc -O1 -c` output
/// for `source` (as `m.o`), or `None` when the compiler is missing.
fn mingw_gnu_object(source: &str) -> Option<P> {
    let gcc = "x86_64-w64-mingw32-gcc";
    if !available(gcc) {
        eprintln!("skipping: {gcc} not installed");
        return None;
    }
    let t = P::new();
    compile(&t, gcc, "m.c", source, &["-O1"]);
    Some(t)
}

/// Bald as GNU ld for MinGW, run in `t` with `args`.
fn mingw_gnu_link(t: &P, args: &[&str]) -> std::process::Output {
    let program = bald_test_support_base::bald_as(t.dir.path(), "x86_64-w64-mingw32-ld");
    command_in(program, t.dir.path()).env("BALD_INCREMENTAL", "0").args(args).output().unwrap()
}

/// The COFF file header `Characteristics` and each section's name and
/// `Characteristics` of the PE image at `path`.
fn pe_characteristics(path: &std::path::Path) -> (u16, Vec<(String, u32)>) {
    let bytes = std::fs::read(path).unwrap();
    let pe = u32::from_le_bytes(bytes[0x3c..0x40].try_into().unwrap()) as usize;
    let coff = pe + 4;
    let sections = usize::from(u16::from_le_bytes(bytes[coff + 2..coff + 4].try_into().unwrap()));
    let optional = usize::from(u16::from_le_bytes(bytes[coff + 16..coff + 18].try_into().unwrap()));
    let flags = u16::from_le_bytes(bytes[coff + 18..coff + 20].try_into().unwrap());
    let table = coff + 20 + optional;
    let sections = (0..sections)
        .map(|index| {
            let header = &bytes[table + index * 40..table + (index + 1) * 40];
            let name = String::from_utf8_lossy(&header[..8]).trim_end_matches('\0').to_owned();
            (name, u32::from_le_bytes(header[36..40].try_into().unwrap()))
        })
        .collect();
    (flags, sections)
}

/// GNU ld 2.44 reads a `.def` file's `SECTIONS` block but never applies it
/// to the output, so `.text` stays executable and `.data` unshared. Bald
/// turned the block into `/section` attributes in GNU links: `.text`
/// 0x40000020 (no EXECUTE), `.rdata` writable, `.data` SHARED.
#[test]
fn gnu_def_sections_block_leaves_section_attributes_alone() {
    let Some(t) = mingw_gnu_object(
        "int g = 5; int bss_v;\n\
         __declspec(dllexport) int fexp(int x) { return x + g + bss_v; }\n\
         int start(void) { return fexp(1); }\n",
    ) else {
        return;
    };
    write_fixture(
        t.path("v.def"),
        "LIBRARY vv\nSECTIONS\n \".text\" READ\n \".rdata\" READ WRITE\n \".data\" READ WRITE SHARED\nEXPORTS\n fexp\n",
    );
    let out = mingw_gnu_link(&t, &["--dll", "m.o", "v.def", "-o", "v.dll", "-e", "start"]);
    assert_ok(&out);
    let (_, sections) = pe_characteristics(&t.path("v.dll"));
    for (name, expected) in [(".text", 0x6000_0020), (".rdata", 0x4000_0040), (".data", 0xC000_0040)] {
        let found = sections.iter().find(|(section, _)| section == name).map(|(_, flags)| *flags);
        assert_eq!(found, Some(expected), "{name}: {sections:x?}");
    }
}

/// GNU ld's `--export-all-symbols` walks the input objects' symbols, so a
/// `--defsym` symbol is never exported. Bald exported it (`zz` at RVA
/// 0x1234 for an absolute 0x180001234), and refused the link outright when
/// the value was below the image base.
#[test]
fn gnu_export_all_symbols_skips_defsym_symbols() {
    let Some(t) = mingw_gnu_object("int dv = 1;\nint fn(void) { return dv; }\nint start(void) { return fn(); }\n")
    else {
        return;
    };
    bald_test_support_host_tools::skip_unless!(available("llvm-readobj"), "skipping: llvm-readobj not installed");
    for value in ["0x180001234", "0x1234"] {
        let defsym = format!("--defsym=zz={value}");
        let out = mingw_gnu_link(&t, &["--dll", "m.o", "-o", "a.dll", "-e", "start", &defsym, "--export-all-symbols"]);
        assert_ok(&out);
        let exports = Command::new("llvm-readobj").arg("--coff-exports").arg(t.path("a.dll")).output().unwrap();
        let exports = String::from_utf8_lossy(&exports.stdout);
        assert!(exports.contains("Name: fn"), "{value}: {exports}");
        assert!(!exports.contains("Name: zz"), "{value}: {exports}");
    }
}

/// GNU ld's `-M` and `--print-map` print the link map on standard output
/// for PE links too. Bald's MinGW driver printed nothing.
#[test]
fn gnu_print_map_writes_the_map_to_standard_output() {
    let Some(t) = mingw_gnu_object("int foo(void) { return 1; }\nint start(void) { return foo(); }\n") else {
        return;
    };
    for option in ["-M", "--print-map"] {
        let out = mingw_gnu_link(&t, &["m.o", "-o", "a.exe", "-e", "start", option]);
        assert_ok(&out);
        let map = String::from_utf8_lossy(&out.stdout);
        assert!(map.contains(".text") && map.contains("m.o"), "{option}: {map:?}");
    }
}

/// `m.o` and `f.o` (from `f_source`) calling KERNEL32 through `libk.a`, an
/// import library binutils dlltool writes in GNU's long format, whose
/// members carry empty `.text`, `.data` and `.bss` sections with local
/// symbols; `None` when the tools are missing.
fn gnu_import_library_case(f_source: &str) -> Option<P> {
    let gcc = "x86_64-w64-mingw32-gcc";
    let dlltool = mingw_tool("x86_64", "dlltool");
    if !available(gcc) || !has(&dlltool) {
        eprintln!("skipping: {gcc} or binutils dlltool not installed");
        return None;
    }
    let t = P::new();
    write_fixture(t.path("k.def"), "LIBRARY KERNEL32.dll\nEXPORTS\nExitProcess\nGetTickCount\n");
    run(command_in(&dlltool, t.dir.path()).args(["-d", "k.def", "-l", "libk.a"]));
    compile(
        &t,
        gcc,
        "m.c",
        "#include <windows.h>\nint f(int);\nvoid start(void) { ExitProcess(f(GetTickCount() > 0)); }\n",
        &["-O1"],
    );
    compile(&t, gcc, "f.c", f_source, &["-O1"]);
    Some(t)
}

/// An incremental link of the `gnu_import_library_case` objects by Bald
/// named `linker`, writing `o.exe`.
fn gnu_import_library_link(t: &P, linker: &str) -> std::process::Output {
    command_in(bald_test_support_base::bald_as(t.dir.path(), linker), t.dir.path())
        .env_remove("BALD_CACHE")
        .args(["--no-fork", "-m", "i386pep", "-e", "start", "--incremental", "--stats"])
        .args(["m.o", "f.o", "libk.a", "-o", "o.exe"])
        .checked_output()
}

/// A GNU ld link whose output keeps its COFF symbol table re-places a grown
/// function when a binutils dlltool import library is among its inputs.
/// The local symbols of the import members' empty sections belong to those
/// members' contributions, and the re-placed image behaves as a fresh link
/// does.
#[test]
fn gnu_relinks_with_binutils_import_libraries_re_place_grown_code() {
    let gcc = "x86_64-w64-mingw32-gcc";
    bald_test_support_host_tools::skip_unless!(have(gcc));
    let Some(t) = gnu_import_library_case("int f(int x) { return x * 2; }\n") else { return };
    let ld = "x86_64-w64-mingw32-ld";
    gnu_import_library_link(&t, ld);
    assert_eq!(exit_code(&t, "o.exe"), Some(2));
    // Too large for the old slot, so only re-placing patches it.
    compile(
        &t,
        gcc,
        "f.c",
        "int f(int x) { volatile int y = 0; for (int i = 0; i < 8; i++) y += x; return y - 5; }\n",
        &["-O1"],
    );
    let out = gnu_import_library_link(&t, ld);
    let log = stderr(&out);
    assert!(!log.contains("has no contribution owner"), "{log}");
    assert!(log.contains(" pe-replace:") && log.contains("patch-link"), "{log}");
    assert_eq!(exit_code(&t, "o.exe"), Some(3));
    uncached_in(bald_test_support_base::bald_as(t.dir.path(), ld), t.dir.path())
        .args(["--no-fork", "-m", "i386pep", "-e", "start", "m.o", "f.o", "libk.a", "-o", "fresh.exe"])
        .checked_output();
    assert_eq!(exit_code(&t, "fresh.exe"), Some(3));
}

/// When an ld.lld MinGW link cannot record patch state, the next relink
/// either patches or says why it links in full; it does not blame another
/// cache generation, since no patch state was ever written.
#[test]
fn lld_mingw_relinks_name_why_the_last_link_recorded_no_patch_state() {
    let Some(t) = gnu_import_library_case("int f(int x) { return x * 2; }\n") else { return };
    gnu_import_library_link(&t, "ld.lld");
    compile(&t, "x86_64-w64-mingw32-gcc", "f.c", "int f(int x) { return x * 3; }\n", &["-O1"]);
    let out = gnu_import_library_link(&t, "ld.lld");
    let log = stderr(&out);
    if !log.contains("patch-link") {
        assert!(log.contains("declined") && !log.contains("another cache generation"), "{log}");
    }
}

/// `strip` cannot take the room for patches out of a MinGW program that keeps
/// its DWARF, and a stripped hello-world stayed 2 MB. So by default the first
/// link of an output leaves none, and the second less than `--incremental`
/// does. From then on unchanged links do nothing, and edits are patched.
#[test]
fn mingw_links_leave_room_only_when_a_patch_could_use_it() {
    let Some(t) = P::with_tools() else { return };
    let gcc = "x86_64-w64-mingw32-gcc";
    if !has(gcc) {
        eprintln!("skipping: {gcc} is not available");
        return;
    }
    let source = |value: u32| format!("int start(void) {{ return {value}; }}\n");
    for linker in ["x86_64-w64-mingw32-ld", "ld.lld"] {
        let link = |output: &str, flags: &[&str]| {
            let out = command_in(bald_test_support_base::bald_as(t.dir.path(), linker), t.dir.path())
                .env_remove("BALD_CACHE")
                .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL")
                .args(["--no-fork", "-m", "i386pep", "-e", "start", "--stats", "m.o", "-o", output])
                .args(flags)
                .checked_output();
            (std::fs::metadata(t.path(output)).unwrap().len(), stderr(&out).to_string())
        };
        compile(&t, gcc, "m.c", &source(3), &["-g"]);
        let default = format!("{linker}-default.exe");
        let (size, _) = link(&default, &[]);
        let (compact, _) = link(&format!("{linker}-compact.exe"), &["--no-incremental"]);
        assert_eq!(size, compact, "{linker}");
        let (second, log) = link(&default, &[]);
        assert!(!log.contains("null-link"), "{linker}: {log}");
        let (_, log) = link(&default, &[]);
        assert!(log.contains("null-link"), "{linker}: {log}");
        for (name, flags) in [("asked", &["--incremental"][..]), ("no-dwarf", &["-S"])] {
            let (roomy, _) = link(&format!("{linker}-{name}.exe"), flags);
            assert!(roomy > compact + 100_000, "{linker} {name}: {roomy} against {compact}");
            assert!(name != "asked" || (compact + 1..roomy).contains(&second), "{linker}: {second} against {roomy}");
        }
        compile(&t, gcc, "m.c", &source(4), &["-g"]);
        let (_, log) = link(&default, &[]);
        assert!(log.contains("patch-link:"), "{linker}: {log}");
        assert_eq!(exit_code(&t, &default), Some(4), "{linker}");
    }
}

/// GNU ld's x86-64 emulation (pep.em) enables stdcall fixup silently, so a
/// `.def` export `sfun@8` resolved to `sfun` links under
/// `--fatal-warnings`; only i386 warns. Bald warned on x86-64 too, failing
/// the link. `--disable-stdcall-fixup` still leaves the export undefined.
#[test]
fn x86_64_stdcall_fixups_are_silent() {
    let Some(t) = mingw_gnu_object("int sfun(int a, int b) { return a + b; }\nint start(void) { return 0; }\n") else {
        return;
    };
    write_fixture(t.path("fx.def"), "EXPORTS\nsfun@8\n");
    for fixup in [&[][..], &["--enable-stdcall-fixup"]] {
        let base = ["m.o", "fx.def", "--shared", "-e", "start", "-o", "fx.dll", "--fatal-warnings"];
        let out = mingw_gnu_link(&t, &[&base[..], fixup].concat());
        assert_ok(&out);
        assert!(!stderr(&out).contains("sfun"), "{fixup:?}: {}", stderr(&out));
    }
    let out =
        mingw_gnu_link(&t, &["m.o", "fx.def", "--shared", "-e", "start", "-o", "fx.dll", "--disable-stdcall-fixup"]);
    assert!(!out.status.success(), "{}", stderr(&out));
}

/// GNU ld leaves a DLL whose explicit entry symbol is undefined without an
/// entry point, with a warning (so `--fatal-warnings` fails it); its
/// default entry is silent. Bald wrote entry 0 silently.
#[test]
fn gnu_dll_undefined_explicit_entry_warns() {
    let Some(t) = mingw_gnu_object("__declspec(dllexport) int f(void) { return 1; }\n") else { return };
    let out = mingw_gnu_link(&t, &["m.o", "--shared", "-e", "nosuch", "-o", "en.dll"]);
    assert_ok(&out);
    assert!(stderr(&out).contains("cannot find entry symbol nosuch; not setting start address"), "{}", stderr(&out));
    assert_eq!(entry_point(&t.path("en.dll")), 0);
    let out = mingw_gnu_link(&t, &["m.o", "--shared", "-e", "nosuch", "-o", "en.dll", "--fatal-warnings"]);
    assert!(!out.status.success(), "{}", stderr(&out));
    let out = mingw_gnu_link(&t, &["m.o", "--shared", "-o", "def.dll", "--fatal-warnings"]);
    assert_ok(&out);
    assert!(!stderr(&out).contains("entry"), "{}", stderr(&out));
}

/// GNU ld fails ("can't open .lib file: ") when `--out-implib=` names no
/// file and it writes an import library (a DLL's, or an EXE's with
/// exports); an EXE without exports links. Bald wrote none and succeeded.
#[test]
fn gnu_empty_out_implib_fails_with_exports() {
    let Some(t) = mingw_gnu_object("int f(void) { return 1; }\n") else { return };
    let out = mingw_gnu_link(&t, &["m.o", "--shared", "-e", "f", "-o", "x.dll", "--out-implib="]);
    assert!(!out.status.success(), "{}", stderr(&out));
    let out = mingw_gnu_link(&t, &["m.o", "-e", "f", "-o", "x.exe", "--out-implib="]);
    assert_ok(&out);
}

/// pe.em reads `--enable-auto-image-base=VALUE` only when VALUE is not
/// empty: an empty one is the bare option, keeping any earlier start. Bald
/// started the range at 0.
#[test]
fn i386_empty_auto_image_base_start_is_the_bare_option() {
    let gcc = "i686-w64-mingw32-gcc";
    bald_test_support_host_tools::skip_unless!(available(gcc), "skipping: {gcc} not installed");
    let t = P::new();
    compile(&t, gcc, "m.c", "__declspec(dllexport) int f(void) { return 1; }\nint start(void) { return 0; }\n", &[]);
    let base = |dir: &str, options: &[&str]| {
        std::fs::create_dir_all(t.path(dir)).unwrap();
        // The same output name in a directory of its own: the name picks
        // the base, and each link is a fresh one.
        let base = ["-m", "i386pe", "../m.o", "--shared", "-e", "_start", "-o", "a.dll"];
        run(command_in(bald_executable(), t.path(dir)).args(base).args(options));
        let bytes = std::fs::read(t.path(&format!("{dir}/a.dll"))).unwrap();
        let pe = u32::from_le_bytes(bytes[0x3c..0x40].try_into().unwrap()) as usize;
        u32::from_le_bytes(bytes[pe + 52..pe + 56].try_into().unwrap())
    };
    let bare = base("bare", &["--enable-auto-image-base"]);
    assert_eq!(base("empty", &["--enable-auto-image-base="]), bare);
    assert!(bare >= 0x6000_0000, "{bare:#x}");
    let start = base("start", &["--enable-auto-image-base=0x60000000"]);
    assert_eq!(base("restart", &["--enable-auto-image-base=0x60000000", "--enable-auto-image-base="]), start);
    assert_ne!(start, bare);
}

/// GNU ld runs repeated `--defsym` options in order, the last assignment
/// to a name winning, whether a number or another symbol. Bald refused a
/// repeated name mixed with a symbol alias.
#[test]
fn gnu_repeated_defsyms_mix_aliases_and_numbers() {
    bald_test_support_host_tools::skip_unless!(have("x86_64-w64-mingw32-gcc"));
    let Some(t) = mingw_gnu_object(
        "int g(void); extern char abs_sym[];\nint f(void) { return 2; }\n\
         int start(void) { return g() + (int)(long long)abs_sym; }\n",
    ) else {
        return;
    };
    let cases: [&[&str]; 3] = [
        &["--defsym=g=f", "--defsym=abs_sym=0x1234", "--defsym=abs_sym=0x99"],
        &["--defsym=g=f", "--defsym=g=f", "--defsym=abs_sym=0x99"],
        &["--defsym=g=0x5", "--defsym=g=f", "--defsym=abs_sym=0x99"],
    ];
    for defsyms in cases {
        let out = mingw_gnu_link(&t, &[&["m.o", "-e", "start", "-o", "ds.exe"][..], defsyms].concat());
        assert_ok(&out);
        assert_eq!(exit_code(&t, "ds.exe"), Some(0x99 + 2), "{defsyms:?}");
    }
}

/// GNU ld leaves out an i386 import member's trampoline that every
/// reference reaches through its IAT slot, but keeps one an export or a
/// weak external's fallback names: a DLL that re-exports a system API.
#[test]
fn i386_import_trampolines_named_by_exports_or_weak_fallbacks_stay() {
    let kernel32 = std::path::Path::new("/usr/i686-w64-mingw32/lib/libkernel32.a");
    if !kernel32.exists() {
        eprintln!("skipping: no i686 libkernel32.a");
        return;
    }
    let Some(t) = P::with_tools() else { return };
    t.assemble(
        "weak",
        "i686-w64-mingw32",
        ".weak _foo\n.set _foo, _Beep@8\n.text\n.globl _start\n_start: call _foo\nret\n",
    );
    write_fixture(t.path("re.def"), "LIBRARY re.dll\nEXPORTS\nSleep\nmylen=lstrlenA@4\n");
    let out = Command::new(bald_executable())
        .current_dir(t.dir.path())
        .args(["--no-fork", "-m", "i386pe", "--shared", "-e", "_start", "-o", "re.dll", "weak.obj", "re.def"])
        .arg(kernel32)
        .output()
        .unwrap();
    assert_ok(&out);
    let exports = run(Command::new("llvm-readobj").arg("--coff-exports").arg(t.path("re.dll")));
    for name in ["Sleep", "mylen"] {
        assert!(exports.contains(&format!("Name: {name}")), "{exports}");
    }
}

/// GNU ld's default script bounds `.CRT$XD*` as it does the other CRT
/// groups, after `.CRT$XT*`.
#[test]
fn gnu_script_bounds_crt_xd_entries() {
    let Some(t) = P::with_tools() else { return };
    t.assemble(
        "xd",
        "x86_64-w64-mingw32",
        ".section .CRT$XDA,\"dr\"\n.quad 1\n.data\n.quad ___crt_xd_start__\n.quad ___crt_xd_end__\n\
         .text\n.globl main\nmain: ret\n",
    );
    let out = Command::new(bald_executable())
        .current_dir(t.dir.path())
        .args(["--no-fork", "-m", "i386pep", "--entry=main", "-o", "xd.exe", "xd.obj"])
        .output()
        .unwrap();
    assert_ok(&out);
    let data = bald_test_support_pe::pe::pe_section_bytes(&t.path("xd.exe"), b".data");
    let word = |at: usize| u64::from_le_bytes(data[at..at + 8].try_into().unwrap());
    assert_eq!(word(8) - word(0), 8);
}

/// ld.lld's MinGW auto-export leaves the load configuration out, on i386
/// under its decorated name.
#[test]
fn ld_lld_auto_export_skips_the_load_configuration() {
    let Some(t) = P::with_tools() else { return };
    for (triple, emulation, prefix, entry) in [
        ("x86_64-w64-mingw32", "i386pep", "", "DllMainCRTStartup"),
        ("i686-w64-mingw32", "i386pe", "_", "_DllMainCRTStartup@12"),
    ] {
        let source = format!(
            ".text\n.globl {entry}\n{entry}: ret\n.globl {prefix}fn\n{prefix}fn: ret\n\
             .section .rdata,\"dr\"\n.p2align 3\n.globl {prefix}_load_config_used\n{prefix}_load_config_used: .long 0x10, 0, 0, 0\n"
        );
        let object = t.assemble(&format!("config-{emulation}"), triple, &source);
        let out = t.path(&format!("config-{emulation}.dll"));
        let mut command = Command::new(bald_test_support_base::bald_as(t.dir.path(), "ld.lld"));
        command.current_dir(t.dir.path()).args(["--no-fork", "-m", emulation, "-shared", "-o"]);
        assert_ok(&command.arg(&out).arg(&object).output().unwrap());
        let exports = bald_test_support_pe::pe::readobj(&["--coff-exports"], &out);
        assert!(exports.contains("Name: fn"), "{emulation}: {exports}");
        assert!(!exports.contains("load_config"), "{emulation}: {exports}");
    }
}

/// Windows raises the name that a program asks for to upper case and looks
/// for exactly that. GNU ld joins `a_` and `A_` under the first spelling,
/// which can hide a resource (seen with `Beta` and `BETA` under Wine), so the
/// two have an entry each, as with lld. Bald joined them until 2026-12.
#[test]
fn gnu_resource_merge_keeps_names_differing_in_case() {
    let Some(t) = P::with_tools() else { return };
    let res = |name: &str, language: u16, data: &[u8]| {
        let mut out = vec![0, 0, 0, 0, 32, 0, 0, 0, 255, 255, 0, 0, 255, 255, 0, 0];
        out.resize(32, 0);
        let mut header: Vec<u8> = [0xffffu16, 10].iter().flat_map(|w| w.to_le_bytes()).collect();
        header.extend(name.encode_utf16().chain([0]).flat_map(u16::to_le_bytes));
        header.resize(header.len().next_multiple_of(4), 0);
        header.extend([0, 0, 0, 0, 0x30, 0]);
        header.extend(language.to_le_bytes());
        header.extend([0; 8]);
        out.extend((data.len() as u32).to_le_bytes());
        out.extend((header.len() as u32 + 8).to_le_bytes());
        out.extend(header);
        out.extend(data);
        out.resize(out.len().next_multiple_of(4), 0);
        out
    };
    write_fixture(t.path("upper.res"), res("A_", 1033, b"upper"));
    write_fixture(t.path("lower.res"), res("a_", 9, b"lower"));
    t.assemble("main", "x86_64-w64-mingw32", ".text\n.globl main\nmain: ret\n");
    let out = Command::new(bald_executable())
        .current_dir(t.dir.path())
        .args(["--no-fork", "-m", "i386pep", "--entry=main", "-o", "r.exe", "main.obj", "upper.res", "lower.res"])
        .output()
        .unwrap();
    assert_ok(&out);
    let rsrc = bald_test_support_pe::pe::pe_section_bytes(&t.path("r.exe"), b".rsrc");
    let word = |at: usize| u32::from_le_bytes(rsrc[at..at + 4].try_into().unwrap()) as usize;
    let half = |at: usize| u16::from_le_bytes(rsrc[at..at + 2].try_into().unwrap());
    let names = word(16 + 4) & 0x7fff_ffff;
    assert_eq!((half(names + 12), half(names + 14)), (2, 0), "an entry for each spelling");
    let spellings = [0, 1].map(|entry| half((word(names + 16 + entry * 8) & 0x7fff_ffff) + 2));
    assert_eq!(spellings, [u16::from(b'A'), u16::from(b'a')], "in the order of a binary search");
}

/// GNU ld has the names of its headers before it reads any file, so it asks no
/// library for one, and gives them and the bounds of its script their value
/// whatever a file defines. LLD does the latter with the bounds of `.data` and
/// `.bss`. Bald let the file's definition count until 2026-12.
#[test]
fn names_of_the_linker_replace_the_ones_of_files() {
    let Some(t) = P::with_extra_tools(&["llvm-ar"]) else { return };
    let triple = "x86_64-w64-mingw32";
    let base = 0x1_4000_0000;
    for (flavor, name, asked, own) in [
        ("ld.bfd", "__ImageBase", false, false),
        ("ld.bfd", "__image_base__", false, false),
        ("ld.bfd", "__subsystem__", false, false),
        ("ld.bfd", "__data_start__", true, false),
        ("ld.bfd", "__bss_end__", true, false),
        ("ld.bfd", "___crt_xc_start__", true, false),
        ("ld.bfd", "etext", true, true),
        ("ld.lld", "__ImageBase", true, true),
        ("ld.lld", "__subsystem__", true, true),
        ("ld.lld", "__data_start__", true, false),
        ("ld.lld", "__bss_end__", true, false),
    ] {
        let main = format!(
            ".text\n.globl main\nmain: ret\n.section .ref,\"dr\"\n.quad {name}\n.data\n.quad 5\n.bss\n.zero 8\n"
        );
        t.assemble("main", triple, &main);
        for binding in [".globl", ".weak"] {
            // These two count instead of a weak definition.
            let own = own && (binding == ".globl" || !matches!(name, "etext" | "__ImageBase"));
            let member = format!("{binding} {name}\n.section .own,\"dr\"\n.quad 1\n{name}: .quad 0x1122334455667788\n");
            t.assemble("member", triple, &member);
            let _ = std::fs::remove_file(t.path("libm.a"));
            run(command_in("llvm-ar", t.path("")).args(["rcs", "libm.a", "member.obj"]));
            for given in ["member.obj", "libm.a"] {
                let case = format!("{flavor}, {binding} {name} in {given}");
                run(uncached_in(bald_executable(), t.path("")).args([
                    "-flavor",
                    flavor,
                    "--no-fork",
                    "-m",
                    "i386pep",
                    "-e",
                    "main",
                    "-o",
                    "o.exe",
                    "main.obj",
                    given,
                ]));
                let exe = t.path("o.exe");
                let loaded = bald_test_support_pe::pe::pe_has_section(&exe, b".own");
                assert_eq!(loaded, given == "member.obj" || asked, "{case}");
                let value = bald_test_support_pe::pe::pe_section_bytes(&exe, b".ref")[..8].try_into().unwrap();
                let value = u64::from_le_bytes(value);
                let file = loaded.then(|| base + bald_test_support_pe::pe::pe_section(&exe, b".own").0 + 8);
                assert_eq!(Some(value) == file, own, "{case}: {value:#x}");
                match name {
                    "__ImageBase" | "__image_base__" if !own => assert_eq!(value, base, "{case}"),
                    "__subsystem__" if !own => assert_eq!(value, 3, "{case}"),
                    _ => {}
                }
            }
        }
    }
    // Only `--defsym` can set a header's name.
    t.assemble("main", triple, ".text\n.globl main\nmain: ret\n.section .ref,\"dr\"\n.quad __subsystem__\n");
    run(uncached_in(bald_executable(), t.path(""))
        .args(["-flavor", "ld.bfd", "--no-fork", "-m", "i386pep", "-e", "main", "-o", "o.exe", "main.obj"])
        .args(["--defsym", "__subsystem__=0x77"]));
    assert_eq!(bald_test_support_pe::pe::pe_section_bytes(&t.path("o.exe"), b".ref")[0], 0x77);
}
