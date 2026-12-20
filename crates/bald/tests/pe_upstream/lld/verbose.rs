//! What lld-link reports under `/verbose` and in its warnings, which Bald
//! reports too, in its own words. The upstream ports that match lld-link's
//! wording stay ignored; these check the information.

use crate::run::{Case, cmd};

/// The link's merged output, linked with `args` (expected to succeed).
fn report(test: &mut Case, args: &[&str]) -> String {
    test.link_log(args);
    String::from_utf8_lossy(&test.read("%t.log")).into_owned()
}

/// The link's standard error, linked with `args` (expected to succeed).
fn warnings(test: &mut Case, args: &[&str]) -> String {
    let mut command = vec!["lld-link"];
    command.extend(args);
    test.run(&[cmd(&command).error("%t.err")]);
    String::from_utf8_lossy(&test.read("%t.err")).into_owned()
}

/// Whether some line of `text` starts with `start` and ends with `end`.
fn has_line(text: &str, start: &str, end: &str) -> bool {
    text.lines().any(|line| line.starts_with(start) && line.ends_with(end))
}

#[track_caller]
fn assert_line(text: &str, start: &str, end: &str) {
    assert!(has_line(text, start, end), "no line `{start}...{end}` in:\n{text}");
}

#[track_caller]
fn assert_no_line(text: &str, start: &str, end: &str) {
    assert!(!has_line(text, start, end), "unexpected line `{start}...{end}` in:\n{text}");
}

/// ICF names the section it keeps and each it folds into it, unless
/// `/opt:noicf`, `/debug` or `/opt:noref` turns folding off.
#[test]
fn verbose_reports_folded_sections() {
    let Some(mut test) = Case::start("COFF/icf-simple.test", &[], &[]) else { return };
    test.exec(&["yaml2obj", "%s", "-o", "%t.obj"]);
    let common = ["/entry:foo", "/out:%t.exe", "/subsystem:console", "/include:bar", "/verbose", "%t.obj"];
    for extra in [&["/opt:icf"][..], &[], &["/debug", "/opt:ref"]] {
        let log = report(&mut test, &[extra, &common[..]].concat());
        assert_line(&log, "bald: selected section ", ":(.text$mn) defining foo");
        assert_line(&log, "bald:   removing identical section ", ":(.text$mn) defining bar");
    }
    for extra in [&["/opt:noicf"][..], &["/opt:noref,noicf"], &["/debug"], &["/opt:noref"]] {
        let log = report(&mut test, &[extra, &common[..]].concat());
        assert_no_line(&log, "bald:   removing identical section ", "");
    }
}

/// ICF folds code whose relocations form cycles, with associative sections
/// and in executable COMDATs with a local leader; it folds no writable data
/// and no section a local symbol defines differently.
#[test]
fn verbose_reports_what_folding_covers() {
    let args = ["/entry:foo", "/out:%t.exe", "/subsystem:console", "/include:bar", "/verbose", "%t.obj"];
    for (source, extra, folds) in [
        ("COFF/icf-circular.test", &[][..], true),
        ("COFF/icf-circular2.test", &[], true),
        ("COFF/icf-associative.test", &["/opt:icf", "/debug"], true),
        ("COFF/icf-data.test", &[], false),
    ] {
        let Some(mut test) = Case::start(source, &[], &[]) else { return };
        test.exec(&["yaml2obj", "%s", "-o", "%t.obj"]);
        let log = report(&mut test, &[extra, &args[..]].concat());
        assert_eq!(has_line(&log, "bald: selected section ", " defining foo"), folds, "{source}:\n{log}");
        assert_eq!(has_line(&log, "bald:   removing identical section ", " defining bar"), folds, "{source}:\n{log}");
    }

    let Some(mut test) = Case::start("COFF/icf-executable.s", &["x86"], &[]) else { return };
    test.exec(&["llvm-mc", "-triple=x86_64-windows-msvc", "%s", "-filetype=obj", "-o", "%t.obj"]);
    let log = report(&mut test, &["-entry:main", "%t.obj", "-out:%t.exe", "-verbose"]);
    // Its leader is local; Bald names the section by its external symbol.
    assert_line(&log, "bald: selected section ", ":(.text) defining main");
    assert_line(&log, "bald:   removing identical section ", ":(.text) defining f2");

    let Some(mut test) = Case::start("COFF/icf-local.test", &[], &[]) else { return };
    test.exec(&["yaml2obj", "%s", "-o", "%t1.obj"]);
    test.run(&[cmd(&["sed", "s/foo/main/", "%s"]), cmd(&["yaml2obj"]).output("%t2.obj")]);
    let log =
        report(&mut test, &["/out:%t.exe", "/entry:main", "/subsystem:console", "/verbose", "%t1.obj", "%t2.obj"]);
    assert_no_line(&log, "bald:   removing identical section ", "");
}

/// Each group of sections safe ICF may fold, under the one it keeps: none
/// whose address is taken, unless they are read-only data.
#[test]
fn verbose_reports_safe_folding_groups() {
    let Some(mut test) = Case::start("COFF/icf-safe.s", &["x86"], &[]) else { return };
    test.exec(&["llvm-mc", "-filetype=obj", "-triple=x86_64-pc-win32", "%s", "-o", "%t1.obj"]);
    test.exec(&["llvm-mc", "-filetype=obj", "-triple=x86_64-pc-win32", "%S/Inputs/icf-safe.s", "-o", "%t2.obj"]);
    let inputs = ["/dll", "/noentry", "/out:%t.dll", "/verbose", "%t1.obj", "%t2.obj"];
    let groups = |log: &str| {
        let mut groups: Vec<Vec<String>> = Vec::new();
        for line in log.lines() {
            let symbol = || line.rsplit(" defining ").next().unwrap().to_owned();
            if line.starts_with("bald: selected section ") {
                groups.push(vec![symbol()]);
            } else if line.starts_with("bald:   removing identical section ") {
                groups.last_mut().unwrap().push(symbol());
            }
        }
        groups.sort();
        groups
    };
    let log = report(&mut test, &[&["/opt:noref,icf"][..], &inputs].concat());
    assert_eq!(groups(&log), [vec!["f1", "f2", "f3", "f4"], vec!["g3", "g4"]], "{log}");
    let log = report(&mut test, &[&["/opt:noref,safeicf"][..], &inputs].concat());
    assert_eq!(groups(&log), [vec!["f3", "f4"], vec!["g3", "g4"]], "{log}");
    let log = report(&mut test, &[&["/opt:noref,icf", "/export:g3", "/export:g4"][..], &inputs].concat());
    assert!(groups(&log).iter().all(|group| !group.contains(&"g3".to_owned())), "{log}");
}

/// Collection names each COMDAT no root reaches; `/include` and
/// `/includeglob` make roots, and `/debug` without `/opt:ref` collects none.
#[test]
fn verbose_reports_unused_sections() {
    let Some(mut test) = Case::start("COFF/include.test", &[], &[]) else { return };
    test.exec(&["yaml2obj", "%s", "-o", "%t.obj"]);
    let unused = "bald: removing unused section ";
    let log = report(&mut test, &["/out:%t.exe", "/entry:main", "%t.obj", "/verbose"]);
    for name in ["unused", "glob_match1", "glob_match2"] {
        assert_line(&log, unused, &format!(":(.text$mn) defining {name}"));
    }
    assert_no_line(&log, unused, " defining used");
    let log = report(&mut test, &["/out:%t.exe", "/entry:main", "%t.obj", "/verbose", "/include:unused"]);
    assert_no_line(&log, unused, " defining unused");
    let log = report(&mut test, &["/out:%t.exe", "/entry:main", "%t.obj", "/verbose", "/includeglob:glob_*"]);
    assert_no_line(&log, unused, " defining glob_match1");
    assert_no_line(&log, unused, " defining glob_match2");

    let Some(mut test) = Case::start("COFF/opt.test", &[], &[]) else { return };
    test.exec(&["yaml2obj", "%s", "-o", "%t.obj"]);
    for (args, collects) in [
        (&["/verbose"][..], true),
        (&["/debug", "/verbose"], false),
        (&["/profile", "/debug", "/verbose"], true),
        (&["/opt:ref", "/debug", "/verbose"], true),
        (&["/verbose", "/opt:noref", "/profile"], false),
    ] {
        let log = report(&mut test, &[&["/out:%t.exe", "/entry:main", "%t.obj"][..], args].concat());
        assert_eq!(has_line(&log, unused, " defining unused"), collects, "{args:?}:\n{log}");
    }
}

/// Each input opened, each archive member loaded with the name that pulled
/// it in, and each object's directives.
#[test]
fn verbose_reports_inputs_members_and_directives() {
    let Some(mut test) = Case::start("COFF/include2.test", &[], &[]) else { return };
    for (yaml, object) in [("include1a", "%t1"), ("include1b", "%t2"), ("include1c", "%t3"), ("include1d", "%t4")] {
        test.exec(&["yaml2obj", &format!("%p/Inputs/{yaml}.yaml"), "-o", &format!("{object}.obj")]);
    }
    for n in 2..=4 {
        test.exec(&["llvm-ar", "cru", &format!("%t{n}.lib"), &format!("%t{n}.obj")]);
    }
    let log =
        report(&mut test, &["/out:%t.exe", "/entry:main", "%t1.obj", "%t2.lib", "%t3.lib", "%t4.lib", "/verbose"]);
    for input in ["include2.test.tmp1.obj", "include2.test.tmp2.lib", "include2.test.tmp3.lib"] {
        assert_line(&log, "bald: attempt to open ", &format!("{input} succeeded"));
    }
    assert_line(&log, "bald: loaded ", "include2.test.tmp2.lib(include2.test.tmp2.obj) for foo");
    assert_line(&log, "bald: loaded ", "include2.test.tmp3.lib(include2.test.tmp3.obj) for bar");
    assert_no_line(&log, "bald: loaded ", "include2.test.tmp4.obj) for baz");
    assert_line(&log, "bald: directives in ", "include2.test.tmp1.obj: /include:foo");
    assert_line(&log, "bald: directives in ", "include2.test.tmp2.lib(include2.test.tmp2.obj): /include:bar");
    // A member is reported once, though later rounds select it again.
    assert_eq!(log.matches("include2.test.tmp2.obj) for ").count(), 1, "{log}");
    let args =
        ["/out:%t.exe", "/entry:main", "%t1.obj", "%t2.lib", "%t3.lib", "%t4.lib", "/includeglob:baz", "/verbose"];
    let log = report(&mut test, &args);
    assert_line(&log, "bald: loaded ", "include2.test.tmp4.lib(include2.test.tmp4.obj) for baz");

    let Some(mut test) = Case::start("COFF/common-replacement.s", &["x86"], &[]) else { return };
    test.exec(&["llvm-mc", "-triple=x86_64-windows-gnu", "%s", "-filetype=obj", "-o", "%t1.obj"]);
    test.exec(&[
        "llvm-mc",
        "-triple=x86_64-windows-gnu",
        "%S/Inputs/common-replacement.s",
        "-filetype=obj",
        "-o",
        "%t2.obj",
    ]);
    let log = report(&mut test, &["-lldmingw", "-entry:main", "%t1.obj", "%t2.obj", "-out:%t.exe", "-verbose"]);
    assert_line(&log, "bald: directives in ", "common-replacement.s.tmp1.obj: -aligncomm:\"foo\",2");
    assert!(!log.contains("<command line>"), "{log}");
}

/// The library search reports the copy it opens: `/libpath` before `LIB`.
#[test]
fn verbose_reports_searched_libraries() {
    let Some(mut test) = Case::start("COFF/libpath.test", &[], &[]) else { return };
    test.exec(&["mkdir", "-p", "%t/a", "%t/b"]);
    test.exec(&["cp", "%p/Inputs/std64.lib", "%t/a/"]);
    test.exec(&["cp", "%p/Inputs/std64.lib", "%t/b/"]);
    let args = ["/out:%t.exe", "/entry:main", "/verbose", "std64.lib", "/subsystem:console", "%p/Inputs/hello64.obj"];
    let log = report(&mut test, &[&args[..], &["/libpath:%t/b", "/libpath:%t/a"]].concat());
    assert_line(&log, "bald: attempt to open ", "/b/std64.lib succeeded");
    assert_no_line(&log, "bald: attempt to open ", "/a/std64.lib succeeded");
    assert_line(&log, "bald: loaded ", "/b/std64.lib(std64.dll) for MessageBoxA");
}

/// The CRT entry point the link chose from the program's `main`.
#[test]
fn verbose_reports_inferred_entry_point() {
    for (source, triple_args, entry) in [
        ("COFF/entry-inference3.test", &[][..], "mainCRTStartup"),
        ("COFF/entry-inference332.test", &["-safeseh:no"][..], "_mainCRTStartup"),
    ] {
        let Some(mut test) = Case::start(source, &[], &[]) else { return };
        test.run(&[cmd(&["sed", "-e", &format!("s/ENTRYNAME/{entry}/"), "%s"]), cmd(&["yaml2obj"]).output("%t.obj")]);
        let args = ["/subsystem:console", "/out:%t.exe", "%t.obj", "/verbose", "/nodefaultlib"];
        let log = report(&mut test, &[triple_args, &args[..]].concat());
        assert_line(&log, "bald: inferred entry point ", entry);
        if triple_args.is_empty() {
            let log = report(&mut test, &[&args[..], &["/entry:mainCRTStartup"]].concat());
            assert_no_line(&log, "bald: inferred entry point ", "");
        }
    }
}

/// Auto-import names each variable it imports and the DLL it comes from.
#[test]
fn verbose_reports_automatic_imports() {
    let Some(mut test) = Case::start("COFF/link-dll.s", &["x86"], &[]) else { return };
    test.exec(&["split-file", "%s", "%t.dir"]);
    test.exec(&["llvm-mc", "-filetype=obj", "-triple=x86_64-windows-gnu", "%t.dir/lib.s", "-o", "%t.lib.o"]);
    test.link(&["-noentry", "-dll", "-def:%t.dir/lib.def", "%t.lib.o", "-out:%t.lib.dll", "-implib:%t.implib.lib"]);
    test.exec(&["llvm-mc", "-filetype=obj", "-triple=x86_64-windows-gnu", "%t.dir/main.s", "-o", "%t.main.o"]);
    let log =
        report(&mut test, &["-lldmingw", "%t.main.o", "-out:%t.main.exe", "%t.lib.dll", "-opt:noref", "-verbose"]);
    assert_line(&log, "bald: automatically importing variable from ", "link-dll.s.tmp.lib.dll");
    assert_no_line(&log, "bald: automatically importing func2", "");
}

/// CodeView lld-link skips with a warning: a `.debug$S` section of another
/// signature, a subsection of an unknown kind, and an empty symbols one.
#[test]
fn skipped_codeview_warns() {
    let Some(mut test) = Case::start("COFF/allow-unknown-debug-info.test", &[], &[]) else { return };
    test.exec(&["yaml2obj", "%s", "-o", "%t.obj"]);
    let text = warnings(&mut test, &["-safeseh:no", "/dll", "/noentry", "/debug", "%t.obj", "/out:%t.dll"]);
    assert_line(&text, "bald: warning: ", ".obj: ignoring a .debug$S section of unknown signature 0x1");

    let Some(mut test) = Case::start("COFF/pdb-unknown-subsection.s", &["x86"], &[]) else { return };
    test.exec(&["llvm-mc", "-triple=i386-pc-win32", "-filetype=obj", "-o", "%t.obj", "%s"]);
    let args = ["-safeseh:no", "-subsystem:console", "-debug", "-nodefaultlib", "-entry:foo", "-out:%t.exe"];
    let text = warnings(&mut test, &[&args[..], &["-pdb:%t.pdb", "%t.obj"]].concat());
    assert_line(&text, "bald: warning: ", ".obj: ignoring a CodeView subsection of unknown kind 0x1ff");
    assert_eq!(text.matches("unknown kind").count(), 1, "{text}");

    let Some(mut test) = Case::start("COFF/empty-subsection.s", &["x86"], &[]) else { return };
    test.exec(&["llvm-mc", "-triple=x86_64-windows-msvc", "-filetype=obj", "-o", "%t.obj", "%s"]);
    let text = warnings(&mut test, &["/entry:main", "/debug", "/out:%t.exe", "%t.obj"]);
    assert_line(&text, "bald: warning: ", ".obj: ignoring an empty CodeView symbols subsection");
}

/// Exporting a deleting destructor, from the command line, a `.def` file or
/// a directive, warns with its demangled name.
#[test]
fn exported_deleting_destructor_warns() {
    let Some(mut test) = Case::start("COFF/export-deleting-dtor.s", &["x86"], &[]) else { return };
    let mc = ["llvm-mc", "-triple=x86_64-windows-msvc", "%s", "-filetype=obj"];
    test.exec(&[&mc[..], &["-defsym", "drectve=0", "-o", "%t.obj"]].concat());
    test.exec(&[&mc[..], &["-defsym", "drectve=1", "-o", "%t.drectve.obj"]].concat());
    test.run(&[cmd(&["echo", "EXPORTS  ??_GFoo@@UEAAPEAXI@Z"]).output("%t.def")]);
    for args in [
        &["%t.obj", "-export:??_GFoo@@UEAAPEAXI@Z", "-out:%t.1.dll"][..],
        &["%t.obj", "-def:%t.def", "-out:%t.2.dll"],
        &["%t.drectve.obj", "-out:%t.3.dll"],
    ] {
        let text = warnings(&mut test, &[args, &["-entry:dllmain", "-dll"]].concat());
        assert_line(
            &text,
            "bald: warning: exporting the deleting destructor ",
            "Foo::`scalar deleting dtor'(unsigned int) (??_GFoo@@UEAAPEAXI@Z)",
        );
    }
}

/// lld-link's `.eh_frame`, like DWARF, keeps nothing alive under /opt:ref:
/// the functions only its FDEs name are removed, and the link succeeds.
#[test]
fn eh_frame_keeps_no_section_alive() {
    let unused = "bald: removing unused section ";
    let Some(mut test) = Case::start("COFF/gc-dwarf.s", &["x86"], &[]) else { return };
    test.exec(&["llvm-mc", "-triple=x86_64-windows-msvc", "%s", "-filetype=obj", "-o", "%t.obj"]);
    let log = report(&mut test, &["-out:%t.exe", "-opt:ref", "-entry:main", "%t.obj", "-verbose"]);
    assert_line(&log, unused, ":(.text) defining unused1");
    assert_line(&log, unused, ":(.text) defining unused2");
    assert_no_line(&log, unused, " defining used");
    let Some(mut test) = Case::start("COFF/gc-dwarf-eh.s", &["x86"], &[]) else { return };
    test.exec(&["llvm-mc", "-triple=i686-windows-gnu", "%s", "-filetype=obj", "-o", "%t.obj"]);
    let log = report(&mut test, &["-lldmingw", "-out:%t.exe", "-opt:ref", "-entry:main", "%t.obj", "-verbose"]);
    assert_line(&log, unused, ":(.text) defining _unused");
    assert_no_line(&log, unused, " defining ___gxx_personality_v0");
}
