use bald_test_support_base::bald_as;
use bald_test_support_base::elf_tools::{available, readelf};
use bald_test_support_drivers::write_fixture;
use bald_test_support_elf::elf_harness::bald_ld;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_lld::{Flavor, reference_lld, reference_lld_path};
use std::{path::Path, process::Command};

fn success(command: &mut Command) -> String {
    let output = command.output().unwrap();
    assert!(output.status.success(), "{command:?}: {}", String::from_utf8_lossy(&output.stderr));
    String::from_utf8_lossy(&output.stdout).into_owned()
}

#[test]
fn indirect_search_paths_and_dynamic_tags() {
    skip_unless!(["clang", readelf()].into_iter().all(available), "skipping: ELF LLVM tools unavailable");
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    for directory in ["good", "bad"] {
        std::fs::create_dir(root.join(directory)).unwrap();
    }
    let compile = |name: &str, source: &str| compile_pic(root, name, source);
    let child = compile("child", "int child(void) { return 42; }");
    let wrong = compile("wrong", "int wrong(void) { return 1; }");
    let parent = compile("parent", "int child(void); int parent(void) { return child(); }");
    let main = compile("main", "int parent(void); void _start(void) { parent(); }");
    for (directory, object) in [("good", &child), ("bad", &wrong)] {
        success(
            reference_lld(Flavor::LdLld)
                .args(["-shared", "-soname", "libchild.so", "-o"])
                .arg(root.join(directory).join("libchild.so"))
                .arg(object),
        );
    }
    let library = root.join("libparent.so");
    success(
        reference_lld(Flavor::LdLld)
            .args(["-shared", "-soname", "libparent.so", "-o"])
            .arg(&library)
            .arg(parent)
            .arg(root.join("good/libchild.so")),
    );
    let link = |linker: &Path, extra: &[String]| {
        let mut command = Command::new(linker);
        command
            .args(["-m", "elf_x86_64", "--no-allow-shlib-undefined"])
            .arg("-o")
            .arg(root.join("out"))
            .arg(&main)
            .arg(&library)
            .args(extra);
        command
    };
    let good = root.join("good").display().to_string();
    let bad = root.join("bad").display().to_string();
    let lld = reference_lld_path(Flavor::LdLld);
    let bfd = bald_test_support_base::bald_bfd_executable();
    let mut linkers = vec![bfd.as_path(), &lld];
    if cfg!(target_os = "linux") && Command::new("ld.bfd").arg("--version").output().is_ok() {
        linkers.push(Path::new("ld.bfd"));
    }
    // Host directory lists use the host's separator, as in GNU ld: `;` on
    // Windows, where a drive letter holds a colon.
    let separator = if cfg!(windows) { ';' } else { ':' };
    for linker in linkers {
        // Mold/LLD compatibility: unavailable dependencies leave the closure
        // incomplete. GNU ld alone rejects this baseline.
        if linker == Path::new("ld.bfd") {
            assert!(!link(linker, &[]).output().unwrap().status.success(), "baseline unexpectedly passed: {linker:?}");
        }
        for flags in [
            vec!["-rpath-link".into(), good.clone()],
            vec![format!("--rpath-link={}{separator}{good}", root.join("missing").display())],
            vec!["--rpath-link".into(), root.join("missing").display().to_string(), format!("-rpath-link={good}")],
        ] {
            success(&mut link(linker, &flags));
            let tags = success(Command::new(readelf()).arg("-d").arg(root.join("out")));
            assert!(tags.contains("libparent.so"));
            assert!(!tags.contains("libchild.so") && !tags.contains("RPATH") && !tags.contains("RUNPATH"), "{tags}");
        }
        // The first existing dependency wins; a later directory must not
        // replace it merely because it would satisfy more symbols.
        if linker != lld {
            assert!(!link(linker, &[format!("-rpath-link={bad}{separator}{good}")]).output().unwrap().status.success());
        }
        assert!(!link(linker, &[format!("-rpath-link={good}"), "-lchild".into()]).output().unwrap().status.success());
        for (flags, expected, absent) in [
            (vec!["--disable-new-dtags"], "(RPATH)", "(RUNPATH)"),
            (vec!["--enable-new-dtags"], "(RUNPATH)", "(RPATH)"),
            (vec!["--enable-new-dtags", "--disable-new-dtags"], "(RPATH)", "(RUNPATH)"),
            (vec!["--disable-new-dtags", "--enable-new-dtags"], "(RUNPATH)", "(RPATH)"),
        ] {
            let mut flags: Vec<String> = flags.into_iter().map(str::to_owned).collect();
            flags.extend([format!("-rpath-link={good}"), "-rpath=$ORIGIN/runtime".into()]);
            success(&mut link(linker, &flags));
            let tags = success(Command::new(readelf()).arg("-d").arg(root.join("out")));
            assert!(tags.contains(expected) && !tags.contains(absent) && tags.contains("$ORIGIN/runtime"), "{tags}");
        }
    }
    // A reproducer must use the archived dependency search tree, even after
    // the original libraries disappear.
    let archive = root.join("repro.tar");
    success(&mut link(
        bald_test_support_base::bald_bfd_executable().as_path(),
        &[format!("-rpath-link={good}"), format!("--reproduce={}", archive.display())],
    ));
    success(Command::new("tar").arg("-xf").arg(&archive).arg("-C").arg(root));
    std::fs::rename(root.join("good"), root.join("original-good")).unwrap();
    std::fs::rename(&library, root.join("original-parent.so")).unwrap();
    success(bald_ld().current_dir(root.join("repro")).arg("@response.txt"));
}

/// A negative answer from a shared directory listing must invalidate a
/// warm link just like an individual failed open. A listed symlink still
/// needs a probe, whether its target exists or not.
#[cfg(target_os = "linux")]
#[test]
fn indirect_search_notices_an_earlier_library_after_many_misses() {
    skip_unless!(available("clang"), "skipping: clang unavailable");
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    std::fs::create_dir(root.join("early")).unwrap();
    std::fs::create_dir(root.join("late")).unwrap();

    let filler = compile_pic(root, "empty", "");
    let provider = compile_pic(root, "provider", "void provided(void) {}");
    let parent = compile_pic(root, "parent", "void provided(void); void parent(void) { provided(); }");
    let main = compile_pic(root, "main", "void parent(void); void _start(void) { parent(); }");
    let mut indirect = Vec::new();
    for i in 0..=10 {
        let soname = format!("libchild{i}.so");
        let path = root.join("late").join(&soname);
        let object = if i == 10 { &provider } else { &filler };
        success(reference_lld(Flavor::LdLld).args(["-shared", "-soname", &soname, "-o"]).arg(&path).arg(object));
        indirect.push(path);
    }
    let wrong = root.join("wrong.so");
    success(reference_lld(Flavor::LdLld).args(["-shared", "-soname", "libchild10.so", "-o"]).arg(&wrong).arg(&filler));
    let library = root.join("libparent.so");
    success(
        reference_lld(Flavor::LdLld)
            .args(["-shared", "-soname", "libparent.so", "-o"])
            .arg(&library)
            .arg(parent)
            .arg("--no-as-needed")
            .args(&indirect),
    );
    let link = || {
        let mut command = Command::new(bald_test_support_base::bald_bfd_executable());
        command
            .current_dir(root)
            .env("BALD_CACHE", root.join("cache"))
            .args(["--no-fork", "--no-allow-shlib-undefined", "-rpath-link=early:late", "-o", "out"])
            .arg(&main)
            .arg(&library);
        command
    };
    success(&mut link());
    success(&mut link());
    let first = root.join("early/libchild10.so");
    let reject = || {
        let output = link().output().unwrap();
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success() && error.contains("provided"), "{error}");
    };
    std::fs::copy(&wrong, &first).unwrap();
    reject();
    std::fs::remove_file(&first).unwrap();
    std::os::unix::fs::symlink("target", &first).unwrap();
    success(&mut link());
    std::fs::copy(&wrong, root.join("early/target")).unwrap();
    reject();
}

/// As in GNU ld, `-l` passes over a library built for another target (an
/// archive by its first object) and keeps searching.
#[test]
fn search_skips_incompatible_libraries() {
    skip_unless!(["clang", "llvm-ar"].into_iter().all(available), "skipping: ELF LLVM tools unavailable");
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let compile = |name: &str, target: &str, source: &str| {
        let src = root.join(format!("{name}.c"));
        let obj = root.join(format!("{name}.o"));
        std::fs::write(&src, source).unwrap();
        success(
            Command::new("clang").arg(format!("--target={target}")).args(["-fPIC", "-c"]).arg(src).arg("-o").arg(&obj),
        );
        obj
    };
    let main = "int foo(void); void _start(void) { foo(); }";
    let foo = "int foo(void) { return 1; }";
    let (main32, main64) = (compile("main32", "i386-linux-gnu", main), compile("main64", "x86_64-linux-gnu", main));
    let (foo32, foo64) = (compile("foo32", "i386-linux-gnu", foo), compile("foo64", "x86_64-linux-gnu", foo));
    // With an incompatible object passed directly, GNU ld still writes
    // its dependency rule. LLD stops at the architecture check.
    for (mut linker, writes_deps) in [(bald_ld(), true), (Command::new(bald_as(root, "ld.lld")), false)] {
        std::fs::write(root.join("out.d"), "old\n").unwrap();
        let output = linker
            .current_dir(root)
            .args(["--no-fork", "-o", "out", "--dependency-file=out.d", "main64.o", "foo32.o"])
            .output()
            .unwrap();
        assert!(!output.status.success());
        let rule = std::fs::read_to_string(root.join("out.d")).unwrap();
        if writes_deps {
            assert!(rule.starts_with("out:") && rule.contains("main64.o") && rule.contains("foo32.o"), "{rule}");
        } else {
            assert_eq!(rule, "old\n");
        }
    }
    // l32 holds both kinds of 32-bit library, l64 a 64-bit archive only.
    for directory in ["l32", "l64"] {
        std::fs::create_dir(root.join(directory)).unwrap();
    }
    success(
        reference_lld(Flavor::LdLld)
            .args(["-m", "elf_i386", "-shared", "-o"])
            .arg(root.join("l32/libfoo.so"))
            .arg(&foo32),
    );
    for (archive, object) in [("l32/libfoo.a", &foo32), ("l64/libfoo.a", &foo64)] {
        success(Command::new("llvm-ar").arg("rcs").arg(root.join(archive)).arg(object));
    }
    let (l32, l64) = (root.join("l32"), root.join("l64"));
    for (main, dirs, library, skipped) in [
        (&main64, [&l32, &l64], "-lfoo", &["l32/libfoo.so", "l32/libfoo.a"][..]),
        (&main64, [&l32, &l64], "-l:libfoo.a", &["l32/libfoo.a"]),
        (&main32, [&l64, &l32], "-lfoo", &["l64/libfoo.a"]),
    ] {
        // GNU mode links for the host's x86-64 emulation unless told otherwise.
        let emulation: &[&str] = if main == &main32 { &["-m", "elf_i386"] } else { &[] };
        let output = bald_ld()
            .args(["--no-fork", "-o"])
            .arg(root.join("out"))
            .arg("--dependency-file")
            .arg(root.join("out.d"))
            .args(emulation)
            .arg(main)
            .args(dirs.map(|dir| format!("-L{}", dir.display())))
            .arg(library)
            .env("BALD_CACHE", "0")
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{library}: {stderr}");
        let deps = std::fs::read_to_string(root.join("out.d")).unwrap();
        for skipped in skipped {
            // GNU ld puts `/` between the directory as given and the name.
            let (dir, name) = skipped.split_once('/').unwrap();
            let path = format!("{}/{name}", root.join(dir).display());
            assert!(stderr.contains(&format!("skipping incompatible {path} when searching for {library}")), "{stderr}");
            // Replacing an incompatible library can change which input wins.
            assert!(deps.lines().any(|l| l.ends_with(&format!("{skipped}:"))), "{deps}");
        }
    }
    // GNU ld's --no-warn-search-mismatch still skips them, without a word.
    let output = bald_ld()
        .args(["--no-fork", "--no-warn-search-mismatch", "-o"])
        .arg(root.join("out"))
        .arg(&main64)
        .args([&l32, &l64].map(|dir| format!("-L{}", dir.display())))
        .arg("-lfoo")
        .env("BALD_CACHE", "0")
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success() && !stderr.contains("skipping incompatible"), "{stderr}");
}

/// GNU ld 2.44 searches for a script's `INPUT(a.o)` as for `-l`: it passes
/// over a 32-bit `./a.o` and takes `-Lfoo`'s 64-bit `a.o`, whether the script
/// comes before or after the object that sets the target (mold's
/// arch-x86_64-incompatible-libs-linker-script2 test).
#[test]
fn script_input_search_skips_an_incompatible_object() {
    skip_unless!(["clang", readelf()].into_iter().all(available), "skipping: ELF LLVM tools unavailable");
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    std::fs::create_dir(root.join("foo")).unwrap();
    let compile = |obj: &str, target: &str, source: &str| {
        std::fs::write(root.join("src.c"), source).unwrap();
        success(
            Command::new("clang").arg(format!("--target={target}")).args(["-c", "src.c", "-o", obj]).current_dir(root),
        );
    };
    compile("a.o", "i386-linux-gnu", "char hello[] = \"32\";");
    compile("foo/a.o", "x86_64-linux-gnu", "char hello[] = \"64\";");
    compile("c.o", "x86_64-linux-gnu", "extern char hello[]; char *p = hello;");
    std::fs::write(root.join("d.script"), "INPUT(a.o)\n").unwrap();
    let skipped = Path::new(".").join("a.o");
    let warning = format!("skipping incompatible {} when searching for a.o", skipped.display());
    for inputs in [["d.script", "c.o"], ["c.o", "d.script"]] {
        let output =
            bald_ld().args(["--no-fork", "-r", "-o", "e.o", "-Lfoo"]).args(inputs).current_dir(root).output().unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{inputs:?}: {stderr}");
        assert!(stderr.contains(&warning), "{inputs:?}: {stderr}");
        let symbols = success(Command::new(readelf()).args(["-sW", "e.o"]).current_dir(root));
        assert!(
            symbols.lines().any(|line| line.contains("OBJECT  GLOBAL DEFAULT") && line.ends_with(" hello")),
            "{symbols}"
        );
    }
}

/// A shared library named directly, or by a script, under a positional
/// `-Bstatic` is refused as GNU ld and lld refuse it, not linked dynamically.
#[test]
fn bstatic_refuses_a_named_shared_library() {
    skip_unless!(["clang", readelf()].into_iter().all(available), "skipping: ELF LLVM tools unavailable");
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let compile = |name: &str, source: &str| compile_pic(root, name, source);
    let main = compile("main", "int foo(void); void _start(void) { foo(); }");
    let foo = compile("foo", "int foo(void) { return 1; }");
    let library = root.join("libfoo.so");
    success(reference_lld(Flavor::LdLld).args(["-shared", "-o"]).arg(&library).arg(&foo));
    let script = write_fixture(root.join("foo.ld"), format!("INPUT({})\n", library.display()));
    let link = |flags: &[&str], input: &Path| {
        bald_ld()
            .args(["--no-fork", "-o"])
            .arg(root.join("out"))
            .arg(&main)
            .args(flags)
            .arg(input)
            .env("BALD_CACHE", "0")
            .output()
            .unwrap()
    };
    for input in [&library, &script] {
        let output = link(&["-Bstatic"], input);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success()
                && stderr.contains(&format!("attempted static link of dynamic object `{}`", library.display())),
            "{input:?}: {stderr}"
        );
        let output = link(&["-Bstatic", "-Bdynamic"], input);
        assert!(output.status.success(), "{input:?}");
        // After an input, GNU ld's -static is a positional -Bstatic too:
        // refused under it, linked dynamically after a -Bdynamic ends it.
        let output = link(&["-static"], input);
        assert!(!output.status.success(), "{input:?}");
        let output = link(&["-static", "-Bdynamic"], input);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{input:?}: {stderr}");
        let dynamic = success(Command::new(readelf()).arg("-dW").arg(root.join("out")));
        assert!(dynamic.contains("libfoo.so"), "{input:?}: {dynamic}");
        // Ahead of every input it makes the whole link static, as in GNU ld.
        // Only a long option about the interpreter lifts that.
        for (options, allowed) in [
            (&["-static"][..], false),
            (&["-static", "-I", "/x"], false),
            (&["-I/x", "-static"], false),
            (&["-static", "--no-dynamic-linker", "-I", "/x"], false),
            (&["-static", "-I", "/x", "--no-dynamic-linker"], true),
            (&["-static", "-dynamic-linker", "/x", "-I", "/y"], true),
            (&["-static", "-I", "/x", "--dynamic-linker=/y"], true),
            (&["-static", "-dynamic-linker=/x"], true),
        ] {
            let output = bald_ld()
                .args(["--no-fork", "-o"])
                .arg(root.join("out"))
                .args(options)
                .arg(&main)
                .arg("-Bdynamic")
                .arg(input)
                .env("BALD_CACHE", "0")
                .output()
                .unwrap();
            assert_eq!(output.status.success(), allowed, "{options:?} {input:?}");
        }
    }
}

/// A script's `INPUT(-lfoo)` is searched like the command line's: under the
/// `-Bstatic` in force where the script is read it takes the archive, and a
/// shared library without DT_SONAME is recorded as `libfoo.so`, as GNU ld
/// records it, not by the path the search found.
#[test]
fn script_library_follows_bstatic_and_records_its_name() {
    skip_unless!(["clang", "llvm-ar", readelf()].into_iter().all(available), "skipping: ELF LLVM tools unavailable");
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let lib = root.join("lib");
    std::fs::create_dir(&lib).unwrap();
    let compile = |name: &str, source: &str| compile_pic(root, name, source);
    let main = compile("main", "int real(void); void _start(void) { real(); }");
    let real = compile("real", "int real(void) { return 1; }");
    success(reference_lld(Flavor::LdLld).args(["-shared", "-o"]).arg(lib.join("libreal.so")).arg(&real));
    success(Command::new("llvm-ar").arg("rcs").arg(lib.join("libreal.a")).arg(&real));
    let script = write_fixture(root.join("real.ld"), "INPUT(-lreal)\n");
    for (flags, needed) in [(&[][..], Some("[libreal.so]")), (&["-Bstatic"], None)] {
        let out = root.join("out");
        let output = bald_ld()
            .args(["--no-fork", "-o"])
            .arg(&out)
            .arg(&main)
            .arg(format!("-L{}", lib.display()))
            .args(flags)
            .arg(&script)
            .env("BALD_CACHE", "0")
            .output()
            .unwrap();
        assert!(output.status.success(), "{flags:?}: {}", String::from_utf8_lossy(&output.stderr));
        let tags = success(Command::new(readelf()).arg("-d").arg(&out));
        let recorded =
            tags.lines().find(|line| line.contains("(NEEDED)")).and_then(|line| line.split_whitespace().last());
        assert_eq!(recorded, needed, "{flags:?}: {tags}");
    }
}

fn compile_pic(root: &Path, name: &str, source: &str) -> std::path::PathBuf {
    let src = root.join(format!("{name}.c"));
    let obj = root.join(format!("{name}.o"));
    std::fs::write(&src, source).unwrap();
    success(Command::new("clang").args(["--target=x86_64-linux-gnu", "-fPIC", "-c"]).arg(src).arg("-o").arg(&obj));
    obj
}

/// Run as GNU ld, `LD_RUN_PATH` is the run path of an output with no
/// `-rpath`, as written (checked against ld.bfd 2.42); ld.lld ignores it.
/// A cached relink under another value sees the change.
#[test]
fn ld_run_path_is_the_run_path_without_rpath() {
    skip_unless!(["clang", readelf()].into_iter().all(available), "skipping: ELF LLVM tools unavailable");
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let object = compile_pic(root, "f", "int f(void) { return 1; }");
    let lld = bald_as(root, "ld.lld");
    let tags = |linker: &Path, run_path: Option<&str>, flags: &[&str]| {
        let mut command = Command::new(linker);
        command.env_remove("LD_RUN_PATH").current_dir(root);
        if let Some(value) = run_path {
            command.env("LD_RUN_PATH", value);
        }
        success(command.args(["-shared", "-o", "g.so"]).arg(&object).args(flags));
        success(Command::new(readelf()).arg("-d").arg(root.join("g.so")))
    };
    let bald = bald_test_support_base::bald_bfd_executable();
    let mut linkers = vec![bald.as_path()];
    if cfg!(target_os = "linux") && Command::new("ld.bfd").arg("--version").output().is_ok() {
        linkers.push(Path::new("ld.bfd"));
    }
    for linker in linkers {
        let run_path = tags(linker, Some("/xx:$ORIGIN/yy"), &[]);
        assert!(run_path.contains("(RUNPATH)") && run_path.contains("[/xx:$ORIGIN/yy]"), "{run_path}");
        // The relink cache is not fooled by the changed variable.
        let run_path = tags(linker, Some("/zz"), &[]);
        assert!(run_path.contains("[/zz]") && !run_path.contains("/xx"), "{run_path}");
        let rpath = tags(linker, Some("/xx"), &["--disable-new-dtags"]);
        assert!(rpath.contains("(RPATH)") && rpath.contains("[/xx]"), "{rpath}");
        let option = tags(linker, Some("/xx"), &["-rpath", "/opt"]);
        assert!(option.contains("[/opt]") && !option.contains("/xx"), "{option}");
        let none = tags(linker, None, &[]);
        assert!(!none.contains("RUNPATH") && !none.contains("RPATH"), "{none}");
    }
    let lld_tags = tags(&lld, Some("/xx"), &[]);
    assert!(!lld_tags.contains("RUNPATH") && !lld_tags.contains("/xx"), "{lld_tags}");
}
