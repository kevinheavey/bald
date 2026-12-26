use bald_test_support_incremental::{fixture, link, x86_64_asm};

fn warning_lines(log: &str) -> Vec<&str> {
    log.lines().filter(|line| line.contains("warning:")).collect()
}

fn exercise(color: bool) {
    let temp = fixture();
    let dir = temp.path();
    let mut args = vec![
        "-flavor",
        "ld.bfd",
        "--no-fork",
        "--threads=1",
        "--stats",
        "--incremental",
        "--warn-execstack",
        "-e",
        "_start",
        "edit.o",
    ];
    if color {
        args.push("--color-diagnostics=always");
    }
    for value in [7, 8, 9] {
        x86_64_asm(
            dir,
            "edit",
            &format!(
                ".text\n.globl _start\n_start:mov ${value},%edi;mov $60,%eax;syscall\n.section .note.GNU-stack,\"x\",@progbits\n"
            ),
        );
        let changed = link(dir, &args, false);
        assert_eq!(warning_lines(&changed).len(), 1, "{changed}");
        if value != 7 {
            assert!(changed.contains("patch-link:"), "{changed}");
        }
        let null = link(dir, &args, false);
        assert!(null.contains("null-link:"), "{null}");
        assert_eq!(warning_lines(&changed), warning_lines(&null));
        if color {
            assert!(warning_lines(&null)[0].contains("\x1b[1;35m"));
        }
    }
}

#[test]
fn ordinary_layout_warnings_survive_null_and_patch_links() {
    exercise(false);
}

#[test]
fn replay_respects_diagnostic_color_policy() {
    let temp = fixture();
    let dir = temp.path();
    x86_64_asm(dir, "edit", ".text\n.globl _start\n_start:call foo;mov $60,%eax;xor %edi,%edi;syscall\n");
    x86_64_asm(dir, "defs", ".text\n.globl foo\nfoo:ret\n.section .gnu.warning.foo\n.asciz \"use another function\"\n");
    let args = &[
        "-flavor",
        "ld.bfd",
        "--no-fork",
        "--threads=1",
        "--stats",
        "--incremental",
        "--color-diagnostics=always",
        "-e",
        "_start",
        "edit.o",
        "defs.o",
    ];
    let full = link(dir, args, false);
    // GNU's located diagnostic has a colored header and a second warning:
    // line giving the reference site and the text from .gnu.warning.foo.
    let warnings = warning_lines(&full);
    assert_eq!(warnings.len(), 2, "{full}");
    assert!(warnings[0].contains("\x1b[1;35mwarning:"), "{full}");
    assert!(warnings[0].contains("edit.o: in function `_start'"), "{full}");
    assert_eq!(warnings[1], "(.text+0x1): warning: use another function");
    let null = link(dir, args, false);
    assert!(null.contains("null-link:"), "{null}");
    assert_eq!(warnings, warning_lines(&null));
}

/// A module found in the ThinLTO cache skips the backend, and what LLVM's
/// options have it report: a link given one keeps no such cache of its own,
/// nor its output unread, in the formats that take LLVM's options.
#[test]
fn every_thinlto_relink_reports_on_each_module() {
    let clang = |dir: &std::path::Path, target: &str, stem: &str, source: &str| {
        std::fs::write(dir.join(stem).with_extension("c"), source).unwrap();
        let output = std::process::Command::new("clang")
            .current_dir(dir)
            .args([&format!("--target={target}"), "-O1", "-flto=thin", "-c", &format!("{stem}.c")])
            .output();
        output.is_ok_and(|output| output.status.success())
    };
    let formats: [(&str, &str, &[&str], [&str; 2]); 3] = [
        (
            "x86_64-pc-windows-msvc",
            "link",
            &["/entry:start", "/subsystem:console", "/nodefaultlib", "/incremental", "/out:out"],
            ["/mllvm:-time-passes", "/mllvm:-info-output-file=report"],
        ),
        (
            "wasm32-unknown-unknown",
            "wasm",
            &["--no-entry", "--export=start", "--incremental", "-o", "out"],
            ["-mllvm=-time-passes", "-mllvm=-info-output-file=report"],
        ),
        (
            "arm64-apple-macos13",
            "darwin",
            &["-arch", "arm64", "-platform_version", "macos", "13.0", "13.0", "-dylib", "--incremental", "-o", "out"],
            ["-mllvm=-time-passes", "-mllvm=-info-output-file=report"],
        ),
    ];
    for (target, flavor, args, reports) in formats {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        if !clang(dir, target, "f", "int f(int x) { return x * 3; }")
            || !clang(dir, target, "start", "int f(int); int start(void) { return f(4); }")
        {
            continue;
        }
        let link = |reports: &[&str]| {
            let reported = !reports.is_empty();
            let _ = std::fs::remove_file(dir.join("report"));
            // `-mllvm OPTION` where the option is a word of its own.
            let reports = reports.iter().flat_map(|report| match report.strip_prefix("-mllvm=") {
                Some(option) => vec!["-mllvm", option],
                None => vec![*report],
            });
            let mut command = std::process::Command::new(bald_test_support_base::bald_executable());
            command.current_dir(dir).env("BALD_CACHE", dir.join("cache")).args(["-flavor", flavor]).args(args);
            let output = command.args(["f.o", "start.o"]).args(reports).output().unwrap();
            assert!(output.status.success(), "{flavor}: {}", String::from_utf8_lossy(&output.stderr));
            let report = std::fs::read_to_string(dir.join("report"));
            // One for each module the backend compiled.
            let count = report.as_deref().unwrap_or_default().matches("Pass execution timing report").count();
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert_eq!(count > 0, reported, "{flavor}: the report is {report:?}, and the link said: {stderr}");
            count
        };
        let first = link(&reports);
        assert_eq!(link(&reports), first, "{flavor}: a relink");
        assert_eq!(link(&[]), 0, "{flavor}");
        assert_eq!(link(&reports), first, "{flavor}: after a link that keeps a cache");
        // An edit of one module still reports on the others.
        assert!(clang(dir, target, "f", "int f(int x) { return x * 5; }"));
        assert_eq!(link(&reports), first, "{flavor}: an edit");
    }
}
