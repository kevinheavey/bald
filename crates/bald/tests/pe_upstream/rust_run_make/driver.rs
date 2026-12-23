//! Rust compiler-driver contracts exercised with a host linker probe.

use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::time::Duration;

use bald_test_support_pe::pe::{output_with_timeout, run};

use super::support::{Case, GNU, MSVC, has_rust_1_102, has_target, msvc_std, rustc};

fn host_tool(case: &Case, source: &str, text: &str, name: &str) -> PathBuf {
    case.source(source, text);
    let filename =
        if name.ends_with(".exe") { name.to_owned() } else { format!("{name}{}", std::env::consts::EXE_SUFFIX) };
    let binary = case.path(&filename);
    run(rustc().current_dir(case.temp.dir.path()).args([source, "-o"]).arg(&binary));
    binary
}

fn diagnostics(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

fn driver_case(target: &'static str) -> Option<Case> {
    if !has_target(target) {
        eprintln!("skipping: requires {target}");
        return None;
    }
    let case = Case::new(target);
    case.source("main.rs", "fn main() {}");
    Some(case)
}

fn with_linker(case: &Case, source: &str, linker: &std::path::Path) -> Command {
    let mut command = case.rustc(source);
    let flavor = if case.target == MSVC { "msvc" } else { "gcc" };
    command.arg(format!("-Clinker-flavor={flavor}")).arg(format!("-Clinker={}", linker.display()));
    command
}

#[test]
fn link_args_order() {
    for target in [MSVC, GNU] {
        let Some(case) = driver_case(target) else { continue };
        let linker = host_tool(&case, "fake.rs", "fn main() { std::process::exit(1); }", "probe");
        for args in [
            ["-Clink-arg=a", "-Clink-args=b c", "-Clink-args=d e", "-Clink-arg=f"],
            ["-Zpre-link-arg=a", "-Zpre-link-args=b c", "-Zpre-link-args=d e", "-Zpre-link-arg=f"],
        ] {
            let output = with_linker(&case, "main.rs", &linker)
                .env("RUSTC_BOOTSTRAP", "1")
                .arg("--print=link-args")
                .args(args)
                .output()
                .unwrap();
            assert!(!output.status.success(), "{output:?}");
            let stdout = String::from_utf8_lossy(&output.stdout);
            assert!(stdout.contains(r#""a" "b" "c" "d" "e" "f""#), "{stdout}");
        }
    }
}

#[test]
fn link_dedup() {
    for target in [MSVC, GNU] {
        let Some(case) = driver_case(target) else { continue };
        let linker = host_tool(&case, "fake.rs", "fn main() { std::process::exit(1); }", "probe");
        for (name, library) in [("depa", "testa"), ("depb", "testb"), ("depc", "testa")] {
            let file = format!("{name}.rs");
            case.source(&file, &format!(r#"#[link(name = "{library}")] extern "C" {{}}"#));
            run(case.rustc(&file).arg("--crate-type=rlib"));
        }
        case.source("main.rs", "extern crate depa; #[cfg(bar)] extern crate depb; extern crate depc; fn main() {}");
        let arg = |library: &str| {
            if target == MSVC { format!("\"{library}.lib\"") } else { format!("\"-l{library}\"") }
        };
        let a = arg("testa");
        let b = arg("testb");
        for (cfg, with_b) in [(&["--cfg=bar"][..], true), (&[][..], false)] {
            let output = with_linker(&case, "main.rs", &linker).arg("--print=link-args").args(cfg).output().unwrap();
            assert!(!output.status.success(), "{output:?}");
            let stdout = String::from_utf8_lossy(&output.stdout);
            if with_b {
                assert!(stdout.contains(&format!("{a} {b} {a}")), "{stdout}");
            } else {
                assert!(
                    stdout.contains(&a) && !stdout.contains(&b) && !stdout.contains(&format!("{a} {a} {a}")),
                    "{stdout}"
                );
            }
        }
    }
}

fn long_linker_line(source: &str, batch: bool) {
    if !cfg!(windows) {
        eprintln!("skipping: requires native Windows process creation");
        return;
    }
    let case = Case::new(MSVC);
    if batch {
        case.source("foo.bat", include_str!("fixtures/driver/foo.bat"));
    }
    let harness = host_tool(&case, "foo.rs", source, "foo");
    let compiler = run(rustc().arg("--print=sysroot"));
    let compiler = PathBuf::from(compiler.trim()).join("bin").join("rustc.exe");
    let mut command = Command::new(harness);
    command.current_dir(case.temp.dir.path()).env("RUSTC", compiler);
    let (output, timed_out) = output_with_timeout(&mut command, Duration::from_secs(120));
    assert!(!timed_out && output.status.success(), "{output:?}");
}

#[test]
fn long_linker_command_lines() {
    long_linker_line(include_str!("fixtures/driver/long.rs"), false);
}

#[test]
fn long_linker_command_lines_cmd_exe() {
    long_linker_line(include_str!("fixtures/driver/long_cmd.rs"), true);
}

fn has_linker_info_lint() -> bool {
    run(rustc().arg("-Whelp")).contains("linker-info")
}

#[test]
fn msvc_incremental_full_link_info() {
    if !cfg!(windows) || !msvc_std() || !has_linker_info_lint() {
        eprintln!("skipping: requires native MSVC link.exe and rustc linker_info diagnostics");
        return;
    }
    let case = driver_case(MSVC).unwrap();
    let build = || {
        let mut command = case.rustc("main.rs");
        command.args([
            "-Clinker=link.exe",
            "-Clinker-flavor=msvc",
            "-Clink-dead-code",
            "-Cdebuginfo=2",
            "-o",
            "main.exe",
        ]);
        command
    };
    run(&mut build());
    assert!(case.path("main.ilk").is_file());
    fs::remove_file(case.path("main.exe")).unwrap();
    let output = build().args(["-Dlinker_messages", "-Wlinker_info"]).output().unwrap();
    let stderr = diagnostics(&output);
    assert!(output.status.success() && stderr.contains("performing full link"), "{stderr}");
}

#[test]
fn msvc_localized_linker_output() {
    if !cfg!(windows) || !has_rust_1_102() || !has_linker_info_lint() {
        eprintln!("skipping: requires native Windows and the upstream rustc linker_info diagnostics");
        return;
    }
    let Some(case) = driver_case(MSVC) else { return };
    let linker = host_tool(&case, "fake.rs", include_str!("fixtures/driver/localized.rs"), "link.exe");
    let fake_sysroot = case.path("fake-sysroot");
    let tools = fake_sysroot.join("lib/rustlib").join(MSVC).join("bin");
    fs::create_dir_all(&tools).unwrap();
    fs::rename(linker, tools.join("link.exe")).unwrap();
    let libdir = super::support::target_libdir(MSVC);
    let message = "ライブラリ foo.dll.lib とオブジェクト foo.dll.exp を作成中";
    for (args, info, diagnostic) in [
        (&[][..], false, false),
        (&["-Wlinker_info", "-Dlinker_messages"][..], true, false),
        (&["-Clink-arg=run_make_lnk"][..], false, true),
    ] {
        let output = case
            .rustc("main.rs")
            .arg("--sysroot")
            .arg(&fake_sysroot)
            .arg("-L")
            .arg(&libdir)
            .args(["-Clinker=link.exe", "-Clinker-flavor=msvc"])
            .args(args)
            .output()
            .unwrap();
        let stderr = diagnostics(&output);
        assert!(output.status.success(), "{stderr}");
        assert_eq!(stderr.contains(message), info, "{stderr}");
        assert_eq!(stderr.contains("LINK : warning LNK2001: unresolved external symbol foo"), diagnostic, "{stderr}");
        assert!(!stderr.contains("LNK6004"), "{stderr}");
    }
}

#[test]
fn print_native_static_libs() {
    for target in [MSVC, GNU] {
        let Some(case) = driver_case(target) else { continue };
        case.source("bar.rs", r#"#[link(name = "glib-2.0")] extern "C" {}"#);
        case.source("foo.rs", r#"extern crate bar; #[link(name = "systemd")] extern "C" {}"#);
        run(case.rustc("bar.rs").args(["--crate-type=rlib", "-lbar_cli"]));
        let output = case
            .rustc("foo.rs")
            .args(["--crate-type=staticlib", "-lfoo_cli", "-lfoo_cli", "--print=native-static-libs"])
            .output()
            .unwrap();
        let stderr = diagnostics(&output);
        assert!(output.status.success(), "{stderr}");
        let lines: Vec<_> = stderr.lines().filter_map(|line| line.strip_prefix("note: native-static-libs:")).collect();
        assert_eq!(lines.len(), 1, "{stderr}");
        let args: Vec<_> = lines[0].split_ascii_whitespace().collect();
        for name in ["glib-2.0", "systemd", "bar_cli", "foo_cli"] {
            let arg = if target == MSVC { format!("{name}.lib") } else { format!("-l{name}") };
            assert!(args.contains(&arg.as_str()), "{stderr}");
        }
        assert!(args.windows(2).all(|pair| pair[0] != pair[1]), "{stderr}");
    }
}

#[test]
fn windows_gnu_corrupt_drective() {
    let Some(case) = driver_case(GNU) else { return };
    let linker = host_tool(
        &case,
        "fake.rs",
        r#"
fn main() {
    println!("Warning: .drectve `-bad` unrecognized");
    println!("Warning: corrupt .drectve at end of def file");
}
"#,
        "probe",
    );
    let output = with_linker(&case, "main.rs", &linker).arg("-Wlinker-messages").output().unwrap();
    let stderr = diagnostics(&output);
    assert!(
        output.status.success()
            && stderr.contains(".drectve `-bad` unrecognized")
            && stderr.contains("corrupt .drectve at end of def file"),
        "{stderr}"
    );
}
