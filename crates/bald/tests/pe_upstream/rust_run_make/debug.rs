use std::fs;

use bald_test_support_pe::pe::{has, readobj, run};

use super::support::{Case, MSVC, NO_CORE, msvc_std};

fn debug_rustc(case: &Case) -> std::process::Command {
    let mut command = case.msvc_rustc("main.rs");
    command.env("RUSTC_BOOTSTRAP", "1").args([
        "-g",
        "-Cpanic=abort",
        "-Clink-arg=/nodefaultlib",
        "-Clink-arg=/entry:entry",
        "-Clink-arg=/subsystem:console",
    ]);
    command
}

fn debug_fixture(target: &'static str) -> Case {
    let case = Case::new(target);
    case.source(
        "main.rs",
        &format!(
            r#"#![no_main]
{NO_CORE}
#[no_mangle]
pub extern "C" fn entry() -> i32 {{ 0 }}
"#
        ),
    );
    case
}

#[test]
fn brepro_msvc_determinism() {
    if !has("llvm-readobj") {
        eprintln!("requires llvm-readobj");
        return;
    }
    for target in [MSVC, "i686-pc-windows-msvc"] {
        let case = debug_fixture(target);
        let build = || {
            run(debug_rustc(&case).args(["-Clink-arg=/Brepro", "-o", "repeat.exe"]));
            let headers = readobj(&["--file-headers", "--coff-debug-directory"], &case.path("repeat.exe"));
            let timestamps: Vec<_> = headers
                .lines()
                .map(str::trim)
                .filter(|line| line.starts_with("TimeDateStamp:"))
                .map(str::to_owned)
                .collect();
            assert!(timestamps.len() >= 2, "{headers}");
            timestamps
        };
        let first = build();
        fs::remove_file(case.path("repeat.pdb")).unwrap();
        assert_eq!(first, build(), "{target}");
    }
}

#[test]
fn pdb_sobjname() {
    if !has("llvm-pdbutil") {
        eprintln!("requires llvm-pdbutil");
        return;
    }
    let case = debug_fixture(MSVC);
    run(debug_rustc(&case).arg("--crate-name=my_great_crate_name"));
    let symbols = run(std::process::Command::new("llvm-pdbutil")
        .args(["dump", "-symbols"])
        .arg(case.path("my_great_crate_name.pdb")));
    assert!(
        symbols
            .lines()
            .any(|line| { line.contains("S_OBJNAME") && line.contains("my_great_crate_name") && line.contains(".o") }),
        "{symbols}"
    );
}

#[test]
fn pdb_alt_path() {
    if !has("llvm-readobj") {
        eprintln!("requires llvm-readobj");
        return;
    }
    let case = debug_fixture(MSVC);
    for (args, expected) in [(&[][..], "default.pdb"), (&["-Clink-arg=/PDBALTPATH:public.pdb"][..], "public.pdb")] {
        run(debug_rustc(&case).args(args).args(["-o", "default.exe"]));
        let directory = readobj(&["--coff-debug-directory"], &case.path("default.exe"));
        assert!(directory.lines().any(|line| line.trim() == format!("PDBFileName: {expected}")), "{directory}");
    }

    if cfg!(windows) && msvc_std() {
        case.source(
            "main.rs",
            r#"
#[inline(never)]
fn fn_in_backtrace() {
    println!("{}", std::backtrace::Backtrace::force_capture());
}
fn main() { fn_in_backtrace(); }
"#,
        );
        run(case.msvc_rustc("main.rs").args(["-g", "-Cforce-frame-pointers=yes", "--crate-name=backtrace_probe"]));
        let output = case.execute("backtrace_probe.exe", &[], 0).unwrap();
        assert!(output.contains("backtrace_probe::fn_in_backtrace") && output.contains("main.rs:4"), "{output}");
    }
}
