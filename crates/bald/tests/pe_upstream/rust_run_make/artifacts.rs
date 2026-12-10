use std::collections::BTreeSet;
use std::fs;

use bald_test_support_pe::pe::{has, readobj, run, run_err};

use super::support::{Case, MSVC, NO_CORE};

const BIN_ARGS: &[&str] = &["-Clink-arg=/entry:entry", "-Clink-arg=/subsystem:console"];

fn artifact_case() -> Case {
    let case = Case::new(MSVC);
    case.source(
        "artifact.rs",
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

fn rustc(case: &Case) -> std::process::Command {
    let mut command = case.msvc_rustc("artifact.rs");
    command.env("RUSTC_BOOTSTRAP", "1").args(["-Cpanic=abort", "-Clink-arg=/nodefaultlib"]);
    command
}

fn assert_files(case: &Case, dir: &str, required: &[&str], allowed: &[&str]) {
    let names: BTreeSet<String> =
        fs::read_dir(case.path(dir)).unwrap().map(|entry| entry.unwrap().file_name().into_string().unwrap()).collect();
    for name in required {
        assert!(names.contains(*name), "{dir}: missing {name} in {names:?}");
    }
    for name in &names {
        assert!(required.contains(&name.as_str()) || allowed.contains(&name.as_str()), "{dir}: unexpected {name}");
    }
}

#[test]
fn output_type_permutations() {
    let case = artifact_case();
    for dir in [
        "three-crates",
        "bin-crate",
        "all-emit",
        "rlib-ir",
        "staticlib-all",
        "staticlib-all2",
        "staticlib-all3",
        "rlib-emits",
    ] {
        fs::create_dir(case.path(dir)).unwrap();
    }
    run(rustc(&case).args(["--crate-type=rlib,dylib,staticlib", "--out-dir=three-crates", "-Clink-arg=/noentry"]));
    assert_files(
        &case,
        "three-crates",
        &["artifact.lib", "artifact.dll", "libartifact.rlib"],
        &["artifact.dll.lib", "artifact.dll.exp", "artifact.pdb"],
    );
    run(rustc(&case).args(BIN_ARGS).args(["--out-dir=bin-crate"]));
    assert_files(&case, "bin-crate", &["artifact.exe"], &["artifact.pdb"]);
    run(rustc(&case).args(BIN_ARGS).args(["--emit=asm,llvm-ir,llvm-bc,obj,link", "--out-dir=all-emit"]));
    assert_files(
        &case,
        "all-emit",
        &["artifact.ll", "artifact.bc", "artifact.s", "artifact.o", "artifact.exe"],
        &["artifact.pdb"],
    );
    for (kind, crate_type, filename) in [
        ("asm", "bin", "foo"),
        ("llvm-ir", "bin", "foo"),
        ("llvm-bc", "bin", "foo"),
        ("obj", "bin", "foo"),
        ("link", "bin", "foo.exe"),
        ("link", "rlib", "foo"),
        ("link", "dylib", "foo.exe"),
        ("link", "staticlib", "foo"),
    ] {
        for spelling in 0..3 {
            let dir = format!("{kind}-{crate_type}-{spelling}");
            fs::create_dir(case.path(&dir)).unwrap();
            let output = format!("{dir}/{filename}");
            let mut command = rustc(&case);
            command.args(["--crate-type", crate_type]);
            match crate_type {
                "bin" => {
                    command.args(BIN_ARGS);
                }
                "dylib" => {
                    command.arg("-Clink-arg=/noentry");
                }
                _ => {}
            }
            match spelling {
                0 => {
                    command.args(["--emit", kind, "-o", &output]);
                }
                1 => {
                    command.args(["--emit", &format!("{kind}={output}")]);
                }
                _ => {
                    command.arg(format!("--emit={kind}={output}"));
                }
            }
            run(&mut command);
            let allowed: &[_] = match (kind, crate_type) {
                ("link", "dylib") => &["foo.dll.lib", "foo.dll.exp", "foo.exe.lib", "foo.exe.exp", "foo.pdb"],
                ("link", "bin") => &["foo.pdb"],
                _ => &[],
            };
            assert_files(&case, &dir, &[filename], allowed);
        }
    }
    run(rustc(&case).args(["--crate-type=rlib", "--emit=llvm-ir=rlib-ir/ir", "--emit=link", "--out-dir=rlib-ir"]));
    assert_files(&case, "rlib-ir", &["ir", "libartifact.rlib"], &[]);
    for (dir, joined) in [("staticlib-all", false), ("staticlib-all2", true)] {
        let mut command = rustc(&case);
        command.arg("--crate-type=staticlib");
        for (kind, file) in [("asm", "asm"), ("llvm-ir", "ir"), ("llvm-bc", "bc"), ("obj", "obj"), ("link", "link")] {
            let emission = format!("{kind}={dir}/{file}");
            if joined {
                command.arg(format!("--emit={emission}"));
            } else {
                command.args(["--emit", &emission]);
            }
        }
        run(&mut command);
        assert_files(&case, dir, &["ir", "asm", "bc", "obj", "link"], &[]);
    }
    run(rustc(&case).args([
        "--crate-type=staticlib",
        "--emit=asm,llvm-ir,llvm-bc,obj,link",
        "--out-dir=staticlib-all3",
    ]));
    assert_files(
        &case,
        "staticlib-all3",
        &["artifact.ll", "artifact.bc", "artifact.s", "artifact.o", "artifact.lib"],
        &[],
    );
    run(rustc(&case).args(["--crate-type=rlib", "--emit=llvm-bc,link", "--out-dir=rlib-emits"]));
    assert_files(&case, "rlib-emits", &["artifact.bc", "libartifact.rlib"], &[]);
    assert_eq!(
        fs::read(case.path("staticlib-all3/artifact.bc")).unwrap(),
        fs::read(case.path("rlib-emits/artifact.bc")).unwrap()
    );
}

#[test]
fn split_debuginfo() {
    let case = artifact_case();
    for kind in ["off", "unpacked"] {
        // The fixture itself needs bootstrap. The split mode must be rejected by
        // the stable driver before the fixture's source is compiled.
        let error =
            run_err(rustc(&case).env_remove("RUSTC_BOOTSTRAP").args(BIN_ARGS).arg(format!("-Csplit-debuginfo={kind}")));
        assert!(error.contains(&format!("`-Csplit-debuginfo={kind}` is unstable on this platform")), "{error}");
    }
    fs::create_dir(case.path("packed")).unwrap();
    run(rustc(&case).args(BIN_ARGS).args(["-Csplit-debuginfo=packed", "-Cdebuginfo=2", "--out-dir=packed"]));
    assert_files(&case, "packed", &["artifact.exe", "artifact.pdb"], &[]);
    if has("llvm-readobj") {
        let codeview = readobj(&["--coff-debug-directory"], &case.path("packed/artifact.exe"));
        assert!(codeview.contains("artifact.pdb"), "{codeview}");
    }
    assert!(fs::read(case.path("packed/artifact.pdb")).unwrap().starts_with(b"Microsoft C/C++ MSF 7.00"));
}
