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
        eprintln!("skipping: requires llvm-readobj");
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
        eprintln!("skipping: requires llvm-pdbutil");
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
        eprintln!("skipping: requires llvm-readobj");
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

#[test]
fn reproducible_build_2() {
    if !super::support::has_target(MSVC) {
        eprintln!("skipping: requires {MSVC}");
        return;
    }
    let case = Case::new(MSVC);
    stage_reproducibility_inputs(&case);

    if msvc_std() {
        let build = || {
            run(case.msvc_rustc("reproducible-build.rs").args([
                "-Clto=fat",
                "-Clink-arg=/Brepro",
                "-o",
                "reproducible-build.exe",
            ]));
            fs::read(case.path("reproducible-build.exe")).unwrap()
        };
        let first = build();
        fs::remove_file(case.path("reproducible-build.pdb")).unwrap();
        assert!(first == build(), "complete builds differ");
    }

    let sysroot = run(super::support::rustc().args(["--print", "sysroot"]));
    let original = std::path::Path::new(sysroot.trim());
    let libdir = super::support::target_libdir(MSVC);
    let target_libs = case.path("sysroot").join(libdir.strip_prefix(original).unwrap());
    fs::create_dir_all(&target_libs).unwrap();
    for entry in fs::read_dir(libdir).unwrap() {
        let entry = entry.unwrap();
        if entry.file_type().unwrap().is_file() {
            let target = target_libs.join(entry.file_name());
            if fs::hard_link(entry.path(), &target).is_err() {
                fs::copy(entry.path(), &target).unwrap();
            }
        }
    }
    let build = |sysroot: &str| {
        run(case
            .rustc("reproducible-build.rs")
            .args(["--crate-type=rlib", "--sysroot", sysroot])
            .arg(format!("--remap-path-prefix={sysroot}=/sysroot")));
        fs::read(case.path("libreproducible_build.rlib")).unwrap()
    };
    assert!(build(original.to_str().unwrap()) == build("sysroot"), "sysroot spelling changed the archive");
}

#[test]
fn reproducible_build() {
    if !super::support::has_target(MSVC) {
        eprintln!("skipping: requires {MSVC}");
        return;
    }
    let case = Case::new(MSVC);
    stage_reproducibility_inputs(&case);

    if msvc_std() {
        for settings in [&[][..], &["-g"][..], &["-O"][..]] {
            let build = || {
                run(case.msvc_rustc("reproducible-build.rs").args(settings).args([
                    "-Clink-arg=/Brepro",
                    "-o",
                    "main.exe",
                ]));
                fs::read(case.path("main.exe")).unwrap()
            };
            let first = build();
            for file in ["main.exe", "main.pdb"] {
                if case.path(file).is_file() {
                    fs::remove_file(case.path(file)).unwrap();
                }
            }
            assert!(first == build(), "complete builds differ for {settings:?}");
        }
    }

    let rlib = "libreproducible_build.rlib";
    let build = |args: &[&str]| {
        run(case.rustc("reproducible-build.rs").args(["--crate-type=rlib", "-o", rlib]).args(args));
        fs::read(case.path(rlib)).unwrap()
    };
    assert!(build(&["-La"]) == build(&["-Lb"]), "library search path changed the archive");
    assert!(
        build(&["--remap-path-prefix=/a=/c"]) == build(&["--remap-path-prefix=/b=/c"]),
        "remap prefix changed the archive"
    );
    let original_dep = "libreproducible_build_aux.rlib";
    fs::copy(case.path(original_dep), case.path("libalias.rlib")).unwrap();
    assert!(
        build(&["--extern", "reproducible_build_aux=libreproducible_build_aux.rlib"])
            == build(&["--extern", "reproducible_build_aux=libalias.rlib"]),
        "extern filename changed the archive"
    );

    let other_dir = case.path("different-dir");
    fs::create_dir(&other_dir).unwrap();
    fs::copy(case.path("reproducible-build.rs"), other_dir.join("reproducible-build.rs")).unwrap();
    for mode in ["path", "cwd", "empty"] {
        let build_in = |dir: &std::path::Path| {
            let mut command = case.rustc("reproducible-build.rs");
            command
                .current_dir(dir)
                .env("RUSTC_BOOTSTRAP", "1")
                .arg(format!("-L{}", case.temp.dir.path().display()))
                .args(["--crate-type=rlib", "-Cdebuginfo=0", "-o"])
                .arg(case.path(rlib));
            match mode {
                "path" => command.arg(format!("--remap-path-prefix={}=/b", dir.display())),
                "cwd" => command.arg("-Zremap-cwd-prefix=."),
                _ => command.arg("-Zremap-cwd-prefix="),
            };
            run(&mut command);
            fs::read(case.path(rlib)).unwrap()
        };
        assert!(
            build_in(case.temp.dir.path()) == build_in(&other_dir),
            "build directory changed the archive in {mode} mode"
        );
    }
}

fn stage_reproducibility_inputs(case: &Case) {
    case.source("reproducible-build-aux.rs", include_str!("fixtures/reproducible-build-2/reproducible-build-aux.rs"));
    let fixture = include_str!("fixtures/reproducible-build-2/reproducible-build.rs");
    case.source(
        "reproducible-build.rs",
        &fixture
            .replace("&Fn(i32)", "&dyn Fn(i32)")
            .replace("&Trait<i32", "&dyn Trait<i32")
            .replace("&reproducible_build_aux::Trait", "&dyn reproducible_build_aux::Trait"),
    );
    run(case.rustc("reproducible-build-aux.rs").args(["--crate-type=rlib", "--crate-name=reproducible_build_aux"]));
}
