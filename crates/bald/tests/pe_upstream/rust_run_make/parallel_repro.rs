use std::fs;

use bald_test_support_pe::pe::run;

use super::support::{Case, MSVC, has_rust_1_102, has_target, msvc_std};

fn check_reproducibility(fixture: &str, source: &str, args: &[&str], link: bool) {
    if !has_target(MSVC) || link && !msvc_std() {
        eprintln!("skipping: requires {MSVC} and an MSVC SDK for linked binaries");
        return;
    }
    // These four rustc regressions persisted on the workspace's Rust 1.100.
    if matches!(
        fixture,
        "async-fn-issue-162202" | "generics-of-issue-163878" | "rpit-issue-162202" | "static-muts-lib-issue-162203"
    ) && !has_rust_1_102()
    {
        eprintln!("skipping: {fixture} requires the upstream Rust 1.102 compiler");
        return;
    }
    let case = Case::new(MSVC);
    case.source("main.rs", source);
    let mut reference = None;
    for _ in 0..10 {
        for artifact in ["main.exe", "main.pdb"] {
            let artifact = case.path(artifact);
            if artifact.is_file() {
                fs::remove_file(artifact).unwrap();
            }
        }
        let mut command = if link {
            case.msvc_rustc("main.rs")
        } else {
            let mut command = super::support::rustc();
            command.current_dir(case.temp.dir.path()).args(["--target", MSVC, "main.rs"]);
            command
        };
        command
            .env("RUSTC_BOOTSTRAP", "1")
            .args(["-o", "main.exe"])
            .args(args.iter().filter(|arg| !link || !arg.starts_with("--edition=")));
        if link {
            command.arg("-Clink-arg=/Brepro");
        }
        run(&mut command);
        let bytes = fs::read(case.path("main.exe")).unwrap();
        if let Some(reference) = &reference {
            assert!(bytes == *reference, "parallel rustc build produced different bytes");
        } else {
            reference = Some(bytes);
        }
    }
}

macro_rules! repro {
    ($name:ident, $fixture:literal, $link:literal, [$($arg:literal),* $(,)?]) => {
        #[test]
        fn $name() {
            check_reproducibility(
                $fixture,
                include_str!(concat!("fixtures/parallel-reproducible-build/", $fixture, ".rs")),
                &[$($arg),*],
                $link,
            );
        }
    };
}

repro!(
    ast_hir_lowering_ctxts_hashes,
    "ast-hir-lowering-ctxts-hashes",
    false,
    ["-Zthreads=30", "--crate-type=lib", "-Ccodegen-units=1", "--edition=2024"]
);
repro!(
    ast_hir_lowering_expn_ids,
    "ast-hir-lowering-expn-ids",
    false,
    [
        "-Zthreads=30",
        "--crate-type=lib",
        "--crate-name=test",
        "-Ccodegen-units=1",
        "-Zremap-cwd-prefix=reproducible_dir",
        "--edition=2024"
    ]
);
repro!(
    async_fn_issue_162202,
    "async-fn-issue-162202",
    false,
    [
        "-Zthreads=30",
        "--crate-type=lib",
        "--crate-name=test",
        "-Ccodegen-units=1",
        "-Zremap-cwd-prefix=reproducible_dir",
        "--edition=2024"
    ]
);
repro!(
    by_move_body,
    "by-move-body",
    false,
    ["--edition=2021", "-Zremap-cwd-prefix=reproducible_dir", "-Ccodegen-units=1", "-Zthreads=2", "--crate-type=lib"]
);
repro!(derives_issue_129094, "derives-issue-129094", false, ["-Zthreads=16", "-Copt-level=3", "--edition=2015"]);
repro!(
    generics_of_issue_163878,
    "generics-of-issue-163878",
    false,
    ["-Zthreads=2", "--edition=2024", "-Zremap-cwd-prefix=reproducible_dir", "-Ccodegen-units=1", "--crate-type=lib"]
);
repro!(
    inline_asm_cookie_issue_150451,
    "inline-asm-cookie-issue-150451",
    false,
    [
        "--crate-type=lib",
        "-Zthreads=3",
        "-Clink-dead-code=true",
        "-Copt-level=0",
        "-Cembed-bitcode=true",
        "--edition=2015"
    ]
);
repro!(
    rpit_issue_162202,
    "rpit-issue-162202",
    false,
    [
        "-Zthreads=30",
        "--crate-type=lib",
        "--crate-name=test",
        "-Ccodegen-units=1",
        "-Zremap-cwd-prefix=reproducible_dir",
        "--edition=2024"
    ]
);
repro!(static_muts_issue_140413, "static-muts-issue-140413", true, ["-Zthreads=50", "--edition=2015"]);
repro!(
    static_muts_lib_issue_162203,
    "static-muts-lib-issue-162203",
    false,
    [
        "-Zthreads=30",
        "--edition=2024",
        "-Zremap-cwd-prefix=reproducible_dir",
        "--cap-lints=warn",
        "-Ccodegen-units=1",
        "-Clink-dead-code=true"
    ]
);
