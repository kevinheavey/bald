#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_test_support_base::bald_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_elf::elf_harness::write_file;
use std::path::Path;
use std::process::Command;

#[test]
fn clang_frontend_pgo_counters_survive_linking() {
    check_instrumented_links("-fprofile-instr-generate");
}

#[test]
fn clang_ir_pgo_counters_survive_linking() {
    check_instrumented_links("-fprofile-generate");
}

fn check_instrumented_links(instrumentation: &str) {
    if ["clang", "llvm-profdata"].iter().any(|tool| Command::new(tool).arg("--version").output().is_err()) {
        eprintln!("skipping: clang and llvm-profdata are required");
        return;
    }
    let has_runtime = ["libclang_rt.profile-x86_64.a", "libclang_rt.profile.a"].iter().any(|archive| {
        let output =
            Command::new("clang").arg(format!("-print-file-name={archive}")).checked_as("locate profile runtime");
        Path::new(String::from_utf8_lossy(&output.stdout).trim()).is_file()
    });
    bald_test_support_host_tools::skip_unless!(
        has_runtime,
        "skipping: clang's compiler-rt profiling library is required"
    );
    let dir = TestDir::new();
    let main = write_file(
        &dir,
        "main.c",
        "int pgo_branch(int x);\nint main(void) { return pgo_branch(1) + pgo_branch(0) == 13 ? 0 : 1; }\n",
    );
    let branch = write_file(
        &dir,
        "branch.c",
        "int pgo_branch(int x) { if (x) return 9; return 4; }\nint pgo_unused(void) { return 42; }\n",
    );
    let objects = [dir.path("main.o"), dir.path("branch.o")];
    for (source, object) in [&main, &branch].into_iter().zip(&objects) {
        Command::new("clang")
            .args([instrumentation, "-O0", "-ffunction-sections", "-fdata-sections", "-c"])
            .arg(source)
            .arg("-o")
            .arg(object)
            .checked_as("compile instrumented object");
    }

    let bald = bald_executable();
    let partial = dir.path("partial.o");
    Command::new(&bald)
        .args(["-r", "-o"])
        .arg(&partial)
        .args(&objects)
        .env("BALD_CACHE", "0")
        .checked_as("partially link instrumented objects with Bald");
    for policy in ["nostart-stop-gc", "start-stop-gc"] {
        let gc_flags = format!("-Wl,--gc-sections,-z,{policy}");
        let reference = dir.path(&format!("reference-{policy}"));
        Command::new("clang")
            .args([instrumentation, &gc_flags])
            .args(&objects)
            .arg("-o")
            .arg(&reference)
            .checked_as("link reference executable with the profiling runtime");
        let expected = profile(&reference);
        for name in ["main", "pgo_branch"] {
            assert!(expected.lines().any(|line| line == name), "missing {name} with {policy}: {expected}");
        }
        assert_eq!(
            expected.lines().any(|line| line == "pgo_unused"),
            policy == "nostart-stop-gc",
            "unused function's profile with {policy}: {expected}"
        );

        for (name, inputs) in [("direct", objects.as_slice()), ("partial", std::slice::from_ref(&partial))] {
            let executable = dir.path(&format!("{name}-{policy}"));
            Command::new("clang")
                .arg(format!("--ld-path={}", bald.display()))
                .args([instrumentation, &gc_flags])
                .args(inputs)
                .arg("-o")
                .arg(&executable)
                .env("BALD_CACHE", "0")
                .checked_as("link instrumented executable with Bald");
            assert_eq!(profile(&executable), expected, "profile from {name} link with {policy}");
        }
    }
}

fn profile(executable: &Path) -> String {
    let raw = executable.with_extension("profraw");
    Command::new(executable).env("LLVM_PROFILE_FILE", &raw).checked_as("run instrumented executable");
    let output = Command::new("llvm-profdata")
        .args(["merge", "--text"])
        .arg(&raw)
        .args(["-o", "-"])
        .checked_as("read the emitted instrumentation counters");
    String::from_utf8(output.stdout).unwrap()
}
