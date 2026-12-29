//! Exercise the matching LLVM toolchain without needing a macOS SDK or runtime.
#![cfg(feature = "lto")]

use bald_test_support_base::bald_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::uncached_in;
use bald_test_support_lto::{helper::native_helper, llvm_toolchain};
use std::fs;
use std::process::Command;

fn run(command: &mut Command) -> String {
    let output = command.output().unwrap();
    assert!(output.status.success(), "{command:?}: {}", String::from_utf8_lossy(&output.stderr));
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn context_sensitive_profiles_reach_full_and_thin_lto() {
    let bald = bald_executable();
    let Some(helper) = native_helper(&bald) else { return };
    let (bin, library) = llvm_toolchain();
    let t = TestDir::new();
    let dir = t.dir.path();
    let tool = |name: &str| {
        // The Windows SDK of the LTO helper has no `llvm-profdata`: PATH has the installer's.
        let own = bin.join(format!("{name}{}", std::env::consts::EXE_SUFFIX));
        let mut command = Command::new(if own.is_file() { own } else { name.into() });
        command.current_dir(dir);
        command
    };
    let link = |driver: &[&str], flags: &[&str]| {
        let mut command = uncached_in(&bald, dir);
        command
            .args(driver)
            .args(["-arch", "arm64", "-platform_version", "macos", "13", "13", "-dylib"])
            .arg("--lto-library")
            .arg(&library)
            .arg("--lto-adapter")
            .arg(&helper)
            .args(flags)
            .args(["f.bc", "--lto-emit-llvm", "-o", "out.bc"]);
        command
    };
    let darwin = |flags: &[&str]| link(&["-flavor", "darwin"], flags);
    let ir = || run(tool("llvm-dis").args(["out.bc", "-o", "-"]));
    let profile = |hash: u64| {
        fs::write(dir.join("cs.txt"), format!(":csir\nanswer\n{hash}\n1\n17\n")).unwrap();
        run(tool("llvm-profdata").args(["merge", "cs.txt", "-o", "cs.profdata"]));
    };
    fs::write(dir.join("f.c"), "int answer(void) { return 42; }").unwrap();
    for mode in ["-flto=full", "-flto=thin"] {
        run(tool("clang").args(["--target=arm64-apple-macos13", "-O2", mode, "-c", "f.c", "-o", "f.bc"]));
        run(&mut darwin(&["--cs-profile-path=run.profraw", "--cs-profile-generate"]));
        assert!(!dir.join("run.profraw").exists());
        let generated = ir();
        assert!(generated.contains("__llvm_prf_cnts"), "{generated}");
        // The second i64 in the instrumentation record is the CFG hash.
        // Read LLVM's own value so the test works across compiler versions.
        let record = generated.lines().find(|line| line.starts_with("@__profd_answer =")).unwrap();
        let hash: u64 = record.split(", i64 ").nth(1).unwrap().split(',').next().unwrap().parse().unwrap();
        profile(hash);
        let path = "--cs-profile-path=cs.profdata";
        run(&mut darwin(&["--cs-profile-path=unused", path]));
        let optimized = ir();
        assert!(optimized.contains("\"function_entry_count\", i64 17"), "{optimized}");
        assert!(!optimized.contains("__llvm_prf_cnts"));
        profile(hash ^ 1);
        for (flags, warn) in [
            (&[path, "--no-pgo-warn-mismatch"][..], false),
            (&[path, "--no-pgo-warn-mismatch", "--pgo-warn-mismatch"][..], true),
        ] {
            let output = darwin(flags).output().unwrap();
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(output.status.success(), "{stderr}");
            assert_eq!(stderr.contains("hash mismatch"), warn, "{stderr}");
        }
    }
    // The generic driver also accepts ld.lld's spellings for Mach-O links.
    run(&mut link(&[], &["--lto-cs-profile-generate", "--lto-cs-profile-file=run.profraw"]));
    assert!(ir().contains("__llvm_prf_cnts"));
    fs::write(dir.join("sample.txt"), "answer:100:8\n 1: 90\n").unwrap();
    run(&mut link(&[], &["--lto-sample-profile=sample.txt"]));
    assert!(ir().contains("\"SampleProfile\""));
    for file in ["missing.profdata", "f.c"] {
        let output = darwin(&[&format!("--cs-profile-path={file}")]).output().unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success() && stderr.contains(file), "{stderr}");
    }
}
