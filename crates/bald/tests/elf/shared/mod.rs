#![cfg(not(windows))]

use bald_test_support_base::elf_core::{TestDir, elf_x86_64_host, output_ok, run};
use bald_test_support_base::elf_libc::{GLIBC_DIR, bald_as_ld, glibc_static_available, link_via_gcc};
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_base::{bald_as, bald_bfd_executable};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_dynamic::driver::{
    assert_success, compile_with, dynsym_defines, readelf_ok, run_with_library_path, with_bald,
};
use bald_test_support_dynamic::elf_dynamic::{bald_shared_lib, clang_llvmgold_available, interposition_outcome};
use bald_test_support_elf::elf_fixtures::PLAIN;
use bald_test_support_elf::elf_harness::bald_ld;
use std::{
    path::{Path, PathBuf},
    process::{Command, Output},
};

mod archive_policy;
mod cet;
mod clang_lto;
mod copy_slots;
mod corpus_exports;
mod crel;
mod dyn_layout;
mod exports;
mod gc_imports;
mod gcc_lto_exports;
mod gnu_ld_bugzilla;
mod gnu_ld_semantics;
mod ifunc_exports;
mod lto_plugin_inputs;
mod lto_resolution;
mod lto_session;
mod lto_symbol_rules;
mod mold_issue_regressions;
mod mold_regressions;
mod needed_libraries;
mod options;
mod parallel_symbols;
mod plugin_lto;
mod provider_audit;
mod relocatable;
mod relro;
mod relro_matrix;
mod retpoline;
mod script_symbols;
mod size_got32;
mod stale_gnu_hash;
mod symbol_policy;
mod symbol_versioning;
mod textrel;
mod tls;
mod weak_calls;
mod wild_closed_asm;
mod wild_closed_cross;
mod wild_closed_driver;
mod wild_regressions;
mod wild_regressions_cross;
mod z_keywords;

fn checked(command: &mut Command) -> Output {
    command.checked_output()
}

/// Clang takes `--target=<triple>`, not `--target <triple>`.
fn clang_targets(target: &str) -> bool {
    let Ok(probe) = tempfile::tempdir() else {
        return false;
    };
    Command::new("clang")
        .arg(format!("--target={target}"))
        .args(["-c", "-x", "assembler", "/dev/null", "-o"])
        .arg(probe.path().join("probe.o"))
        .output()
        .is_ok_and(|out| out.status.success())
}

/// Compile several fixture sources with the same driver and options.
fn compiler(t: &TestDir, driver: &str, flags: &[&str]) -> impl Fn(&str, &str) -> PathBuf + Copy {
    move |name, source| compile_with(t, driver, flags, name, source)
}

fn cc_object(t: &TestDir, name: &str, source: &str) -> PathBuf {
    compile_with(t, "cc", &[], name, source)
}

fn gcc_object(t: &TestDir, name: &str, source: &str) -> PathBuf {
    compile_with(t, "gcc", &[], name, source)
}

fn cc_pic(t: &TestDir, name: &str, source: &str) -> PathBuf {
    compile_with(t, "cc", &["-fPIC"], name, source)
}

/// Start a compiler-driver link whose output precedes the inputs.
fn driver_output(t: &TestDir, driver: &str, flags: &[&str], output: &Path) -> Command {
    let mut command = with_bald(driver, t);
    command.args(flags).output_file(output);
    command
}

fn run_against(t: &TestDir, mainsrc: &Path, lib: &str) -> Output {
    let dir = t.dir.path().to_str().unwrap();
    let exe = t.path("m.out");
    Command::new("gcc").output_file(&exe).arg(mainsrc).args(["-L", dir, &format!("-l{lib}")]).checked_output();
    run_with_library_path(&exe, dir)
}

/// Select the personality explicitly when GNU ld and LLD differ.
fn personality_linker(t: &TestDir, lld: bool) -> PathBuf {
    bald_as(t.dir.path(), if lld { "ld.lld" } else { "ld" })
}
fn personality_driver(t: &TestDir, driver: &str, lld: bool) -> Command {
    personality_linker(t, lld);
    let mut command = Command::new(driver);
    command.arg(format!("-B{}", t.dir.path().display()));
    command.arg(if lld { "-fuse-ld=lld" } else { "-fuse-ld=bfd" });
    if !lld {
        bald_as(t.dir.path(), "ld.bfd");
    }
    command
}
