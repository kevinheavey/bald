#![cfg(target_os = "linux")]
//! Target-specific `-z` keywords, `--keep-unique` and page sizes under
//! `-N`/`-n` diagnosed as LLD 23 and GNU ld 2.44 do.
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::{CheckedCommand, llvm_mc_file, uncached};
use std::path::Path;
use std::process::Output;

fn link(flavor: Option<&str>, args: &[&str], input: &Path, out: &Path) -> (Output, String) {
    let mut command = uncached(bald_bfd_executable());
    if let Some(flavor) = flavor {
        command.args(["-flavor", flavor]);
    }
    let output = command.args(args).input_output(input, out).output().unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    (output, stderr)
}

const START: &str = ".globl _start\n_start: ret\n";

#[test]
fn lld_takes_cet_report_and_zicfilp_policies_on_their_targets_only() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let x86 = llvm_mc_file(&t.path(""), "x86_64-linux-gnu", &[], "x86", START);
    let arm = llvm_mc_file(&t.path(""), "aarch64-linux-gnu", &[], "arm", START);
    let riscv = llvm_mc_file(&t.path(""), "riscv64-linux-gnu", &[], "riscv", START);
    let out = t.path("out");
    for (value, input, error) in [
        ("cet-report=warning", &arm, Some("-z cet-report only supported on X86 and X86_64")),
        ("cet-report=error", &arm, Some("-z cet-report only supported on X86 and X86_64")),
        ("cet-report=none", &arm, None),
        ("cet-report=warning", &x86, None),
        ("zicfilp=never", &x86, Some("zicfilp")),
        ("zicfilp=implicit", &x86, None),
        ("zicfilp=never", &riscv, None),
    ] {
        let (output, stderr) = link(Some("ld.lld"), &["-z", value], input, &out);
        assert_eq!(output.status.success(), error.is_none(), "{value}: {stderr}");
        if let Some(error) = error {
            assert!(stderr.contains(error), "{value}: {stderr}");
        }
    }
}

/// GNU ld 2.44 does not know `-z force-ibt` (only lld's spelling `-z ibt`
/// is shared): it warns and marks nothing.
#[test]
fn gnu_mode_ignores_force_ibt() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let x86 = llvm_mc_file(&t.path(""), "x86_64-linux-gnu", &[], "x86", START);
    let out = t.path("out");
    let (output, stderr) = link(None, &["-z", "force-ibt"], &x86, &out);
    assert!(output.status.success(), "{stderr}");
    assert!(stderr.contains("warning: -z force-ibt ignored"), "{stderr}");
    let (output, stderr) = link(None, &["-z", "force-ibt", "--fatal-warnings"], &x86, &out);
    assert!(!output.status.success(), "{stderr}");
    let notes = std::process::Command::new("llvm-readelf").arg("-n").arg(&out).checked_output();
    assert!(!String::from_utf8_lossy(&notes.stdout).contains("IBT"));
}

/// LLD warns when `-z max-page-size` or `-z common-page-size` differs from
/// its target default while `-N` or `-n` turns paging off.
#[test]
fn lld_warns_about_page_sizes_without_paging() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let x86 = llvm_mc_file(&t.path(""), "x86_64-linux-gnu", &[], "x86", START);
    let out = t.path("out");
    let max = "-z max-page-size set, but paging disabled by omagic or nmagic";
    let common = "-z common-page-size set, but paging disabled by omagic or nmagic";
    for (args, warns_max, warns_common) in [
        (&["-N", "-z", "max-page-size=0x2000"][..], true, false),
        (&["-n", "-z", "common-page-size=0x2000"], false, true),
        (&["-N", "-z", "max-page-size=0x10000", "-z", "common-page-size=0x10000"], true, true),
        (&["-N", "-z", "max-page-size=0x1000", "-z", "common-page-size=0x1000"], false, false),
        (&["-z", "max-page-size=0x2000"], false, false),
    ] {
        let (output, stderr) = link(Some("ld.lld"), args, &x86, &out);
        assert!(output.status.success(), "{args:?}: {stderr}");
        assert_eq!(stderr.contains(max), warns_max, "{args:?}: {stderr}");
        assert_eq!(stderr.contains(common), warns_common, "{args:?}: {stderr}");
    }
}

/// LLD warns about a `--keep-unique` name that no input section defines
/// when ICF runs: unknown, undefined, absolute, linker-defined or a shared
/// library's. COMMON symbols and section definitions are kept silently.
#[test]
fn lld_warns_about_keep_unique_names_it_cannot_find() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let dir = t.path("");
    let lib = llvm_mc_file(&dir, "x86_64-linux-gnu", &[], "s", ".globl sfun\n.type sfun,@function\nsfun: ret\n");
    let so = t.path("libs.so");
    let (output, stderr) = link(Some("ld.lld"), &["-shared"], &lib, &so);
    assert!(output.status.success(), "{stderr}");
    let source = "\
.globl _start, f
.comm cm,8,8
.globl ab
ab = 0x1234
.section .text.f,\"ax\"
f: ret
.text
_start: call undef_fn; call sfun
";
    let object = llvm_mc_file(&dir, "x86_64-linux-gnu", &[], "k", source);
    let names = ["f", "nosuch", "undef_fn", "sfun", "cm", "ab", "_end"];
    let mut args = vec!["--icf=all", "--unresolved-symbols=ignore-all", so.to_str().unwrap()];
    args.extend(names.iter().flat_map(|name| ["--keep-unique", name]));
    let (output, stderr) = link(Some("ld.lld"), &args, &object, &t.path("out"));
    assert!(output.status.success(), "{stderr}");
    for name in names {
        let warning = format!("could not find symbol {name} to keep unique");
        assert_eq!(stderr.contains(&warning), !matches!(name, "f" | "cm"), "{name}: {stderr}");
    }
    args[0] = "--icf=none";
    let (output, stderr) = link(Some("ld.lld"), &args, &object, &t.path("out"));
    assert!(output.status.success() && !stderr.contains("keep unique"), "{stderr}");
}
