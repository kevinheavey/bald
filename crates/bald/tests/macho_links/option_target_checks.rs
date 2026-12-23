//! Mach-O options ld64.lld refuses for the target, or that would make a
//! malformed image.

use bald_test_support_base::bald_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::{uncached, uncached_in};

#[test]
fn macho_icf_safe_thunks_is_refused_off_arm64() {
    let out = uncached(bald_executable())
        .args(["-flavor", "darwin", "-arch", "x86_64", "-platform_version", "macos", "13", "13", "--icf=safe_thunks"])
        .args(["missing.o", "-o", "/dev/null"])
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && stderr.contains("--icf=safe_thunks is only supported on arm64 targets"),
        "{stderr}"
    );
}

/// A `-sectcreate` section in `__LINKEDIT` or `__PAGEZERO` would give the
/// image a second segment of that name (a mapped, writable `__PAGEZERO`):
/// refused, as `-segprot __LINKEDIT` already is.
#[test]
fn macho_sectcreate_into_linker_segments_is_refused() {
    let t = TestDir::new();
    let dir = t.dir.path();
    std::fs::write(dir.join("blob"), b"data").unwrap();
    for segment in ["__LINKEDIT", "__PAGEZERO"] {
        let out = uncached_in(bald_executable(), dir)
            .args(["-flavor", "darwin", "-arch", "arm64", "-platform_version", "macos", "13", "13"])
            .args(["-sectcreate", segment, "__blob", "blob", "missing.o", "-o", "/dev/null"])
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && stderr.contains(&format!("cannot add a section to {segment}")), "{stderr}");
    }
}

/// An arm64 object defining `_f`, bitcode if `lto`.
fn arm64_object(dir: &std::path::Path, lto: bool) -> Option<std::path::PathBuf> {
    std::fs::write(dir.join("f.c"), "int f(void) { return 1; }\n").unwrap();
    let object = dir.join(if lto { "f.bc" } else { "f.o" });
    let status = std::process::Command::new("clang")
        .args(["--target=arm64-apple-macos13", "-c", "-o"])
        .arg(&object)
        .arg(dir.join("f.c"))
        .args(lto.then_some("-flto"))
        .status()
        .ok()?;
    status.success().then_some(object)
}

fn link_arm64_dylib(dir: &std::path::Path, object: &std::path::Path, args: &[&str]) -> (bool, String) {
    let out = uncached_in(bald_executable(), dir)
        .args(["-flavor", "darwin", "-arch", "arm64", "-platform_version", "macos", "13", "13", "-dylib"])
        .arg(object)
        .args(args)
        .args(["-o", "out.dylib"])
        .output()
        .unwrap();
    (out.status.success(), String::from_utf8_lossy(&out.stderr).into_owned())
}

/// ld64.lld warns about each of these. Bald said nothing, and `-M`, read as
/// GNU ld's, also dropped the file an earlier `-map` asked for.
#[test]
fn ineffective_options_are_reported() {
    let t = TestDir::new();
    let dir = t.dir.path();
    let Some(object) = arm64_object(dir, false) else { return };
    let (linked, stderr) = link_arm64_dylib(dir, &object, &["-map", "out.map", "-M"]);
    assert!(linked && stderr.contains("option -M is ignored"), "{stderr}");
    assert!(std::fs::read_to_string(dir.join("out.map")).unwrap().contains("_f"));
    for (option, warning) in [
        ("-no_pie", "-no_pie ignored for arm64"),
        ("-no_dead_strip_inits_and_terms", "-no_dead_strip_inits_and_terms is deprecated"),
    ] {
        let (linked, stderr) = link_arm64_dylib(dir, &object, &[option]);
        assert!(linked && stderr.contains(warning), "{stderr}");
        assert!(!link_arm64_dylib(dir, &object, &[option, "-fatal_warnings"]).0, "{option}");
    }
}

/// The context-sensitive profile was dropped, so bitcode was compiled
/// without it; ld64.lld fails when the profile cannot be read. Neither
/// linker needs it without bitcode.
#[test]
fn context_sensitive_profiles_are_refused_for_bitcode() {
    let t = TestDir::new();
    let dir = t.dir.path();
    let (Some(native), Some(bitcode)) = (arm64_object(dir, false), arm64_object(dir, true)) else { return };
    for option in ["--cs-profile-generate", "--cs-profile-path=missing.profdata"] {
        let (linked, stderr) = link_arm64_dylib(dir, &native, &[option]);
        assert!(linked && stderr.is_empty(), "{stderr}");
        let (linked, stderr) = link_arm64_dylib(dir, &bitcode, &[option]);
        let name = option.split('=').next().unwrap();
        assert!(!linked && stderr.contains(&format!("{name} is not supported for Mach-O LTO")), "{stderr}");
    }
}
