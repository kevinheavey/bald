//! Run the unmodified linker constructor, process allocator, page policy
//! and build script together. Keep the actual entry point small enough to
//! test this closure even when unrelated parts of the linker are blocked.
use super::*;

#[test]
#[ignore = "requires the release dependencies, x86-64 GNU/Linux, prlimit, Rattle and Bazel"]
fn compare_the_linkers_process_startup() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (rust, rattle, binary) = super::allocator_exports_tests::images(tmp.path(), true)?;
    let edits = binary["transformations"].as_array().context("missing program adaptations")?;
    let find = |rule: &str| edits.iter().find(|e| e["rule"] == rule).with_context(|| format!("missing {rule}"));
    let elf = find("ELF startup constructor")?;
    assert_eq!(elf["slot"], "SMALL_STARTUP_PAGES");
    assert_eq!(elf["callback"], "allocator::small_startup_pages");
    assert_eq!(elf["custom_allocator"], true);
    assert_eq!(find("program allocator")?["owner"], "GLOBAL");
    assert_eq!(find("hosted process inputs")?["normal"]["args_os"], 1);
    let native = elf["native"].as_array().context("missing native dependencies")?;
    assert!(native.iter().any(|v| v.as_str().is_some_and(|s| s.contains("/mold_mimalloc_sys:retained_"))));
    let check = |image: &Path, limit: &str, overrides: &[(&str, &str)]| -> Result<Vec<u8>> {
        let output = Command::new("prlimit")
            .arg(format!("--as={limit}"))
            .arg("--")
            .arg(image)
            .env_clear()
            .envs(overrides.iter().copied())
            .args(["abc", ""])
            .output()?;
        ensure!(
            output.status.success() && output.stderr.is_empty(),
            "unexpected startup output from {image:?}: {output:?}"
        );
        Ok(output.stdout)
    };
    // The reserve reported by mimalloc is in KiB. A finite limit assigns
    // a quarter to the arena and keeps a smaller explicit setting.
    for (limit, overrides, reserve, set) in [
        ("unlimited", &[][..], 1048576, false),
        ("1073741824", &[][..], 262144, false),
        ("1073741824", &[("MIMALLOC_ARENA_RESERVE", "64MiB")][..], 65536, false),
        ("1073741824", &[("MIMALLOC_ALLOW_THP", "1")][..], 262144, true),
        ("1073741824", &[("mImAlLoC_aLLoW_tHp", "0")][..], 262144, true),
    ] {
        let expected = check(&rust, limit, overrides)?;
        // THP permission can be inherited. Compare the actual policy
        // before and after configure, including the user's overrides.
        let line = std::str::from_utf8(&expected)?;
        assert!(line.starts_with("startup ") && line.ends_with(&format!(" {reserve} {set} 3\n")), "{line:?}");
        assert_eq!(check(&rattle, limit, overrides)?, expected, "{limit} {overrides:?}");
    }
    Ok(())
}
