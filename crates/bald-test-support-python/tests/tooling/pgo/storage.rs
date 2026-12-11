use std::ffi::OsStr;
use std::fs;
use std::path::Path;
use std::process::Command;

use serde_json::{Value, json};

use super::super::{evaluate, executable, successful, workspace};

fn storage(action: &str, source: &Path, destination: &Path) -> Value {
    evaluate(
        r#"from pathlib import Path
storage = load_script("pgo-storage.py")
action, source, destination = data
try:
    getattr(storage, action)(Path(source), Path(destination))
except (FileNotFoundError, EOFError) as e:
    result = type(e).__name__
else:
    result = None"#,
        json!([action, source, destination]),
    )
}

fn successful_storage(action: &str, source: &Path, destination: &Path) {
    let result = storage(action, source, destination);
    assert!(result.is_null(), "{action} {source:?} -> {destination:?}: {result}");
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn compressed_profile_round_trips_deterministically_and_refreshes_stale_cache() {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    let raw = root.join("raw");
    let archive = root.join("raw.gz");
    let cached = root.join("cached");
    let data: Vec<_> = (0u8..=255).cycle().take(256_000).collect();
    fs::write(&raw, &data).unwrap();
    successful_storage("pack", &raw, &archive);
    let first = fs::read(&archive).unwrap();
    successful_storage("pack", &raw, &archive);
    assert_eq!(fs::read(&archive).unwrap(), first);
    successful_storage("unpack", &archive, &cached);
    assert_eq!(fs::read(&cached).unwrap(), data);
    let modified = fs::metadata(&cached).unwrap().modified().unwrap();
    successful_storage("unpack", &archive, &cached);
    assert_eq!(fs::metadata(&cached).unwrap().modified().unwrap(), modified);
    fs::write(&cached, b"stale checkout cache").unwrap();
    successful_storage("unpack", &archive, &cached);
    assert_eq!(fs::read(&cached).unwrap(), data);
    fs::write(&raw, b"newly trained counters").unwrap();
    successful_storage("pack", &raw, &archive);
    successful_storage("unpack", &archive, &cached);
    assert_eq!(fs::read(&cached).unwrap(), fs::read(&raw).unwrap());
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn missing_and_corrupt_profiles_preserve_existing_cache() {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    let raw = root.join("raw");
    let archive = root.join("raw.gz");
    fs::write(&raw, b"previous good counters").unwrap();
    assert_eq!(storage("unpack", &archive, &raw), "FileNotFoundError");
    assert_eq!(fs::read(&raw).unwrap(), b"previous good counters");
    successful_storage("pack", &raw, &archive);
    let mut truncated = fs::read(&archive).unwrap();
    truncated.truncate(truncated.len() - 4);
    fs::write(&archive, truncated).unwrap();
    assert_eq!(storage("unpack", &archive, &raw), "EOFError");
    assert_eq!(fs::read(&raw).unwrap(), b"previous good counters");
    let mut files: Vec<_> = fs::read_dir(root).unwrap().map(|p| p.unwrap().file_name()).collect();
    files.sort();
    assert_eq!(files, ["raw", "raw.gz"]);
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn training_merges_only_linker_profiles_and_installs_the_archive() {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    let scripts = root.join("scripts");
    let fake_bin = root.join("bin");
    let sysroot = root.join("sysroot");
    let host = "x86_64-unknown-linux-gnu";
    let tools = sysroot.join("lib/rustlib").join(host).join("bin");
    for directory in [&scripts, &fake_bin, &root.join("pgo"), &tools] {
        fs::create_dir_all(directory).unwrap();
    }
    for name in ["pgo-train.sh", "pgo-profile-paths.sh", "pgo-storage.py"] {
        fs::copy(workspace().join("scripts").join(name), scripts.join(name)).unwrap();
    }
    executable(&scripts.join("pgo-source-key.py"), "#!/bin/sh\nprintf 'fixed-key\\n'\n");
    executable(
        &fake_bin.join("rustc"),
        "#!/bin/sh\ncase \"$1\" in --print) printf '%s\\n' \"$TEST_SYSROOT\";; *) printf 'host: %s\\n' \"$TEST_HOST\";; esac\n",
    );
    executable(&fake_bin.join("cargo"), "#!/bin/sh\nprintf compiler-only > \"$LLVM_PROFILE_FILE\"\n");
    executable(&fake_bin.join("training-link"), "#!/bin/sh\nprintf linker-only > \"$LLVM_PROFILE_FILE\"\n");
    executable(
        &tools.join("llvm-profdata"),
        "#!/bin/sh\nset -eu\nprintf '%s\\n' \"$@\" > \"$TEST_MERGE_ARGS\"\ncat \"$5\" > \"$4\"\n",
    );
    let path = std::env::join_paths(
        std::iter::once(fake_bin).chain(std::env::split_paths(&std::env::var_os("PATH").unwrap())),
    )
    .unwrap();
    let wrong = root.join("wrong.profraw");
    let log = root.join("merge-arguments");
    successful(
        Command::new("sh")
            .arg(scripts.join("pgo-train.sh"))
            .arg("training-link")
            .env("PATH", path)
            .env("BALD_PGO_TMPDIR", root)
            .env("LLVM_PROFILE_FILE", &wrong)
            .env("TEST_SYSROOT", &sysroot)
            .env("TEST_HOST", host)
            .env("TEST_MERGE_ARGS", &log)
            .env_remove("BALD_PGO_BUILD_ONLY")
            .env_remove("BALD_PGO_PREBUILT")
            .env_remove("BALD_PGO_OUT")
            .env_remove("BALD_PGO_SHARDS"),
    );
    let args = fs::read_to_string(&log).unwrap();
    let args: Vec<_> = args.lines().collect();
    assert_eq!(args.len(), 5, "{args:?}");
    assert_eq!(&args[..3], ["merge", "--sparse", "-o"]);
    assert_eq!(Path::new(args[4]).parent().unwrap().file_name(), Some(OsStr::new("run")));
    let raw = root.join("pgo").join(format!("bald.{host}.profdata"));
    assert_eq!(fs::read(&raw).unwrap(), b"linker-only");
    fs::remove_file(&raw).unwrap();
    successful_storage("unpack", &raw.with_extension("profdata.gz"), &raw);
    assert_eq!(fs::read(&raw).unwrap(), b"linker-only");
    assert!(!wrong.exists());
}
