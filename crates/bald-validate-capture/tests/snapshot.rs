#![cfg(all(target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate_capture::{Record, replay};
use bald_validate_invocation::Driver;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::fs;
use std::path::Path;

/// Spawning forks this test binary. A file another test thread is still
/// writing stays open in the child until its exec, and that late close
/// reaches a capture's watch as a write. Fixture writes and spawns exclude
/// each other; `Command::spawn` returns once the child has exec'd.
#[expect(clippy::disallowed_types, reason = "validator crates do not depend on Bald's crates, bald_par included")]
static FORK: std::sync::Mutex<()> = std::sync::Mutex::new(());

fn forking<R>(f: impl FnOnce() -> R) -> R {
    let _held = FORK.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    f()
}

fn write(path: impl AsRef<Path>, data: impl AsRef<[u8]>) -> std::io::Result<()> {
    forking(|| fs::write(path, data))
}

fn spawn(command: &mut std::process::Command) -> std::process::Child {
    forking(|| command.spawn()).unwrap()
}

fn hash(bytes: &[u8]) -> String {
    use std::fmt::Write;
    let mut name = String::new();
    for byte in Sha256::digest(bytes) {
        write!(name, "{byte:02x}").unwrap();
    }
    name
}

fn fixture(dir: &Path) -> Record {
    for sub in ["early", "late"] {
        fs::create_dir(dir.join(sub)).unwrap();
    }
    for (name, data) in [
        ("ld.bfd", "driver"),
        ("outer", "--gc-sections @inner -o app"),
        ("inner", "-Learly -Llate entry.o -lpick"),
        ("entry.o", "\x7fELFentry"),
        ("late/libpick.a", "!<arch>\n"),
        ("app", "image"),
    ] {
        write(dir.join(name), data).unwrap();
    }
    record_for(dir)
}

fn record_for(dir: &Path) -> Record {
    // Same shape as scripts/capture-linker-invocation.py, excluding argv[0].
    serde_json::from_value(json!({
        "argv": ["-static", "--no-incremental", "@outer"],
        "cwd": dir,
        "environment": {"COLLECT_GCC": "gcc"}
    }))
    .unwrap()
}

#[test]
fn a_moved_snapshot_replays_without_any_of_the_original_files() {
    let source = tempfile::tempdir().unwrap();
    let dst = tempfile::tempdir().unwrap();
    let root = source.path();
    let dir = dst.path().join("frozen");
    let pin = fixture(root).prepare(&root.join("ld.bfd")).unwrap().seal(&dir).unwrap();
    assert_eq!(pin, hash(&fs::read(dir.join("manifest.json")).unwrap()));
    let moved = dst.path().join("moved");
    fs::rename(dir, &moved).unwrap();
    let original = root.to_path_buf();
    source.close().unwrap();
    let replayed = replay(&moved, &pin).unwrap();
    let cmd = replayed.invocation;
    assert_eq!(cmd.cwd, original);
    assert_eq!(cmd.driver, Driver::Gnu);
    assert_eq!(cmd.argv[0], original.join("ld.bfd"));
    assert_eq!(cmd.responses.len(), 2);
    assert!(cmd.unchecked.is_empty() && cmd.gc_sections && cmd.no_incremental);
    assert_eq!(cmd.inputs[1].missing, [original.join("early/libpick.a")]);
    assert_eq!(cmd.inputs[1].path, original.join("late/libpick.a"));
    assert_eq!(cmd.inputs[1].bytes.as_ref(), b"!<arch>\n");
    assert_eq!(replayed.environment["COLLECT_GCC"], "gcc");
    assert_eq!(replayed.driver_sha256, hash(b"driver"));
    assert_eq!(replayed.image, b"image");
}

#[test]
fn sealing_rechecks_every_lookup_including_absent_candidates() {
    for file in ["early/libpick.a", "late/libpick.a", "entry.o", "inner", "ld.bfd"] {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        let prepared = fixture(root).prepare(&root.join("ld.bfd")).unwrap();
        write(root.join(file), "changed").unwrap();
        let dir = root.join("snap");
        assert!(prepared.seal(&dir).is_err(), "{file}");
        assert!(!dir.join("manifest.json").exists());
    }
}

#[test]
fn a_pin_binds_every_path_and_digest_and_even_repinned_records_need_all_observations() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let dir = root.join("snapshot");
    let pin = fixture(root).prepare(&root.join("ld.bfd")).unwrap().seal(&dir).unwrap();
    assert!(replay(&dir, &hash(b"incorrect pin")).is_err());
    let file = dir.join("manifest.json");
    let original: Value = serde_json::from_slice(&fs::read(&file).unwrap()).unwrap();
    for change in 0..7 {
        let mut bad = original.clone();
        let rows = bad["files"].as_array_mut().unwrap();
        match change {
            0 => rows.retain(|row| row["sha256"] != Value::Null),
            1 => rows.swap(0, 1),
            2 => rows.push(rows[0].clone()),
            3 => rows[0]["sha256"] = json!("../../inner"),
            4 => bad["record"]["environment"]["UNRELATED"] = json!("outside allowlist"),
            5 => bad["version"] = json!(999),
            _ => bad["output_sha256"] = json!("../app"),
        }
        let bytes = serde_json::to_vec(&bad).unwrap();
        write(&file, &bytes).unwrap();
        assert!(replay(&dir, &pin).is_err(), "{change}");
        assert!(replay(&dir, &hash(&bytes)).is_err(), "{change}");
    }
}

fn read_manifest(dir: &Path) -> Value {
    serde_json::from_slice(&fs::read(dir.join("manifest.json")).unwrap()).unwrap()
}

fn reject_repinned(dir: &Path, manifest: &Value, reason: &str) {
    let bytes = serde_json::to_vec(manifest).unwrap();
    write(dir.join("manifest.json"), &bytes).unwrap();
    let error = replay(dir, &hash(&bytes)).err().expect("accepted incomplete or inconsistent observations");
    assert!(error.to_string().contains(reason), "{error}");
}

#[test]
fn earlier_library_lookups_require_an_explicit_negative_result() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let dir = root.join("snapshot");
    let pin = fixture(root).prepare(&root.join("ld.bfd")).unwrap().seal(&dir).unwrap();
    let saved = replay(&dir, &pin).unwrap();
    assert_eq!(saved.invocation.inputs[1].missing, [root.join("early/libpick.a")]);
    let mut manifest = read_manifest(&dir);
    let row = manifest["files"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| row["path"] == json!(root.join("early/libpick.a")))
        .unwrap();
    assert_eq!(row.as_object_mut().unwrap().remove("sha256"), Some(Value::Null));
    // The new digest authenticates a path but no outcome for the lookup.
    reject_repinned(&dir, &manifest, "missing field `sha256`");
}

#[test]
fn alias_lookups_cannot_disagree_about_which_library_exists() {
    let source = tempfile::tempdir().unwrap();
    let destination = tempfile::tempdir().unwrap();
    let root = source.path();
    let record = fixture(root);
    write(root.join("inner"), "-Learly -L./early -Llate entry.o -lpick").unwrap();
    let dir = destination.path().join("snapshot");
    let pin = record.prepare(&root.join("ld.bfd")).unwrap().seal(&dir).unwrap();
    source.close().unwrap();
    let saved = replay(&dir, &pin).unwrap();
    assert_eq!(saved.invocation.inputs[1].missing.len(), 2);
    let mut manifest = read_manifest(&dir);
    let rows = manifest["files"].as_array_mut().unwrap();
    // Claim a successful lookup through ./early, preserving the exact
    // order and all bytes of the selected archive. Search now stops here.
    let provider = rows.pop().unwrap();
    let second = rows.last_mut().unwrap();
    assert_eq!(second["sha256"], Value::Null);
    second["sha256"] = provider["sha256"].clone();
    reject_repinned(&dir, &manifest, "inconsistent observations");
}

#[test]
fn aliases_preserve_input_occurrences_and_do_not_simplify_dot_dot() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let mut record = fixture(root);
    fs::create_dir_all(root.join("deep/nested")).unwrap();
    write(root.join("deep/entry.o"), "\x7fELFother").unwrap();
    std::os::unix::fs::symlink("deep/nested", root.join("through")).unwrap();
    record.argv.extend(["./entry.o".into(), "through/../entry.o".into()]);
    let dir = root.join("snapshot");
    let pin = record.prepare(&root.join("ld.bfd")).unwrap().seal(&dir).unwrap();
    let files = replay(&dir, &pin).unwrap().invocation.inputs;
    assert_eq!(files.len(), 4);
    assert_eq!(files[0].bytes, files[2].bytes);
    assert_ne!(files[0].bytes, files[3].bytes);
    let mut manifest = read_manifest(&dir);
    let rows = manifest["files"].as_array_mut().unwrap();
    let n = rows.len();
    assert_eq!(rows[n - 2]["path"], json!(root.join("./entry.o")));
    rows[n - 2]["sha256"] = rows[n - 1]["sha256"].clone();
    reject_repinned(&dir, &manifest, "inconsistent observations");
}

#[test]
fn reusing_a_path_for_the_driver_or_output_cannot_change_its_content() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let mut record = fixture(root);
    write(root.join("ld.bfd"), "\x7fELFdriver").unwrap();
    record.argv.push("./ld.bfd".into());
    let dir = root.join("snapshot");
    let pin = record.prepare(&root.join("ld.bfd")).unwrap().seal(&dir).unwrap();
    replay(&dir, &pin).unwrap();
    let original = read_manifest(&dir);
    for driver in [true, false] {
        let mut bad = original.clone();
        if driver {
            bad["driver_sha256"] = json!(hash(b"other driver"));
        } else {
            bad["record"]["argv"].as_array_mut().unwrap().extend([json!("-o"), json!("./entry.o")]);
        }
        reject_repinned(&dir, &bad, "inconsistent observations");
    }
}

#[test]
fn replay_rejects_missing_blobs_even_when_original_files_still_exist() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let dir = root.join("snapshot");
    let pin = fixture(root).prepare(&root.join("ld.bfd")).unwrap().seal(&dir).unwrap();
    for name in ["entry.o", "inner", "outer", "late/libpick.a", "app"] {
        let bytes = fs::read(root.join(name)).unwrap();
        let blob = dir.join(hash(&bytes));
        fs::remove_file(&blob).unwrap();
        assert!(replay(&dir, &pin).is_err(), "{name}");
        let mut wrong = bytes.clone();
        wrong[0] ^= 1;
        write(&blob, wrong).unwrap();
        assert!(replay(&dir, &pin).is_err(), "{name}");
        fs::remove_file(&blob).unwrap();
        std::os::unix::fs::symlink(root.join(name), &blob).unwrap();
        assert!(replay(&dir, &pin).is_err(), "{name}");
        fs::remove_file(&blob).unwrap();
        write(&blob, bytes).unwrap();
    }
    replay(&dir, &pin).unwrap();
}

#[test]
fn edit_spacing_is_recorded_and_accepts_only_the_deterministic_mode() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let mut record = fixture(root);
    let setting = "BALD_INTERNAL_REPLACE_SPACING";
    record.environment.insert(setting.into(), "0".into());
    let dir = root.join("frozen");
    let pin = record.prepare(&root.join("ld.bfd")).unwrap().seal(&dir).unwrap();
    assert_eq!(replay(&dir, &pin).unwrap().environment[setting], "0");
    for value in ["eager", "", "00"] {
        let mut record = record_for(root);
        record.environment.insert(setting.into(), value.into());
        assert!(record.prepare(&root.join("ld.bfd")).is_err());
    }
}

#[test]
fn unrecorded_environment_and_unknown_input_dependencies_block_capture() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let mut record = fixture(root);
    record.environment.insert("UNRELATED".into(), "outside allowlist".into());
    assert!(record.prepare(&root.join("ld.bfd")).is_err());
    let record = Record { cwd: root.into(), argv: vec!["other.o".into()], environment: Default::default() };
    write(root.join("other.o"), "not an input format").unwrap();
    assert!(record.prepare(&root.join("ld.bfd")).is_err());
}

#[test]
#[cfg(target_arch = "x86_64")]
fn inventory_retains_unchecked_switches_and_seals_unused_thin_members() {
    use std::process::Command;

    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let mut record = fixture(root);
    record.argv.extend(["--strip-debug".into(), "thin.a".into()]);
    write(root.join("member.s"), ".global unused\nunused: .byte 1\n").unwrap();
    assert!(spawn(Command::new("as").args(["-o", "member.o", "member.s"]).current_dir(root)).wait().unwrap().success());
    assert!(spawn(Command::new("ar").args(["crsT", "thin.a", "member.o"]).current_dir(root)).wait().unwrap().success());
    let dir = root.join("snapshot");
    let pin = record.prepare(&root.join("ld.bfd")).unwrap().seal(&dir).unwrap();
    let saved = replay(&dir, &pin).unwrap();
    assert_eq!(saved.invocation.unchecked, ["--strip-debug"]);
    let member = fs::read(root.join("member.o")).unwrap();
    assert_eq!(saved.invocation.inputs[2].thin[0].as_ref(), member);
    fs::remove_file(dir.join(hash(&member))).unwrap();
    assert!(replay(&dir, &pin).is_err());
}

#[test]
fn binary_input_tails_are_sealed_and_rechecked_even_for_repeated_digests() {
    let source = tempfile::tempdir().unwrap();
    let root = source.path();
    let mut record = fixture(root);
    let mut object = vec![0; 3 * 65536 + 1];
    object[..4].copy_from_slice(b"\x7fELF");
    object[2 * 65536] = 123;
    let mut archive = object.clone();
    archive[..8].copy_from_slice(b"!<arch>\n");
    record.argv.push("twin.o".into());
    for name in ["entry.o", "twin.o", "app"] {
        write(root.join(name), &object).unwrap();
    }
    write(root.join("late/libpick.a"), &archive).unwrap();
    let retry = Record { cwd: root.into(), argv: record.argv.clone(), environment: Default::default() };
    let prepared = record.prepare(&root.join("ld.bfd")).unwrap();
    let mut changed = object.clone();
    *changed.last_mut().unwrap() = 1;
    write(root.join("twin.o"), &changed).unwrap();
    let stale = root.join("stale");
    assert!(prepared.seal(&stale).is_err());
    assert!(!stale.join("manifest.json").exists());
    write(root.join("twin.o"), &object).unwrap();

    let dir = root.join("sealed");
    let pin = retry.prepare(&root.join("ld.bfd")).unwrap().seal(&dir).unwrap();
    let frozen = replay(&dir, &pin).unwrap();
    assert_eq!(frozen.image, object);
    assert_eq!(frozen.invocation.inputs[1].bytes.as_ref(), archive);
    assert_eq!(frozen.invocation.inputs[2].bytes.as_ref(), object);
    assert!(!dir.join("output.tmp").exists());
    write(dir.join(hash(&object)), changed).unwrap();
    assert!(replay(&dir, &pin).is_err());
}

#[test]
fn an_archive_magic_prefix_alone_cannot_shorten_a_response_file() {
    let source = tempfile::tempdir().unwrap();
    let root = source.path();
    let mut record = fixture(root);
    record.argv = vec!["@outer".into()];
    write(root.join("!<arch>"), b"\x7fELF\0").unwrap();
    let text = format!("!<arch>\n{} -o app", " ".repeat(70000));
    write(root.join("outer"), &text).unwrap();
    let dir = root.join("sealed");
    let pin = record.prepare(&root.join("ld.bfd")).unwrap().seal(&dir).unwrap();
    let saved = replay(&dir, &pin).unwrap();
    assert_eq!(saved.invocation.responses[0].1.as_ref(), text.as_bytes());
    assert_eq!(saved.invocation.output, root.join("app"));
}

#[test]
fn shared_snapshots_reuse_only_immutable_blobs_and_remain_independently_replayable() {
    use std::os::unix::fs::MetadataExt;
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let driver = root.join("ld.bfd");
    let first = root.join("first");
    let same = root.join("same");
    let next = root.join("next");
    let pin = fixture(root).prepare(&driver).unwrap().seal(&first).unwrap();
    assert_eq!(record_for(root).prepare(&driver).unwrap().seal_shared(&same, &first).unwrap(), pin);
    let ino = |path| fs::metadata(path).unwrap().ino();
    for file in ["entry.o", "app"] {
        let path = root.join(file);
        let digest = hash(&fs::read(&path).unwrap());
        assert_eq!(ino(first.join(&digest)), ino(same.join(&digest)));
        assert_ne!(ino(first.join(digest)), ino(path));
    }
    write(root.join("app"), b"new output").unwrap();
    let changed = record_for(root).prepare(&driver).unwrap().seal_shared(&next, &same).unwrap();
    assert_ne!(pin, changed);
    fs::remove_dir_all(&first).unwrap();
    assert_eq!(replay(&same, &pin).unwrap().image, b"image");
    fs::remove_dir_all(&same).unwrap();
    assert_eq!(replay(&next, &changed).unwrap().image, b"new output");
}

#[test]
fn sharing_rechecks_inputs_and_rejects_bad_blobs_before_publication() {
    for case in 0..7 {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        let driver = root.join("ld.bfd");
        let prior = root.join("prior");
        let next = root.join("next");
        let record = fixture(root);
        let source = root.join("entry.o");
        let blob = prior.join(hash(&fs::read(&source).unwrap()));
        record_for(root).prepare(&driver).unwrap().seal(&prior).unwrap();
        let stage = record.prepare(&driver).unwrap();
        match case {
            0 => write(&source, b"\x7fELFother").unwrap(),
            1 => write(&blob, b"\x7fELFother").unwrap(),
            2 => write(&blob, b"\x7fELFentr").unwrap(),
            3 => write(&blob, b"\x7fELFentryx").unwrap(),
            4 => {
                fs::remove_file(&blob).unwrap();
                std::os::unix::fs::symlink(&source, &blob).unwrap();
            }
            5 => write(prior.join(hash(b"image")), b"imagex").unwrap(),
            _ => fs::remove_file(prior.join("manifest.json")).unwrap(),
        }
        assert!(stage.seal_shared(&next, &prior).is_err(), "{case}");
        assert!(!next.join("manifest.json").exists(), "{case}");
    }
}

#[test]
fn prelinked_inputs_do_not_change_status_time_during_publication() {
    use std::os::unix::fs::MetadataExt;
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let prior = root.join("original");
    let driver = root.join("ld.bfd");
    let pin = fixture(root).prepare(&driver).unwrap().seal(&prior).unwrap();
    let name = hash(b"\x7fELFentry");
    let source = prior.join(&name);
    let next = root.join("staging");
    fs::create_dir(&next).unwrap();
    fs::hard_link(&source, next.join(&name)).unwrap();
    fs::remove_file(root.join("entry.o")).unwrap();
    std::os::unix::fs::symlink(&source, root.join("entry.o")).unwrap();
    let identity = || {
        let info = source.metadata().unwrap();
        (info.ino(), info.nlink(), info.ctime(), info.ctime_nsec())
    };
    let before = identity();
    let saved = record_for(root).prepare(&driver).unwrap().seal_prelinked(&next, &prior).unwrap();
    assert_eq!(pin, saved);
    assert_eq!(identity(), before);
    assert_eq!(next.join(&name).metadata().unwrap().ino(), before.0);
    replay(&next, &saved).unwrap();
    assert!(record_for(root).prepare(&driver).unwrap().seal_prelinked(&next, &prior).is_err());
    replay(&next, &saved).unwrap();
}

#[test]
fn prelinked_blobs_require_the_exact_bytes_and_no_extras() {
    for case in 0..5 {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        let prior = root.join("original");
        let driver = root.join("ld.bfd");
        fixture(root).prepare(&driver).unwrap().seal(&prior).unwrap();
        let next = root.join("staging");
        fs::create_dir(&next).unwrap();
        let blob = next.join(hash(b"\x7fELFentry"));
        let prepared = record_for(root).prepare(&driver).unwrap();
        match case {
            0 => write(next.join(hash(b"other")), b"other").unwrap(),
            1 => write(&blob, b"\x7fELFother").unwrap(),
            2 => std::os::unix::fs::symlink(root.join("entry.o"), &blob).unwrap(),
            3 => fs::create_dir(&blob).unwrap(),
            _ => {
                write(&blob, b"\x7fELFentry").unwrap();
                write(root.join("entry.o"), b"\x7fELFother").unwrap();
            }
        }
        assert!(prepared.seal_prelinked(&next, &prior).is_err(), "{case}");
        assert!(!next.join("manifest.json").exists(), "{case}");
    }
}

#[test]
fn a_second_replay_can_reuse_equal_inputs_only_after_rechecking_the_blob() {
    use bald_validate_capture::replay_reusing;
    use std::sync::Arc;
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let driver = root.join("ld.bfd");
    let cold = root.join("cold");
    let changed = root.join("changed");
    let pin = fixture(root).prepare(&driver).unwrap().seal(&cold).unwrap();
    let initial = replay(&cold, &pin).unwrap().invocation;
    write(root.join("entry.o"), b"\x7fELFother").unwrap();
    write(root.join("app"), b"new output").unwrap();
    let pin = record_for(root).prepare(&driver).unwrap().seal(&changed).unwrap();
    let checked = replay_reusing(&changed, &pin, Some(&initial)).unwrap();
    assert_eq!(checked.invocation, replay(&changed, &pin).unwrap().invocation);
    assert_eq!(checked.image, b"new output");
    assert_eq!(checked.invocation.inputs[0].bytes.as_ref(), b"\x7fELFother");
    assert!(!Arc::ptr_eq(&checked.invocation.inputs[0].bytes, &initial.inputs[0].bytes));
    assert!(Arc::ptr_eq(&checked.invocation.inputs[1].bytes, &initial.inputs[1].bytes));
    let unchanged = changed.join(hash(&initial.inputs[1].bytes));
    write(&unchanged, b"!<arch>X").unwrap();
    assert!(replay_reusing(&changed, &pin, Some(&initial)).is_err());
    fs::remove_file(unchanged).unwrap();
    assert!(replay_reusing(&changed, &pin, Some(&initial)).is_err());
}

#[test]
fn command_line_replays_in_history_order_and_requires_every_snapshot() {
    use bald_validate_capture::files::captures;
    use std::ffi::OsString;
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let driver = root.join("ld.bfd");
    fixture(root);
    let mut args = Vec::<OsString>::new();
    for name in ["latest", "cold", "edit"] {
        let dir = root.join(name);
        write(root.join("app"), name).unwrap();
        let pin = record_for(root).prepare(&driver).unwrap().seal(&dir).unwrap();
        if !args.is_empty() {
            args.push("--after".into());
        }
        args.extend([dir.into_os_string(), pin.into()]);
    }
    let (first, rest) = captures(args.clone().into_iter()).unwrap();
    let start = first.load(None).unwrap();
    assert_eq!(start.image, b"cold");
    assert_eq!(rest.len(), 2);
    let edit = rest[0].load(Some(start)).unwrap();
    assert_eq!(edit.image, b"edit");
    let current = rest[1].load(Some(edit)).unwrap();
    assert_eq!(current.image, b"latest");
    fs::remove_file(root.join("edit/manifest.json")).unwrap();
    assert!(rest[0].load(Some(current)).is_err());

    let (single, empty) = captures(args[..2].iter().cloned()).unwrap();
    assert!(empty.is_empty());
    assert_eq!(single.load(None).unwrap().image, b"latest");
    for cut in [0, 1, 3, 4, 6, 7] {
        assert!(captures(args[..cut].iter().cloned()).is_err());
    }
    for i in [1, 2, 4, 5, 7] {
        let mut bad = args.clone();
        bad[i] = "unknown".into();
        assert!(captures(bad.into_iter()).is_err());
    }
}

#[test]
fn retained_members_are_exact_views_of_the_original_inputs() {
    use bald_validate_capture::members::Members;
    use std::sync::Arc;
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let driver = root.join("ld.bfd");
    let cold = root.join("cold");
    let pin = fixture(root).prepare(&driver).unwrap().seal(&cold).unwrap();
    let mut files = replay(&cold, &pin).unwrap().invocation.inputs;
    files[1].thin.push(Arc::from(&b"thin"[..]));
    let whole = files[0].bytes.as_ref();
    let part = &files[1].bytes[2..6];
    let thin = files[1].thin[0].as_ref();
    let order = [part, whole, part, thin];
    let saved = Members::record(&files, &order).unwrap();
    assert_eq!(saved.whole_path(1), Some(files[0].path.as_path()));
    for i in [0, 2, 3] {
        assert!(saved.whole_path(i).is_none());
    }
    let mut alias = files[0].clone();
    alias.path = root.join("alias.o");
    let duplicated = Members::record(&[files[0].clone(), alias], &[whole]).unwrap();
    assert!(duplicated.whole_path(0).is_none());
    for (&actual, expected) in saved.views().iter().zip(order) {
        assert!(std::ptr::eq(actual, expected));
    }
    let copy = part.to_vec();
    assert!(Members::record(&files, &[&copy]).is_none());
    assert!(Members::record(&files, &[&part[..0]]).is_none());
    drop(files);
    assert_eq!(saved.views(), [b"arch".as_slice(), b"\x7fELFentry", b"arch", b"thin"]);
}

#[test]
fn rooted_response_snapshot_rechecks_prior_candidates_and_needs_no_host_tree() {
    let source = tempfile::tempdir().unwrap();
    let destination = tempfile::tempdir().unwrap();
    let cwd = source.path().to_path_buf();
    let snapshot = destination.path().join("snapshot");
    let driver = cwd.join("ld.lld");
    for directory in ["image/obj", "image/first", "image/lib", "image/bin"] {
        fs::create_dir_all(cwd.join(directory)).unwrap();
    }
    for (name, data) in [
        ("ld.lld", "driver"),
        ("rsp", "--chroot image @inner -o /bin/app"),
        ("inner", "/obj/entry.o -L/first -L/lib -lx"),
        ("image/obj/entry.o", "\x7fELFentry"),
        ("image/lib/libx.so", "GROUP ( /obj/x.o )"),
        ("image/obj/x.o", "\x7fELFprovider"),
        ("image/bin/app", "rooted image"),
    ] {
        write(cwd.join(name), data).unwrap();
    }
    let prepare = || {
        Record {
            cwd: cwd.clone(),
            argv: vec!["--no-incremental".into(), "@rsp".into()],
            environment: Default::default(),
        }
        .prepare(&driver)
        .unwrap()
    };
    let prepared = prepare();
    let earlier = cwd.join("image/first/libx.a");
    write(&earlier, "!<arch>\n").unwrap();
    assert!(prepared.seal(&destination.path().join("changed")).is_err());
    fs::remove_file(&earlier).unwrap();
    let pin = prepare().seal(&snapshot).unwrap();
    source.close().unwrap();
    let saved = replay(&snapshot, &pin).unwrap();
    let link = saved.invocation;
    assert_eq!(link.responses.len(), 2);
    assert_eq!(link.inputs[0].path, cwd.join("image/obj/entry.o"));
    assert_eq!(link.inputs[1].bytes.as_ref(), b"\x7fELFprovider");
    assert_eq!(link.scripts[0].file.missing, [cwd.join("image/first/libx.so"), earlier]);
    assert_eq!(link.output, cwd.join("image/bin/app"));
    assert_eq!(saved.image, b"rooted image");
}

#[test]
fn equal_bytes_do_not_excuse_a_different_file_generation() {
    for file in ["entry.o", "ld.bfd", "late/libpick.a", "inner"] {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        let stage = fixture(root).prepare(&root.join("ld.bfd")).unwrap();
        let path = root.join(file);
        let bytes = fs::read(&path).unwrap();
        write(&path, "what the linker could have seen").unwrap();
        write(root.join("replacement"), bytes).unwrap();
        fs::rename(root.join("replacement"), &path).unwrap();
        let dir = root.join("snapshot");
        let error = stage.seal(&dir).unwrap_err();
        assert!(error.to_string().contains("generation changed"), "{file}: {error}");
        assert!(!dir.join("manifest.json").exists());
    }
}

#[test]
fn nested_responses_and_scripts_survive_removing_a_symlinked_sdk() {
    for driver in ["ld.bfd", "ld.lld"] {
        let source = tempfile::tempdir().unwrap();
        let destination = tempfile::tempdir().unwrap();
        let root = source.path().to_owned();
        for dir in ["real sdk/lib", "real sdk/lib extra", "rsp dir"] {
            fs::create_dir_all(root.join(dir)).unwrap();
        }
        std::os::unix::fs::symlink("real sdk", root.join("sdk")).unwrap();
        for (name, contents) in [
            (driver, "driver"),
            ("rsp dir/outer", r#"--sysroot=sdk -static @inner\ rsp -o app\ name"#),
            ("inner rsp", r#""st art.o" -L=/early -L=/early -L=/lib -lscript"#),
            ("st art.o", "\x7fELFentry"),
            ("real sdk/lib/libscript.a", r#"SEARCH_DIR("sdk/lib extra") INCLUDE "inner inc.ld""#),
            ("real sdk/lib extra/inner inc.ld", "GROUP( -lhello )"),
            ("real sdk/lib extra/libhello.a", "!<arch>\n"),
            ("app name", "result"),
        ] {
            write(root.join(name), contents).unwrap();
        }
        let prepare = || {
            Record { cwd: root.clone(), argv: vec!["@rsp dir/outer".into()], environment: Default::default() }
                .prepare(&root.join(driver))
                .unwrap()
        };
        let pending = prepare();
        write(root.join("inner inc.ld"), "GROUP( -lhello )").unwrap();
        let error = pending.seal(&root.join("changed")).unwrap_err();
        assert!(error.to_string().contains("search result changed"), "{error}");
        fs::remove_file(root.join("inner inc.ld")).unwrap();

        let saved = root.join("snapshot");
        let pin = prepare().seal(&saved).unwrap();
        let moved = destination.path().join("copy");
        fs::create_dir(&moved).unwrap();
        for entry in fs::read_dir(saved).unwrap() {
            let entry = entry.unwrap();
            forking(|| fs::copy(entry.path(), moved.join(entry.file_name()))).unwrap();
        }
        source.close().unwrap();
        let cmd = replay(&moved, &pin).unwrap().invocation;
        assert_eq!(cmd.output, root.join("app name"));
        assert_eq!(cmd.inputs[0].path, root.join("st art.o"));
        assert_eq!(cmd.inputs[1].path, root.join("sdk/lib extra/libhello.a"));
        assert_eq!(cmd.scripts[1].file.path, root.join("sdk/lib extra/inner inc.ld"));
        let duplicate = root.join("sdk/early/inner inc.ld");
        assert_eq!(
            cmd.scripts[1].file.missing,
            [root.join("inner inc.ld"), duplicate.clone(), duplicate, root.join("sdk/lib/inner inc.ld")]
        );
        assert_eq!(cmd.scripts[0].inputs, 1..2);
        assert_eq!(cmd.scripts[1].inputs, 1..2);
        assert!(cmd.inputs[1].group.is_some());
        assert!(cmd.unchecked.is_empty());
        fs::remove_file(moved.join(hash(b"GROUP( -lhello )"))).unwrap();
        assert!(replay(&moved, &pin).is_err());
    }
}

#[test]
fn impossible_process_arguments_and_unrepresentable_paths_are_rejected_at_prepare() {
    use std::os::unix::ffi::OsStrExt;
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let driver = root.join("ld.bfd");
    let mut bad = fixture(root);
    bad.environment.insert("COLLECT_GCC".into(), "gcc\0alias".into());
    assert!(bad.prepare(&driver).is_err());
    let odd = root.join(std::ffi::OsStr::from_bytes(b"\xff"));
    fs::create_dir(&odd).unwrap();
    let record = Record { cwd: odd, argv: vec!["missing.o".into()], environment: Default::default() };
    assert!(matches!(record.prepare(&driver), Err(e) if e.to_string().contains("UTF-8")));
    write(root.join("inner"), b"-Llate \xff.o").unwrap();
    assert!(matches!(record_for(root).prepare(&driver), Err(e) if e.to_string().contains("UTF-8")));
}

#[test]
fn restored_redirects_and_transient_search_hits_prevent_publication() {
    use std::os::unix::fs::symlink;
    for case in ["driver", "script", "sdk", "candidate", "missing-dir", "dangling", "sibling"] {
        let source = tempfile::tempdir().unwrap();
        let dir = source.path();
        let rec = fixture(dir);
        let rename = |a: &str, b: &str| fs::rename(dir.join(a), dir.join(b)).unwrap();
        let temporary = |file: &str| {
            write(dir.join(file), "temporary").unwrap();
            fs::remove_file(dir.join(file)).unwrap();
        };
        rename("ld.bfd", "original");
        symlink("original", dir.join("ld.bfd")).unwrap();
        rename("late", "actual");
        symlink("actual", dir.join("sdk")).unwrap();
        symlink("sdk", dir.join("late")).unwrap();
        if case == "missing-dir" {
            fs::remove_dir(dir.join("early")).unwrap();
        } else if case == "dangling" {
            symlink("../missing.a", dir.join("early/libpick.a")).unwrap();
        } else if case == "script" {
            rename("entry.o", "actual.o");
            write(dir.join("entry.o"), "INPUT(actual.o)").unwrap();
            rename("entry.o", "script");
            symlink("script", dir.join("entry.o")).unwrap();
        }
        let prepared = rec.prepare(&dir.join("ld.bfd")).unwrap();
        match case {
            "candidate" => temporary("early/libpick.a"),
            "missing-dir" => {
                fs::create_dir(dir.join("early")).unwrap();
                temporary("early/libpick.a");
                fs::remove_dir(dir.join("early")).unwrap();
            }
            "dangling" => temporary("missing.a"),
            "sibling" => temporary("early/unrelated.a"),
            _ => {
                let name = match case {
                    "driver" => "ld.bfd",
                    "script" => "entry.o",
                    _ => "sdk",
                };
                rename(name, "saved");
                symlink("early", dir.join(name)).unwrap();
                fs::remove_file(dir.join(name)).unwrap();
                rename("saved", name);
            }
        }
        let snapshot = dir.join("frozen");
        let result = prepared.seal(&snapshot);
        if case == "sibling" {
            result.unwrap();
        } else {
            let error = result.unwrap_err();
            assert!(error.to_string().contains("changed during capture"), "{case}: {error}");
            assert!(!snapshot.join("manifest.json").exists());
        }
    }
}

#[test]
fn closing_a_pre_dirtied_shared_mapping_blocks_publication() {
    use std::io::{Read, Write};
    use std::process::{Command, Stdio};
    let source = tempfile::tempdir().unwrap();
    let root = source.path();
    let record = fixture(root);
    let original = fs::read(root.join("entry.o")).unwrap();
    fs::hard_link(root.join("entry.o"), root.join("alias")).unwrap();
    // Make the page writable before prepare. Neither the second write nor
    // restoration has to update the timestamps or generate IN_MODIFY.
    let mut child = spawn(
        Command::new("python3")
            .current_dir(root)
            .args([
                "-c",
                r#"
import mmap
with open('alias','r+b') as f, mmap.mmap(f.fileno(),0) as m:
    m[5] = m[5]
    print('Y', flush=True)
    input()
    m[5] ^= 1
    m[5] ^= 1
"#,
            ])
            .stdout(Stdio::piped())
            .stdin(Stdio::piped()),
    );
    let mut ready = [0];
    child.stdout.take().unwrap().read_exact(&mut ready).unwrap();
    assert_eq!(&ready, b"Y");
    let prepared = record.prepare(&root.join("ld.bfd")).unwrap();
    child.stdin.take().unwrap().write_all(b"\n").unwrap();
    assert!(child.wait().unwrap().success());
    assert_eq!(fs::read(root.join("entry.o")).unwrap(), original);
    assert!(prepared.seal(&root.join("bundle")).unwrap_err().to_string().contains("changed during capture"));
    assert!(!root.join("bundle/manifest.json").exists());
}

#[test]
fn unobservable_search_directory_is_not_an_ordinary_search_miss() {
    if !Path::new("/proc/version").exists() {
        eprintln!("skipping: /proc/version is not available");
        return;
    }
    let source = tempfile::tempdir().unwrap();
    let root = source.path();
    let record = fixture(root);
    write(root.join("inner"), "-L/proc -Llate entry.o -lpick").unwrap();
    assert!(matches!(record.prepare(&root.join("ld.bfd")), Err(e)
        if e.to_string().contains("unverified capture filesystem")));
}
