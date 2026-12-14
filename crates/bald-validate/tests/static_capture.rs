#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]
#![forbid(unsafe_code)]

// The archive member is live, discarded, then live again. The middle
// image can only be explained by authenticating a prior search table.
use bald_validate::{CaptureHistory, Error, validate_after, validate_invocation};
use bald_validate_capture::{EDIT_SPACING, Record, Replay, digest, replay};
use bald_validate_elf::parse;
use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn assemble(dir: &Path, name: &str, body: &str) {
    let source = format!(
        r#".section .text.{name},"ax",@progbits
.globl {name}
.type {name},@function
{name}:
.cfi_startproc
{body}
.cfi_endproc
.size {name},.-{name}
.section .note.GNU-stack,"",@progbits
"#
    );
    fs::write(dir.join("source.s"), source).unwrap();
    let status = Command::new("as").current_dir(dir).args(["--64", "-o", &format!("{name}.o"), "source.s"]).status();
    assert!(status.unwrap().success());
}

struct Stage(PathBuf, String);

impl Stage {
    fn load(&self) -> Replay {
        replay(&self.0, &self.1).unwrap()
    }
}

fn publish(root: &Path, driver: &Path, name: &str, route: &str) -> Stage {
    let cwd = driver.parent().unwrap();
    let argv = [
        "-static",
        "--incremental",
        "--gc-sections",
        "--eh-frame-hdr",
        "--no-fork",
        "--threads=1",
        "--stats",
        "-o",
        "app",
        "_start.o",
        "@inputs.rsp",
    ];
    let record = Record {
        cwd: cwd.into(),
        argv: argv.map(String::from).to_vec(),
        environment: [(EDIT_SPACING.to_owned(), "0".to_owned())].into(),
    };
    let mut command = Command::new(driver);
    command.current_dir(cwd).env_clear().envs(&record.environment).args(argv);
    let prepared = record.prepare(driver).unwrap();
    let result = command.output().unwrap();
    let log = String::from_utf8_lossy(&result.stderr);
    assert!(result.status.success() && log.contains(route), "{name}: {log}");
    let dir = root.join(name);
    let pin = prepared.seal(&dir).unwrap();
    Stage(dir, pin)
}

fn report(stages: &[&Stage], code: i32) -> Value {
    let (last, prior) = stages.split_last().unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_bald-validate"));
    cmd.args(["--json", "--replay-capture"]).arg(&last.0).arg(&last.1);
    for stage in prior {
        cmd.arg("--after").arg(&stage.0).arg(&stage.1);
    }
    let result = cmd.output().unwrap();
    let report: Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(result.status.code(), Some(code), "{report}");
    report
}

#[test]
fn retired_rows_follow_the_sealed_command_across_processes() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else { return };
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let work = root.join("build");
    fs::create_dir(&work).unwrap();
    let driver = work.join("ld.bfd");
    std::os::unix::fs::symlink(fs::canonicalize(linker).unwrap(), &driver).unwrap();
    assemble(&work, "_start", "call entry\nret");
    assemble(&work, "entry", "call leaf\nret");
    assemble(&work, "leaf", "mov $7,%eax\nret");
    assert!(Command::new("ar").current_dir(&work).args(["rcs", "lib.a", "leaf.o"]).status().unwrap().success());
    fs::write(work.join("inputs.rsp"), "entry.o lib.a").unwrap();
    let cold = publish(root, &driver, "cold", "startup:");
    assemble(&work, "entry", "mov $2,%eax\nret\n.rept 128\nnop\n.endr");
    let edit = publish(root, &driver, "edit", "replace-link:");
    let restart = publish(root, &driver, "restart", "null-link:");
    assemble(&work, "entry", "call leaf\nret");
    let restored = publish(root, &driver, "restored", "replace-link:");
    fs::remove_dir_all(&work).unwrap();

    assert_eq!(edit.1, restart.1);
    let missing = report(&[&edit], 2);
    assert!(missing["first_failure"].as_str().unwrap().contains("inactive unwind rows"));
    let full = report(&[&cold, &edit, &restart, &restored], 0);
    assert_eq!(full["verified_links"], 4);
    for (stage, expected) in full["stages"].as_array().unwrap().iter().zip([3, 2, 2, 3]) {
        assert_eq!(stage["selected_inputs"], expected);
        assert_eq!(stage["unwind_records"], expected);
        assert_eq!(stage["options"]["responses"], 1);
    }
    assert_eq!(full["profile"]["origins"][2]["archive_member"]["name"], "leaf.o");
    assert!(full["established"].as_array().unwrap().iter().any(|s| s == "predecessors"));

    let first = cold.load();
    let mut changed = edit.load();
    let verified = validate_after(&first, &changed).unwrap();
    assert_eq!(verified.frames, 2);
    assert!(!verified.extensions.is_empty());
    let mut history = CaptureHistory::start(&first).unwrap();
    let out = parse(&changed.image).unwrap();
    let header = out.sections.iter().find(|s| s.name == b".eh_frame_hdr").unwrap();
    let retired = (header.offset + header.size) as usize;
    changed.image[retired] ^= 1;
    let failure = history.validate(&changed);
    assert!(matches!(failure, Err(Error::Contradiction(s)) if s.contains("retired unwind")));
    changed.image[retired] ^= 1;
    // A bad command or image cannot become the next predecessor.
    changed.invocation.gc_sections = false;
    assert!(matches!(history.validate(&changed), Err(Error::Unsupported(_))));
    changed.invocation.gc_sections = true;
    changed.invocation.entry = Some("entry".into());
    assert!(matches!(history.validate(&changed), Err(Error::Unsupported(_))));
    changed.invocation.entry = None;
    changed.invocation.unchecked.push("--unknown-option".into());
    assert!(matches!(history.validate(&changed), Err(Error::Unsupported(_))));
    changed.invocation.unchecked.clear();
    // The archive is still in the response file. A forced root makes its
    // discarded member mandatory, even though the edited call disappeared.
    changed.invocation.symbols.force("leaf", true).unwrap();
    let forced = history.validate(&changed);
    assert!(matches!(forced, Err(Error::Contradiction(_))), "{forced:?}");
    changed = edit.load();
    assert_eq!(history.validate(&changed).unwrap(), verified);
    assert_eq!(history.validate(&restart.load()).unwrap(), verified);
    assert_eq!(history.validate(&restored.load()).unwrap().frames, 3);
    assert!(matches!(validate_invocation(&changed.invocation, &first.image), Err(Error::Contradiction(_))));

    // A correct digest for stale bytes authenticates the fixture, not the link.
    let manifest = edit.0.join("manifest.json");
    let mut record: Value = serde_json::from_slice(&fs::read(&manifest).unwrap()).unwrap();
    let old = digest(&first.image);
    fs::write(edit.0.join(&old), first.image).unwrap();
    record["output_sha256"] = old.into();
    let bytes = serde_json::to_vec_pretty(&record).unwrap();
    fs::write(&manifest, &bytes).unwrap();
    let stale = Stage(edit.0.clone(), digest(&bytes));
    let rejected = report(&[&cold, &stale, &restored], 1);
    assert_eq!(rejected["failed_capture"], 2);
    assert_eq!(rejected["verified_links"], 1);
    let invalid = report(&[&cold, &edit, &restored], 3);
    assert_eq!(invalid["failed_capture"], 2);
    assert_eq!(invalid["status"], "missing_or_invalid_evidence");
}
