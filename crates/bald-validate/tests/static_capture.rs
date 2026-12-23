#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]
#![forbid(unsafe_code)]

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
    // With no HOME the default relink cache must live beside the output.
    fs::write(cwd.join("CACHEDIR.TAG"), "Signature: 8a477f597d28d172789f06886806bc55\n").unwrap();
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

fn report(prior: &[&Stage], last: &Stage, code: i32) -> Value {
    report_with_copy(prior, last, None, code)
}

fn report_with_copy(prior: &[&Stage], last: &Stage, package: Option<&Path>, code: i32) -> Value {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_bald-validate"));
    cmd.args(["--json", "--replay-capture"]);
    if let Some(path) = package {
        cmd.arg("--stripped-copy").arg(path);
    }
    cmd.arg(&last.0).arg(&last.1);
    for stage in prior {
        cmd.arg("--after").arg(&stage.0).arg(&stage.1);
    }
    let result = cmd.output().unwrap();
    let report: Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(result.status.code(), Some(code), "{report}");
    report
}

fn setup(root: &Path, linker: std::ffi::OsString) -> (PathBuf, PathBuf) {
    let work = root.join("build");
    fs::create_dir(&work).unwrap();
    let driver = work.join("ld.bfd");
    std::os::unix::fs::symlink(fs::canonicalize(linker).unwrap(), &driver).unwrap();
    (work, driver)
}

// The archive member is live, discarded, then live again. The middle
// image can only be explained by authenticating a prior search table.
#[test]
fn retired_rows_follow_the_sealed_command_across_processes() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let (work, driver) = setup(root, linker);
    assemble(&work, "_start", "call entry\nret");
    assemble(&work, "entry", "call leaf\nret");
    assemble(&work, "leaf", "mov $7,%eax\nret");
    assert!(Command::new("ar").current_dir(&work).args(["rcs", "lib.a", "leaf.o"]).status().unwrap().success());
    fs::write(work.join("inputs.rsp"), "--gc-sections entry.o lib.a").unwrap();
    let cold = publish(root, &driver, "cold", "startup:");
    assemble(&work, "entry", "mov $2,%eax\nret\n.rept 128\nnop\n.endr");
    let edit = publish(root, &driver, "edit", "replace-link:");
    let restart = publish(root, &driver, "restart", "null-link:");
    assemble(&work, "entry", "call leaf\nret");
    let restored = publish(root, &driver, "restored", "replace-link:");
    fs::remove_dir_all(&work).unwrap();

    assert_eq!(edit.1, restart.1);
    let missing = report(&[], &edit, 2);
    assert!(missing["first_failure"].as_str().unwrap().contains("inactive unwind rows"));
    let full = report(&[&cold, &edit, &restart], &restored, 0);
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
    let rejected = report(&[&cold, &stale], &restored, 1);
    assert_eq!(rejected["failed_capture"], 2);
    assert_eq!(rejected["verified_links"], 1);
    let invalid = report(&[&cold, &edit], &restored, 3);
    assert_eq!(invalid["failed_capture"], 2);
    assert_eq!(invalid["status"], "missing_or_invalid_evidence");
}

#[test]
fn packed_crt_keeps_one_function_address_through_two_moves() {
    packed_moves("");
    packed_moves("--gc-sections");
    packed_moves("--gc-sections --icf=all");
    packed_moves("--icf=safe");
    packed_moves("--gc-sections -s");
}

fn packed_moves(options: &str) {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let (work, driver) = setup(root, linker);
    for name in ["crtbeginS.o", "crtendS.o"] {
        let gcc = Command::new("gcc").arg(format!("-print-file-name={name}")).output().unwrap();
        assert!(gcc.status.success());
        fs::copy(String::from_utf8(gcc.stdout).unwrap().trim(), work.join(name)).unwrap();
    }
    let twins = if options.contains("--icf") {
        for name in ["left", "right"] {
            assemble(&work, name, "nop\nret");
        }
        "left.o right.o"
    } else {
        ""
    };
    fs::write(work.join("inputs.rsp"), format!("{options} crtbeginS.o main.o {twins} crtendS.o")).unwrap();
    assemble(
        &work,
        "_start",
        r#"
        mov main@GOTPCREL(%rip),%rdi
        call *%rdi
        mov %eax,%edi
        mov $60,%eax
        syscall
        .pushsection .data,"aw"
        .globl saved
        saved: .quad main
        .popsection
    "#,
    );
    let stripped = options.ends_with("-s");
    let calls = if twins.is_empty() { "" } else { "call left\ncall right" };
    let link = |label, padding| {
        assemble(
            &work,
            "main",
            &format!(
                r#"
            {calls}
            .fill {padding},1,0x90
            lea main(%rip),%rax
            cmp saved(%rip),%rax
            setne %al
            movzbl %al,%eax
            ret
        "#
            ),
        );
        publish(root, &driver, label, if padding == 0 || stripped { "startup:" } else { "replace-link:" })
    };
    let cold = link("cold", 0);
    let first = link("first", 128);
    if stripped {
        fs::remove_dir_all(work).unwrap();
        assert!(parse(&first.load().image).unwrap().symbols.is_empty());
        assert_eq!(report(&[&cold], &first, 0)["verified_links"], 2);
        return;
    }
    let second = link("second", 256);
    fs::remove_dir_all(work).unwrap();
    let original = cold.load();
    assert_eq!(report(&[&cold, &first], &second, 0)["verified_links"], 3);
    assert!(matches!(CaptureHistory::start(&first.load()), Err(Error::Unsupported(_))));
    let (mut history, baseline) = CaptureHistory::start_with_coverage(&original).unwrap();
    assert!(baseline.frames >= 2);
    if options.contains("--icf=all") {
        assert_eq!(baseline.folded, 1);
        let named = root.join("named");
        let package = root.join("stripped");
        fs::write(&named, second.load().image).unwrap();
        let status = Command::new("llvm-objcopy").arg("--strip-all").arg(&named).arg(&package).status().unwrap();
        assert!(status.success());
        fs::remove_file(named).unwrap();
        let check = |code| report_with_copy(&[&cold, &first], &second, Some(&package), code);
        let mut bytes = fs::read(&package).unwrap();
        let ok = check(0);
        assert_eq!(ok["profile"]["stripped_copy_sha256"], digest(&bytes));
        assert!(ok["established"].as_array().unwrap().iter().any(|s| s == "stripped_copy"));
        let elf = parse(&bytes).unwrap();
        let moved = elf.sections.iter().find(|s| s.name == b".bald.text").unwrap().offset as usize;
        bytes[moved] ^= 1;
        fs::write(&package, bytes).unwrap();
        let bad = check(1);
        assert_eq!(bad["verified_links"], 2);
        assert_eq!(bad["failed_capture"], 3);
        assert!(bad["first_failure"].as_str().unwrap().contains("allocated section"));
        let mut pinned = cold.load();
        pinned.invocation.keep_unique.push("right".into());
        let bad = validate_invocation(&pinned.invocation, &pinned.image);
        assert!(
            matches!(&bad, Err(Error::Contradiction(s)) if s.contains("unique section") && s.contains(".text.right")),
            "{bad:?}"
        );
    } else {
        assert_eq!(baseline.folded, 0);
    }
    let addr = |image: &[u8]| parse(image).unwrap().symbols.iter().find(|s| s.name == b"main").unwrap().value;
    let entry = addr(&original.image);
    let mut last = entry;
    for stage in [first, second] {
        let mut edit = stage.load();
        let body = addr(&edit.image);
        assert_ne!(body, last);
        assert_ne!(body, entry);
        let elf = parse(&edit.image).unwrap();
        let saved = elf.symbols.iter().find(|s| s.name == b"saved").unwrap();
        let data = &elf.sections[saved.section];
        let at = (data.offset + saved.value - data.addr) as usize;
        assert_eq!(edit.image[at..at + 8], entry.to_le_bytes());
        // Both addresses execute the same code. Only one compares equal to &main.
        edit.image[at..at + 8].copy_from_slice(&body.to_le_bytes());
        let bad = history.validate(&edit);
        assert!(matches!(&bad, Err(Error::Contradiction(s)) if s.contains("expected target")), "{bad:?}");
        edit.image[at..at + 8].copy_from_slice(&entry.to_le_bytes());
        let accepted = history.validate(&edit).unwrap();
        assert_eq!(accepted.frames, baseline.frames);
        assert_eq!(accepted.folded, baseline.folded);
        assert!(accepted.extensions.iter().any(|&(address, _)| address == body));
        last = body;
    }
}

#[test]
fn unchanged_caller_tracks_both_sizes_across_moves_and_restart() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let (work, driver) = setup(root, linker);
    assemble(&work, "_start", "mov $entry@SIZE+9,%edx\nmovabs $entry@SIZE-2,%rcx\ncall entry\nret");
    fs::write(work.join("inputs.rsp"), "entry.o").unwrap();
    assemble(&work, "entry", "mov $7,%eax\nret");
    let cold = publish(root, &driver, "cold", "startup:");
    assemble(&work, "entry", ".rept 128\nnop\n.endr\nmov $7,%eax\nret");
    let grown = publish(root, &driver, "grown", "replace-link:");
    let restart = publish(root, &driver, "restart", "null-link:");
    assemble(&work, "entry", "mov $7,%eax\nret");
    let restored = publish(root, &driver, "restored", "replace-link:");
    fs::remove_dir_all(work).unwrap();
    assert_eq!(restart.1, grown.1);
    assert_eq!(report(&[&cold, &grown, &restart], &restored, 0)["verified_links"], 4);

    let caller = |capture: &Replay| {
        let elf = parse(&capture.image).unwrap();
        let text = elf.sections.iter().find(|s| s.name == b".text").unwrap();
        (text.offset + (elf.entry - text.addr)) as usize
    };
    let cold = cold.load();
    let mut history = CaptureHistory::start(&cold).unwrap();
    let mut previous = cold;
    for (stage, edited) in [(grown, true), (restart, false), (restored, true)] {
        let current = stage.load();
        let from = caller(&previous);
        let to = caller(&current);
        if edited {
            // Only roll back the two immediates. The call, symbol table
            // and unwind information still describe the new version.
            for (offset, width) in [(1, 4), (7, 8), (1, 14)] {
                let mut stale = stage.load();
                let bytes = &previous.image[from + offset..from + offset + width];
                let field = &mut stale.image[to + offset..to + offset + width];
                assert_ne!(field, bytes);
                field.copy_from_slice(bytes);
                let result = history.validate(&stale);
                let expected = if offset == 1 { "relocation type 32 " } else { "relocation type 33 " };
                assert!(matches!(&result, Err(Error::Contradiction(s)) if s.contains(expected)), "{result:?}");
            }
        }
        let checked = history.validate(&current).unwrap();
        for kind in [32, 33] {
            assert_eq!(checked.checked[&kind]["field"], 1);
        }
        previous = current;
    }
}

#[test]
fn first_size_reference_is_recorded_before_the_next_edit() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let (work, driver) = setup(root, linker);
    fs::write(work.join("inputs.rsp"), "entry.o").unwrap();
    assemble(&work, "entry", "mov $7,%eax\nret");
    assemble(&work, "_start", "call entry\nret");
    publish(root, &driver, "initial", "startup:");
    // Only a full link can add the first SIZE dependency to the cache.
    assemble(&work, "_start", "mov $entry@SIZE,%edx\ncall entry\nret");
    let sized = publish(root, &driver, "sized", "startup:");
    assemble(&work, "entry", ".rept 128\nnop\n.endr\nmov $7,%eax\nret");
    let grown = publish(root, &driver, "grown", "replace-link:");
    assert_eq!(report(&[&sized], &grown, 0)["verified_links"], 2);
}
