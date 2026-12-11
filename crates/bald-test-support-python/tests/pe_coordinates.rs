#![cfg(unix)]

use std::ffi::OsString;
use std::fs;
use std::io::Write as _;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

use bald_test_support_drivers::output_with_timeout;
use bald_test_support_host_tools::pe_fixtures::{tls_callback_edit, tls_callback_entry};
use serde_json::{Value, json};

fn run(command: &mut Command, seconds: u64) -> Output {
    let (out, timed_out) = output_with_timeout(command, Duration::from_secs(seconds));
    assert!(!timed_out, "{command:?} timed out");
    out
}

fn assert_success(command: &Command, out: &Output) {
    assert!(out.status.success(), "{command:?}: {}\n{}", out.status, String::from_utf8_lossy(&out.stderr));
}

struct Fixture {
    root: tempfile::TempDir,
    clang: OsString,
    linker: PathBuf,
}

impl Fixture {
    fn new(workspace: &Path) -> Self {
        let binary = std::env::var_os("BALD_TEST_LINKER")
            .map(PathBuf::from)
            .unwrap_or_else(|| workspace.join("target/debug/bald"));
        let root = tempfile::Builder::new().prefix("bald-pe-coordinates-").tempdir().unwrap();
        let linker = root.path().join("lld-link");
        symlink(binary.canonicalize().unwrap(), &linker).unwrap();
        fs::create_dir(root.path().join("fresh")).unwrap();
        Self { root, clang: std::env::var_os("CLANG").unwrap_or_else(|| "clang".into()), linker }
    }

    fn assemble(&self, name: &str, arch: &str, text: &str) -> PathBuf {
        let source = self.root.path().join(format!("{name}.s"));
        let object = source.with_extension("o");
        fs::write(&source, text).unwrap();
        let mut command = Command::new(&self.clang);
        command.arg(format!("--target={arch}-windows-msvc")).arg("-c").arg(source).arg("-o").arg(&object);
        let result = run(&mut command, 90);
        assert_success(&command, &result);
        object
    }

    fn link(&self, arch: &str, inputs: [&Path; 2], flags: &[String], warm: bool) -> PathBuf {
        let dir = self.root.path().join(if warm { "" } else { "fresh" });
        let mut args = flags.to_vec();
        let pdb = format!("/pdb:{}", dir.join("image.pdb").display());
        args.push(pdb);
        let path = dir.join("out");
        let mut command = Command::new(&self.linker);
        command.current_dir(self.root.path()).args(["--no-fork", "--threads=1"]);
        if warm {
            command.env("BALD_CACHE", self.root.path().join("cache")).arg("--stats");
        } else {
            command.env("BALD_CACHE", "0");
        }
        command.arg("/incremental").args(&args).args(inputs).arg(format!("/out:{}", path.display()));
        let result = run(&mut command, 90);
        if warm && let Some(file) = std::env::var_os("BALD_COMPLETION_ROUTES") {
            let row = json!({"test": format!("pe_coordinates::{arch}"), "flags": args,
                             "status": result.status.code(), "stderr": String::from_utf8_lossy(&result.stderr)});
            fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(file)
                .unwrap()
                .write_all(format!("{row}\n").as_bytes())
                .unwrap();
        }
        assert_success(&command, &result);
        path
    }
}

fn emulate(workspace: &Path, images: &[PathBuf]) {
    let program = r#"
import json, sys
from pathlib import Path
from script_support import load_script
emulator = load_script("pe-emulate.py", "coordinate_emulator")
paths = json.loads(sys.argv[1])
rows = []
for path in paths:
    for relocate in [False, True]:
        result = emulator.run(Path(path), relocate=relocate)
        rows.append([result.exit_code, None if result.fault is None else str(result.fault)])
print(json.dumps(rows))
"#;
    let mut command = bald_test_support_python::uv();
    command
        .args([
            "run",
            "--managed-python",
            "--python",
            "3.13",
            "--no-project",
            "--with",
            "unicorn==2.1.4",
            "python",
            "-B",
            "-c",
            program,
            &serde_json::to_string(images).unwrap(),
        ])
        .env("PYTHONPATH", workspace.join("scripts"));
    let result = run(&mut command, 120);
    assert_success(&command, &result);
    let outcomes: Vec<(Option<i32>, Value)> = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(outcomes.len(), 2 * images.len());
    for (index, (exit, fault)) in outcomes.into_iter().enumerate() {
        let image = &images[index / 2];
        let rebased = index % 2 == 1;
        assert_eq!(fault, Value::Null, "{} rebased={rebased}", image.display());
        assert_eq!(exit, Some(42), "{} rebased={rebased}", image.display());
    }
}

fn check(arch: &str) {
    let workspace = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap();
    let fixture = Fixture::new(&workspace);
    let fixed = fixture.assemble("fixed", arch, &tls_callback_entry(arch));
    let mut images = Vec::new();
    for alignment in [16, 512, 4096, 8192] {
        for merge in [false, true] {
            let mut flags = [
                "/entry:entry",
                "/subsystem:console",
                "/safeseh:no",
                "/nodefaultlib",
                "/opt:noref,noicf",
                "/timestamp:0",
                "/debug:full",
                "/pdbaltpath:image.pdb",
            ]
            .map(str::to_owned)
            .to_vec();
            flags.extend([format!("/align:{alignment}"), format!("/filealign:{}", alignment.min(512))]);
            if merge {
                flags.push("/merge:.CRT=.rdata".into());
            }
            for (step, count) in [0, 8, 80, 600, 0].into_iter().enumerate() {
                let edit = fixture.assemble("edit", arch, &tls_callback_edit(arch, step as u8 + 1, count));
                for warm in [true, false] {
                    let output = fixture.link(arch, [&fixed, &edit], &flags, warm);
                    let state = if warm { "warm" } else { "fresh" };
                    let snapshot = fixture.root.path().join(format!("{arch}-{alignment}-{merge}-{step}-{state}.exe"));
                    fs::copy(output, &snapshot).unwrap();
                    images.push(snapshot);
                }
            }
        }
    }
    assert_eq!(images.len(), 80);
    emulate(&workspace, &images);
}

#[test]
#[ignore = "requires Clang, Bald, managed Python and Unicorn"]
fn x86_64_tls_callbacks_run_at_each_alignment() {
    check("x86_64");
}

#[test]
#[ignore = "requires Clang, Bald, managed Python and Unicorn"]
fn x86_tls_callbacks_run_at_each_alignment() {
    check("i686");
}

#[test]
#[ignore = "requires Clang, Bald, managed Python and Unicorn"]
fn arm64_tls_callbacks_run_at_each_alignment() {
    check("aarch64");
}
