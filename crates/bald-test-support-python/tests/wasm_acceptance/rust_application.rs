use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::{Value, json};

use super::{
    absolute, canonical_linkers, checked, digest, directory, logged, required_path, save, sha, tool, workspace,
};

const PIN: &str = include_str!("../../../../scripts/fixtures/wasm-compat/pulldown-cmark.json");
const MODES: [&str; 5] = ["native", "debug", "unoptimized", "full", "thin"];

const NODE_RUNNER: &str = r#"
const fs = require('fs');
const {WASI} = require('wasi');
const wasi = new WASI({version:'preview1', args:['pulldown-cmark',...process.argv.slice(3)], env:{}, returnOnExit:true});
const mod = new WebAssembly.Module(fs.readFileSync(process.argv[2]));
process.exitCode = wasi.start(new WebAssembly.Instance(mod,{wasi_snapshot_preview1:wasi.wasiImport}));
"#;

struct Variant {
    name: String,
    linker: PathBuf,
    partial: bool,
}

struct Case {
    name: &'static str,
    flags: &'static [&'static str],
    text: String,
    status: i32,
    expected: Option<String>,
}

impl Case {
    fn all() -> [Self; 4] {
        let basic = "# Hello\n\n**bold** & café\n";
        let html = "<h1>Hello</h1>\n<p><strong>bold</strong> &amp; café</p>\n";
        [
            Self { name: "basic", flags: &[], text: basic.into(), status: 0, expected: Some(html.into()) },
            Self { name: "large", flags: &[], text: basic.repeat(4096), status: 0, expected: Some(html.repeat(4096)) },
            Self {
                name: "extensions",
                flags: &["-T", "-S", "-L"],
                text: "| a | b |\n|---|---|\n| 1 | 2 |\n\n~~gone~~\n\n- [x] done\n".into(),
                status: 0,
                expected: None,
            },
            Self { name: "broken-link", flags: &["-R"], text: "[missing][absent]\n".into(), status: 1, expected: None },
        ]
    }
}

struct Application {
    root: PathBuf,
    source: PathBuf,
    driver: PathBuf,
    node: PathBuf,
    wasmtime: PathBuf,
    reference: PathBuf,
    toolchain: String,
    offline: bool,
}

impl Application {
    fn setup(root: PathBuf, pin: &Value) -> Self {
        let offline = std::env::var_os("BALD_WASM_APP_OFFLINE").is_some();
        let archive = if let Some(path) = std::env::var_os("BALD_WASM_APP_ARCHIVE") {
            let archive = absolute(path);
            assert!(archive.is_file(), "{}: source archive unavailable", archive.display());
            archive
        } else {
            let archive = root.join("source.crate");
            if !archive.exists() {
                checked(
                    Command::new("curl")
                        .args(["--fail", "--silent", "--show-error", "--location", "--max-time", "60"])
                        .arg("--output")
                        .arg(&archive)
                        .arg(pin["url"].as_str().unwrap()),
                    &root.join("download.log"),
                );
            }
            archive
        };
        assert_eq!(digest(&archive), pin["sha256"], "source checksum mismatch");
        let contents = root.join("source");
        fs::create_dir_all(&contents).unwrap();
        checked(
            Command::new("tar")
                .arg("-xzf")
                .arg(&archive)
                .arg("-C")
                .arg(&contents)
                .args(["--no-same-owner", "--no-same-permissions"]),
            &root.join("extract.log"),
        );
        let source = contents.join(format!("pulldown-cmark-{}", pin["version"].as_str().unwrap()));
        let toolchain = std::env::var("RUSTUP_TOOLCHAIN").unwrap_or_else(|_| {
            let file = fs::read_to_string(workspace().join("rust-toolchain.toml")).unwrap();
            file.lines().find_map(|line| line.strip_prefix("channel = \"")?.strip_suffix('"')).unwrap().into()
        });
        Self {
            root,
            source,
            driver: workspace().join("scripts/wasm-partial-driver.py"),
            node: required_path("NODE").canonicalize().unwrap(),
            wasmtime: required_path("BALD_TEST_WASMTIME").canonicalize().unwrap(),
            reference: required_path("BALD_TEST_WASM_REFERENCE"),
            toolchain,
            offline,
        }
    }

    fn command(&self, program: impl AsRef<std::ffi::OsStr>) -> Command {
        let mut command = Command::new(program);
        command
            .current_dir(&self.root)
            .env("RUSTUP_TOOLCHAIN", &self.toolchain)
            .env("CARGO_BUILD_JOBS", "2")
            .env("BALD_THREADS", "2");
        for variable in ["RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "BALD_REAL_LINKER", "BALD_LTO_ADAPTER"] {
            command.env_remove(variable);
        }
        command
    }

    fn compile(&self, mode: &str, variant: &Variant, work: &Path) -> PathBuf {
        let target = self.root.join("target").join(mode);
        let linker = if variant.partial { &self.driver } else { &variant.linker };
        let mut flag = std::ffi::OsString::from("linker=");
        flag.push(linker);
        let mut cargo = self.command(tool("CARGO", "cargo"));
        cargo
            .env("BALD_REAL_LINKER", &variant.linker)
            .env("CARGO_TARGET_DIR", &target)
            .env("CARGO_PROFILE_RELEASE_OPT_LEVEL", if mode == "unoptimized" { "0" } else { "2" })
            .env("CARGO_PROFILE_RELEASE_DEBUG", if ["debug", "unoptimized"].contains(&mode) { "2" } else { "0" })
            .env(
                "CARGO_PROFILE_RELEASE_LTO",
                match mode {
                    "full" => "fat",
                    "thin" => "thin",
                    _ => "false",
                },
            )
            .args(["rustc", "--locked", "--manifest-path"])
            .arg(self.source.join("Cargo.toml"))
            .args(["--target", "wasm32-wasip1", "--release", "--bin", "pulldown-cmark"]);
        if self.offline {
            cargo.arg("--offline");
        }
        checked(cargo.args(["--", "-C"]).arg(flag), &work.join("build.log"));
        let output = work.join("pulldown-cmark.wasm");
        fs::copy(target.join("wasm32-wasip1/release/pulldown-cmark.wasm"), &output).unwrap();
        output
    }

    fn exercise(&self, modes: &[&str], variants: &[Variant], report: &mut Value) {
        let runner = self.root.join("wasi.cjs");
        fs::write(&runner, NODE_RUNNER).unwrap();
        let cases = Case::all();
        let report_path = self.root.join("acceptance.json");
        let expected_runs = modes.len() * variants.len() * cases.len() * 2;
        report["expected_runs"] = json!(expected_runs);
        save(&report_path, report);

        let mut count = 0;
        for &mode in modes {
            let mut reference = BTreeMap::new();
            for variant in variants {
                let work = self.root.join(format!("{mode}-{}", variant.name));
                fs::create_dir_all(&work).unwrap();
                let wasm = self.compile(mode, variant, &work);
                let wasm_hash = digest(&wasm);
                let wasm_size = fs::metadata(&wasm).unwrap().len();
                for case in &cases {
                    for (engine, binary, arg) in [
                        ("node", &self.node, runner.as_os_str()),
                        ("wasmtime", &self.wasmtime, std::ffi::OsStr::new("run")),
                    ] {
                        let mut command = self.command(binary);
                        let log = work.join(format!("{}-{engine}.log", case.name));
                        let outcome = logged(command.arg(arg).arg(&wasm).args(case.flags), &log, Some(&case.text));
                        let output = String::from_utf8(outcome.stdout).unwrap();
                        assert_eq!(outcome.status.code(), Some(case.status), "{}", log.display());
                        if let Some(expected) = &case.expected {
                            assert!(output == *expected, "unexpected output in {}", log.display());
                        }
                        if case.name == "extensions" {
                            for markup in ["<table>", "<del>gone</del>", "type=\"checkbox\""] {
                                assert!(output.contains(markup), "missing {markup} in {}", log.display());
                            }
                        } else if case.name == "broken-link" {
                            assert!(
                                String::from_utf8_lossy(&outcome.stderr).contains("1 broken links"),
                                "{}",
                                log.display()
                            );
                        }
                        let key = (case.name, engine);
                        let output_hash = sha(output.as_bytes());
                        if variant.name == "lld-direct" {
                            reference.insert(key, output);
                        } else {
                            assert!(reference[&key] == output, "reference output mismatch: {}", log.display());
                        }
                        report["runs"].as_array_mut().unwrap().push(json!({
                            "mode": mode, "variant": variant.name, "case": case.name, "engine": engine,
                            "exit_code": outcome.status.code(), "output_sha256": output_hash,
                            "wasm_sha256": wasm_hash, "wasm_size": wasm_size,
                        }));
                        count += 1;
                        save(&report_path, report);
                    }
                }
                println!("PASS: pulldown-cmark {mode} {} (four workloads, Node + Wasmtime)", variant.name);
            }
        }
        assert_eq!(count, expected_runs, "incomplete matrix");
        report["status"] = json!("passed");
        save(&report_path, report);
    }
}

#[test]
#[ignore = "requires Wasm-enabled Rust, Bald, LLD, Node, Wasmtime, and uv for partial links"]
fn pulldown_cmark_wasi_acceptance() {
    let root = directory("BALD_WASM_APP_DIRECTORY", "bald-pulldown-cmark-");
    let pin: Value = serde_json::from_str(PIN).unwrap();
    let application = Application::setup(root, &pin);
    // Keep the reference driver's argv[0], including its wasm-ld symlink name.
    let mut variants =
        vec![Variant { name: "lld-direct".into(), linker: application.reference.clone(), partial: false }];
    for (i, linker) in canonical_linkers().into_iter().enumerate() {
        let filename = linker.file_name().unwrap().to_string_lossy();
        for (kind, partial) in [("direct", false), ("partial", true)] {
            variants.push(Variant { name: format!("{i}-{filename}-{kind}"), linker: linker.clone(), partial });
        }
    }
    let selected_modes = std::env::var("BALD_WASM_APP_MODES").ok();
    let modes = selected_modes.as_deref().map_or_else(|| MODES.to_vec(), |s| s.split(',').collect::<Vec<_>>());
    assert!(modes.iter().all(|mode| MODES.contains(mode)), "unknown build mode: {modes:?}");
    let mut report = json!({
        "status": "running", "source": {"url": pin["url"], "sha256": pin["sha256"]},
        "lock_sha256": digest(&application.source.join("Cargo.lock")), "runs": [],
        "linkers": variants.iter().map(|v| (v.name.clone(), json!({"path": v.linker, "sha256": digest(&v.linker)}))).collect::<BTreeMap<_,_>>(),
    });
    for (name, binary, option) in [
        ("rustc", Path::new("rustc"), "-vV"),
        ("cargo", Path::new("cargo"), "--version"),
        ("reference", application.reference.as_path(), "--version"),
        ("node", application.node.as_path(), "--version"),
        ("wasmtime", application.wasmtime.as_path(), "--version"),
    ] {
        let log = application.root.join(format!("{name}-version.log"));
        report[name] = json!(checked(application.command(binary).arg(option), &log).trim());
    }
    application.exercise(&modes, &variants, &mut report);
}
