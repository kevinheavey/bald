use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::os::unix::process::ExitStatusExt as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

use bald_binary_read::endian::{ByteOrder, Le};
use bald_sha256::sha256;
use bald_test_support_drivers::output_with_timeout;
use bald_test_support_lld::{Flavor, reference_lld_path};
use serde_json::{Value, json};

use super::{checked, metadata, repair_cases, shared_lookup, symlink};

fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write as _;
    let mut text = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        write!(text, "{byte:02x}").unwrap();
    }
    text
}

fn digest(bytes: &[u8]) -> String {
    hex(&sha256(bytes))
}

pub(super) fn path(path: &Path) -> &str {
    path.to_str().expect("UTF-8 fixture paths")
}

fn run(command: &mut Command, cache: &Path) -> Output {
    let (output, timed_out) =
        output_with_timeout(command.env("BALD_CACHE", cache).env("BALD_THREADS", "1"), Duration::from_secs(120));
    assert!(!timed_out, "{command:?} timed out");
    output
}

fn first_line(command: &mut Command) -> String {
    let output = run(command, Path::new("0"));
    assert!(output.status.success(), "{command:?}: {}", String::from_utf8_lossy(&output.stderr));
    String::from_utf8_lossy(&output.stdout).lines().next().unwrap().to_owned()
}

fn executable(name: &str) -> PathBuf {
    env::split_paths(&env::var_os("PATH").unwrap())
        .map(|path| path.join(name))
        .find(|path| path.is_file())
        .unwrap_or_else(|| panic!("missing {name} on PATH"))
}

pub(super) enum Observation<'a> {
    Shared { function: Option<&'a [u8]> },
    Data { expected: &'a [u8], tail: Option<u64> },
    BuildId { partial: bool, descriptor_length: Option<usize> },
}

impl Observation<'_> {
    fn inspect(&self, data: &[u8]) -> Result<Value, String> {
        match *self {
            Self::Shared { function } => {
                let facts = metadata::read(data);
                let functions: Vec<_> = facts.functions.iter().map(|name| hex(name)).collect();
                let by_index: BTreeMap<_, _> =
                    facts.versions.iter().map(|(&name, version)| (version.index, name)).collect();
                let versions: Vec<_> = facts
                    .versions
                    .iter()
                    .map(|(&name, version)| {
                        (hex(name), version.parents.iter().map(|parent| hex(parent)).collect::<Vec<_>>())
                    })
                    .collect();
                let export_versions: Vec<_> = facts
                    .exports
                    .iter()
                    .filter(|(name, _)| facts.functions.contains(name))
                    .map(|(&name, &index)| {
                        (
                            hex(name),
                            hex(by_index.get(&(index & 0x7fff)).copied().unwrap_or_default()),
                            index & 0x8000 != 0,
                        )
                    })
                    .collect();
                let result = json!({"functions": functions, "versions": versions, "export_versions": export_versions});
                if function.is_some_and(|name| functions != [hex(name)]) {
                    return Err(format!("wrong exported functions: {result}"));
                }
                Ok(result)
            }
            Self::Data { expected, tail } => {
                let sections = metadata::sections(data);
                let actual = metadata::named_section(&sections, data, b".data").ok_or("missing .data")?;
                if actual != expected {
                    return Err(format!("wrong .data: {}", hex(actual)));
                }
                let mut facts = json!({"data_hex": hex(actual)});
                if let Some(expected_tail) = tail {
                    let symbols = metadata::symbols(&sections);
                    let actual_tail = symbols[b"tail".as_slice()] - symbols[b"blob".as_slice()];
                    if actual_tail != expected_tail {
                        return Err(format!("wrong tail offset: {actual_tail}"));
                    }
                    facts["tail_offset"] = json!(actual_tail);
                }
                Ok(facts)
            }
            Self::BuildId { partial, descriptor_length } => {
                let kind = Le::get_at::<u16>(data, 16);
                if kind != if partial { 1 } else { 2 } {
                    return Err(format!("wrong ELF kind: {kind}"));
                }
                let sections = metadata::sections(data);
                let descriptor = metadata::named_section(&sections, data, b".note.gnu.build-id").map(|note| {
                    let owner = Le::get_at::<u32>(note, 0) as usize;
                    let length = Le::get_at::<u32>(note, 4) as usize;
                    assert_eq!(Le::get_at::<u32>(note, 8), 3);
                    assert_eq!(&note[12..12 + owner], b"GNU\0");
                    let offset = 12 + owner.next_multiple_of(4);
                    &note[offset..offset + length]
                });
                if let Some(expected) = descriptor_length {
                    if descriptor.map(<[u8]>::len) != Some(expected) {
                        return Err(format!("wrong build ID length: {:?}", descriptor.map(<[u8]>::len)));
                    }
                    Ok(json!({"descriptor_length": expected}))
                } else {
                    Ok(json!({"descriptor_hex": descriptor.map(hex)}))
                }
            }
        }
    }
}

pub(super) enum Runtime<'a> {
    Shared { symbol: &'a [u8], version: Option<&'a [u8]>, result: i32 },
    ExitSeven,
    None,
}

impl Runtime<'_> {
    fn verify(&self, image: &Path) -> Result<bool, String> {
        let (mut command, code) = match *self {
            Self::Shared { symbol, version, result } => (shared_lookup(image, symbol, version, result), 0),
            Self::ExitSeven => (Command::new(image), 7),
            Self::None => return Ok(false),
        };
        let output = run(&mut command, Path::new("0"));
        if output.status.code() != Some(code) {
            return Err(format!(
                "{command:?}: exit {} (expected {code})\n{}\n{}",
                output.status,
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr),
            ));
        }
        Ok(true)
    }
}

pub(super) struct Trial<'a> {
    pub(super) family: &'a str,
    pub(super) mode: &'a str,
    pub(super) directory: &'a Path,
    pub(super) edit: usize,
    pub(super) flags: &'a [&'a str],
    pub(super) observation: Observation<'a>,
    pub(super) runtime: Runtime<'a>,
    pub(super) failed_message: Option<&'a [u8]>,
    pub(super) warning: Option<bool>,
}

pub(super) struct Gate {
    root: PathBuf,
    candidate: PathBuf,
    assembler: PathBuf,
    refs: BTreeMap<&'static str, PathBuf>,
    drivers: BTreeMap<&'static str, PathBuf>,
    build_source: String,
    keep_going: bool,
    rows: Vec<Value>,
}

impl Gate {
    fn new() -> Self {
        let required = |variable| env::var_os(variable).unwrap_or_else(|| panic!("set {variable}"));
        let candidate = PathBuf::from(required("BALD_TEST_LINKER")).canonicalize().unwrap();
        let root = PathBuf::from(required("BALD_TEST_VERSION_REPAIRS_DIR"));
        fs::create_dir_all(&root).unwrap();
        let root = root.canonicalize().unwrap();
        let build_source = required("BALD_TEST_VERSION_BUILD_SOURCE").into_string().unwrap();
        let lld = env::var_os("BALD_TEST_VERSION_REFERENCE_LLD")
            .map_or_else(|| reference_lld_path(Flavor::LdLld), |path| std::path::absolute(path).unwrap());
        let refs = BTreeMap::from([("gnu", PathBuf::from("/usr/bin/ld")), ("lld", lld)]);
        let mut drivers = BTreeMap::new();
        for (mode, name) in [("gnu", "ld.bfd"), ("lld", "ld.lld")] {
            let target = root.join(name);
            if target.symlink_metadata().is_ok() {
                fs::remove_file(&target).unwrap();
            }
            symlink(&candidate, &target).unwrap();
            drivers.insert(mode, target);
        }
        Self {
            root,
            candidate,
            assembler: executable("clang"),
            refs,
            drivers,
            build_source,
            keep_going: env::var_os("BALD_TEST_VERSION_KEEP_GOING").is_some_and(|value| value == "1"),
            rows: Vec::new(),
        }
    }

    pub(super) fn directory(&self, name: &str, assembly: &[u8]) -> PathBuf {
        let directory = self.root.join(name);
        fs::create_dir_all(&directory).unwrap();
        self.compile(&directory, assembly);
        directory
    }

    pub(super) fn compile(&self, directory: &Path, assembly: &[u8]) {
        let source = directory.join("input.s");
        fs::write(&source, assembly).unwrap();
        checked(Command::new(&self.assembler).arg("-c").arg(source).arg("-o").arg(directory.join("input.o")), 0);
    }

    pub(super) fn link(&mut self, trial: Trial<'_>) {
        let scripts: BTreeMap<_, _> = fs::read_dir(trial.directory)
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|path| matches!(path.extension().and_then(|name| name.to_str()), Some("ld" | "ver" | "rsp")))
            .map(|path| (path.file_name().unwrap().to_str().unwrap().to_owned(), hex(&fs::read(path).unwrap())))
            .collect();
        let mut row = json!({
            "family": trial.family,
            "mode": trial.mode,
            "case": trial.directory.file_name().unwrap().to_str().unwrap(),
            "edit": trial.edit,
            "scripts_hex": scripts,
            "assembly_hex": hex(&fs::read(trial.directory.join("input.s")).unwrap()),
        });
        if let Err(error) = self.compare(&trial, &mut row) {
            println!("FAILED {} {} edit {}", trial.family, trial.directory.file_name().unwrap().display(), trial.edit);
            row["failure"] = json!(error);
            self.rows.push(row);
            if !self.keep_going {
                self.finish();
                panic!("{error}");
            }
        } else {
            self.rows.push(row);
        }
    }

    fn compare(&self, trial: &Trial<'_>, row: &mut Value) -> Result<(), String> {
        let retained = trial.directory.join(format!("{}-retained", trial.mode));
        let previous = retained.exists().then(|| fs::read(&retained).unwrap());
        for label in ["reference", "fresh", "retained"] {
            let output = trial.directory.join(format!("{}-{label}", trial.mode));
            let (tool, worker_flags) = if label == "reference" {
                (&self.refs[trial.mode], if trial.mode == "lld" { &["--threads=1"][..] } else { &[][..] })
            } else {
                (&self.drivers[trial.mode], &["--threads=1", "--no-fork"][..])
            };
            if label != "retained" && output.exists() {
                fs::remove_file(&output).unwrap();
            }
            let cache =
                if label == "retained" { trial.directory.join(format!("{}.cache", trial.mode)) } else { "0".into() };
            let mut command = Command::new(tool);
            command.args(worker_flags).args(trial.flags).arg(trial.directory.join("input.o")).arg("-o").arg(&output);
            let command_line: Vec<_> = std::iter::once(command.get_program())
                .chain(command.get_args())
                .map(|part| part.to_string_lossy().into_owned())
                .collect();
            let result = run(&mut command, &cache);
            let published = output.exists();
            let status = result.status.code().unwrap_or_else(|| -result.status.signal().unwrap());
            row[label] = json!({
                "command": command_line, "status": status, "stderr_hex": hex(&result.stderr), "published": published,
            });
            let record = &mut row[label];
            if status == 0 {
                if !published {
                    return Err(format!("{label} did not publish output"));
                }
                let data = fs::read(&output).unwrap();
                record["metadata"] = trial.observation.inspect(&data)?;
                record["sha256"] = json!(digest(&data));
                if trial.runtime.verify(&output)? {
                    record["native_passed"] = json!(true);
                }
            } else {
                if published && (label != "retained" || fs::read(&output).ok() != previous) {
                    return Err(format!("{label} unexpectedly published an output"));
                }
                if let Some(message) = trial.failed_message
                    && !message.is_empty()
                    && !result.stderr.windows(message.len()).any(|window| window == message)
                {
                    return Err(format!("{label} did not report assertion message {}", hex(message)));
                }
            }
            if let Some(expected) = trial.warning {
                let message = b"unrecognized --build-id style ignored";
                let warned = result.stderr.windows(message.len()).any(|window| window == message);
                record["style_warning"] = json!(warned);
                if trial.mode == "gnu" && warned != expected {
                    return Err(format!("{label}: build ID warning expected={expected}, actual={warned}"));
                }
            }
        }
        let [reference, fresh, retained] = ["reference", "fresh", "retained"].map(|label| &row[label]);
        let success = reference["status"] == 0;
        if (fresh["status"] == 0) != success || (retained["status"] == 0) != success {
            return Err("reference, fresh and retained exit outcomes differ".to_owned());
        }
        if success && (reference["metadata"] != fresh["metadata"] || reference["metadata"] != retained["metadata"]) {
            return Err("reference, fresh and retained metadata differ".to_owned());
        }
        if success && fresh["sha256"] != retained["sha256"] {
            return Err("fresh and retained links produced different bytes".to_owned());
        }
        Ok(())
    }

    fn finish(&self) -> bool {
        let mut summary: BTreeMap<&str, BTreeMap<&str, usize>> = BTreeMap::new();
        let mut passed = true;
        for row in &self.rows {
            let counts = summary.entry(row["family"].as_str().unwrap()).or_insert_with(|| {
                BTreeMap::from([
                    ("fresh_pairs", 0),
                    ("retained_runs", 0),
                    ("retained_edits_after_seed", 0),
                    ("failed_rows", 0),
                ])
            });
            *counts.get_mut("fresh_pairs").unwrap() += 1;
            *counts.get_mut("retained_runs").unwrap() += 1;
            *counts.get_mut("retained_edits_after_seed").unwrap() += usize::from(row["edit"] != 0);
            let failed = row.get("failure").is_some();
            *counts.get_mut("failed_rows").unwrap() += usize::from(failed);
            passed &= !failed;
        }
        let identity = |path: &Path| {
            json!({
                "path": path, "sha256": digest(&fs::read(path).unwrap()), "version": first_line(Command::new(path).arg("--version")),
            })
        };
        let sources = [
            include_bytes!("main.rs").as_slice(),
            include_bytes!("metadata.rs").as_slice(),
            include_bytes!("repairs.rs").as_slice(),
            include_bytes!("repair_cases.rs").as_slice(),
        ];
        let report = json!({
            "build_source": self.build_source, "passed": passed, "harness_sha256": digest(&sources.concat()),
            "assembler": identity(&self.assembler),
            "worker_policy": {"candidate": ["--threads=1", "--no-fork"], "reference_lld": ["--threads=1"], "BALD_THREADS": "1"},
            "candidate": self.candidate, "candidate_sha256": digest(&fs::read(&self.candidate).unwrap()),
            "references": self.refs.iter().map(|(&mode, path)| (mode, identity(path))).collect::<BTreeMap<_, _>>(),
            "summary": summary, "rows": self.rows,
        });
        fs::write(self.root.join("results.json"), format!("{}\n", serde_json::to_string_pretty(&report).unwrap()))
            .unwrap();
        println!("{}", serde_json::to_string_pretty(&summary).unwrap());
        passed
    }
}

#[test]
#[ignore = "requires a Bald binary and produces a persistent differential report"]
fn version_byte_repairs() {
    let mut gate = Gate::new();
    let family = env::var("BALD_TEST_VERSION_FAMILY").unwrap_or_else(|_| "all".to_owned());
    let cases = [
        ("version", repair_cases::version as fn(&mut Gate)),
        ("grammar", repair_cases::grammar),
        ("strings", repair_cases::strings),
        ("build-id", repair_cases::build_ids),
    ];
    assert!(family == "all" || cases.iter().any(|(name, _)| *name == family), "unknown family {family}");
    for (name, check) in cases {
        if family == "all" || family == name {
            check(&mut gate);
        }
    }
    assert!(gate.finish(), "version-byte differences recorded in {:?}", gate.root.join("results.json"));
}
