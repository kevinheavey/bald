use std::collections::BTreeMap;
use std::env;
use std::ffi::{OsStr, OsString};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

use bald_sha256::sha256;
use bald_test_support_drivers::output_with_timeout;
use serde_json::{Value, json};

mod case;
mod fixture;
mod matrix;

use case::Case;
use matrix::{POLICIES, SCENARIOS, Scenario, TARGETS, Target};

type HarnessResult<T> = Result<T, String>;

fn path(value: &Path) -> &str {
    value.to_str().expect("fixture paths must be UTF-8")
}

fn run(command: &mut Command) -> HarnessResult<Output> {
    let (output, timed_out) = output_with_timeout(command, Duration::from_secs(120));
    if timed_out {
        return Err(format!("command timed out: {command:?}"));
    }
    Ok(output)
}

fn checked(command: &mut Command) -> HarnessResult<String> {
    let output = run(command)?;
    if !output.status.success() {
        return Err(format!(
            "command failed ({}): {command:?}\n{}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

fn digest(bytes: &[u8]) -> String {
    sha256(bytes).iter().map(|byte| format!("{byte:02x}")).collect()
}

fn workspace() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap()
}

fn tool(variable: &str, default: &str) -> OsString {
    let program = env::var_os(variable).unwrap_or_else(|| default.into());
    let path = Path::new(&program);
    if path.components().count() == 1 { program } else { std::path::absolute(path).unwrap().into_os_string() }
}

fn list(variable: &str) -> Vec<String> {
    env::var(variable)
        .ok()
        .map(|value| value.split(',').map(str::trim).filter(|value| !value.is_empty()).map(str::to_owned).collect())
        .unwrap_or_default()
}

fn enabled(variable: &str) -> bool {
    env::var_os(variable).is_some_and(|value| value == "1")
}

struct Emulator {
    _venv: tempfile::TempDir,
    python: PathBuf,
    script: PathBuf,
    version: String,
    unicorn: String,
}

impl Emulator {
    fn start() -> Self {
        let venv = tempfile::Builder::new().prefix("bald-fallback-python-").tempdir().unwrap();
        checked(bald_test_support_python::uv().args(["venv", "--managed-python", "--python", "3.13"]).arg(venv.path()))
            .expect("initialize managed Python");
        let python = venv.path().join(if cfg!(windows) { "Scripts/python.exe" } else { "bin/python" });
        checked(bald_test_support_python::uv().args(["pip", "install", "--python"]).arg(&python).arg("unicorn==2.1.4"))
            .expect("install pinned Unicorn");
        let receipt = checked(Command::new(&python).args([
            "-B",
            "-c",
            "import sys, json, unicorn; print(json.dumps([sys.version, unicorn.__version__]))",
        ]))
        .expect("read Python and Unicorn versions");
        let [version, unicorn] = serde_json::from_str::<[String; 2]>(&receipt).unwrap();
        Self { _venv: venv, python, script: workspace().join("scripts/fallback_emulation.py"), version, unicorn }
    }

    fn compare(&self, target: &Target, nm: &OsStr, first: &Path, second: &Path) -> HarnessResult<[Value; 2]> {
        let report = checked(
            Command::new(&self.python)
                .arg("-B")
                .arg(&self.script)
                .args([target.kind.name(), target.arch])
                .arg(nm)
                .args([first, second]),
        )?;
        let report: Value =
            serde_json::from_str(&report).map_err(|error| format!("invalid emulator report: {error}"))?;
        if let Some(error) = report["error"].as_str() {
            return Err(error.to_owned());
        }
        serde_json::from_value(report["results"].clone()).map_err(|error| format!("invalid emulator result: {error}"))
    }
}

struct Config {
    linker: PathBuf,
    work: PathBuf,
    targets: Vec<String>,
    scenarios: Vec<String>,
    rounds: usize,
    policy_boundaries: bool,
    require_incremental: bool,
    clang: OsString,
    ar: OsString,
    nm: OsString,
    node: OsString,
    emulator: Emulator,
}

impl Config {
    fn new() -> Self {
        let selection = list("BALD_TEST_FALLBACK_TARGETS");
        for target in &selection {
            assert!(TARGETS.iter().any(|entry| entry.name == target), "unknown target {target}");
        }
        let scenarios = list("BALD_TEST_FALLBACK_SCENARIOS");
        let policy_boundaries = enabled("BALD_TEST_FALLBACK_POLICY_BOUNDARIES");
        for name in &scenarios {
            assert!(SCENARIOS.iter().chain(POLICIES).any(|entry| entry.name == name), "unknown scenario {name}");
            assert!(
                !name.starts_with("policy-") || policy_boundaries,
                "policy scenarios require BALD_TEST_FALLBACK_POLICY_BOUNDARIES=1"
            );
        }
        let rounds =
            env::var("BALD_TEST_FALLBACK_ROUNDS").map_or(1, |value| value.parse().expect("positive round count"));
        assert!(rounds > 0, "round count must be positive");
        let linker = PathBuf::from(env::var_os("BALD_TEST_LINKER").expect("set BALD_TEST_LINKER"))
            .canonicalize()
            .expect("locate Bald linker");
        let work = PathBuf::from(env::var_os("BALD_TEST_FALLBACK_WORK").expect("set BALD_TEST_FALLBACK_WORK"));
        let work = std::path::absolute(work).unwrap();
        if let Some(parent) = work.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::create_dir(&work).unwrap_or_else(|error| panic!("new output directory {work:?}: {error}"));
        let work = work.canonicalize().unwrap();
        Self {
            linker,
            work,
            targets: selection,
            scenarios,
            rounds,
            policy_boundaries,
            require_incremental: enabled("BALD_TEST_FALLBACK_REQUIRE_INCREMENTAL"),
            clang: tool("CLANG", "clang"),
            ar: tool("LLVM_AR", "llvm-ar"),
            nm: tool("LLVM_NM", "llvm-nm"),
            node: tool("NODE", "node"),
            emulator: Emulator::start(),
        }
    }

    fn cases(&self) -> impl Iterator<Item = (&Target, &Scenario)> {
        let scenarios = if self.policy_boundaries { POLICIES } else { SCENARIOS };
        TARGETS
            .iter()
            .filter(|target| self.targets.is_empty() || self.targets.iter().any(|name| name == target.name))
            .flat_map(move |target| {
                scenarios
                    .iter()
                    .filter(move |scenario| {
                        (self.scenarios.is_empty() || self.scenarios.iter().any(|name| name == scenario.name))
                            && scenario.applies_to(target)
                    })
                    .map(move |scenario| (target, scenario))
            })
    }

    fn metadata(&self) -> Value {
        let files = [
            include_bytes!("main.rs").as_slice(),
            include_bytes!("case.rs").as_slice(),
            include_bytes!("matrix.rs").as_slice(),
            include_bytes!("fixture.rs").as_slice(),
            include_bytes!("../../../../scripts/fallback_emulation.py").as_slice(),
        ];
        let revision = checked(Command::new("git").current_dir(workspace()).args(["rev-parse", "HEAD"])).unwrap();
        let clang = checked(Command::new(&self.clang).arg("--version")).unwrap();
        json!({
            "linker": self.linker,
            "linker_sha256": digest(&fs::read(&self.linker).unwrap()),
            "harness_sha256": digest(&files.concat()),
            "revision": revision.trim(),
            "clang": clang,
            "python": self.emulator.version,
            "unicorn": self.emulator.unicorn,
            "argv": env::args().collect::<Vec<_>>(),
            "timing": "not measured",
        })
    }
}

fn counts<'a>(rows: impl IntoIterator<Item = &'a Value>, key: &str) -> BTreeMap<&'a str, usize> {
    let mut counts = BTreeMap::new();
    for row in rows {
        *counts.entry(row[key].as_str().unwrap()).or_insert(0) += 1;
    }
    counts
}

fn count_text(counts: BTreeMap<&str, usize>) -> String {
    let values: Vec<_> = counts.iter().map(|(name, count)| format!("'{name}': {count}")).collect();
    format!("{{{}}}", values.join(", "))
}

fn summary(rows: &[Value], errors: &[Value]) -> String {
    let mut report = String::from(
        "Deterministic incremental-link coverage inventory (not a workload fallback rate).\n\
         P = patched, R = structural replan, F = full link, N = unchanged/null link; sequences include edit, revert, repeat.\n\
         Controls are reported separately. Cold links and scratch links are not counted.\n\n\
         target\tscenario\tedit/revert/repeat outcomes\tunchanged controls\tfull-link categories\n",
    );
    let mut groups = Vec::new();
    let mut indices = BTreeMap::new();
    for row in rows {
        let key = (row["target"].as_str().unwrap(), row["scenario"].as_str().unwrap());
        let index = *indices.entry(key).or_insert_with(|| {
            groups.push((key, Vec::new()));
            groups.len() - 1
        });
        groups[index].1.push(row);
    }
    for ((target, scenario), rows) in groups {
        let (controls, edits): (Vec<_>, Vec<_>) =
            rows.into_iter().partition(|row| row["step"].as_str().unwrap().ends_with("unchanged"));
        let sequence: String = edits
            .iter()
            .map(|row| match row["verdict"].as_str().unwrap() {
                "patch" => 'P',
                "replan" => 'R',
                "full" => 'F',
                "null" => 'N',
                other => panic!("unknown verdict {other}"),
            })
            .collect();
        let controls = count_text(counts(controls, "verdict"));
        let categories = count_text(counts(edits.into_iter().filter(|row| row["verdict"] == "full"), "category"));
        writeln!(report, "{target}\t{scenario}\t{sequence}\t{controls}\t{categories}").unwrap();
    }
    writeln!(report, "\nRecorded outcomes: {}\nErrors: {}", count_text(counts(rows, "verdict")), errors.len()).unwrap();
    report
}

fn save_json(file: &Path, value: &Value) {
    fs::write(file, format!("{value:#}\n")).unwrap();
}

#[test]
#[ignore = "requires a Bald build, Clang, LLVM utilities, Node, and managed Python with Unicorn"]
fn incremental_fallback_matrix() {
    let config = Config::new();
    save_json(&config.work.join("metadata.json"), &config.metadata());
    let mut rows = Vec::new();
    let mut errors = Vec::new();
    for round in 0..config.rounds {
        for (target, scenario) in config.cases() {
            let directory = config.work.join(round.to_string()).join(target.name).join(scenario.name);
            match Case::new(&config, target, scenario, &directory).and_then(Case::run) {
                Ok(outcomes) => {
                    println!("{round} {} {}: {}", target.name, scenario.name, count_text(counts(&outcomes, "verdict")));
                    rows.extend(outcomes);
                }
                Err(error) => {
                    println!("ERROR {} {}: {error}", target.name, scenario.name);
                    errors.push(json!({"target": target.name, "scenario": scenario.name, "evidence": directory, "error": error}));
                }
            }
            save_json(&config.work.join("results.json"), &json!({"rows": rows, "errors": errors}));
        }
    }
    fs::write(config.work.join("summary.txt"), summary(&rows, &errors)).unwrap();
    println!(
        "{:#}",
        json!({"verdicts": counts(&rows, "verdict"), "categories": counts(&rows, "category"), "errors": errors.len()})
    );
    assert!(!rows.is_empty() && errors.is_empty(), "fallback results: {:?}", config.work.join("results.json"));
}
