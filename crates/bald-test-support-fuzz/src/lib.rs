//! Local correctness campaigns for Bald. The examples are standalone drivers.
use anyhow::{Context, Result, anyhow, bail, ensure};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fmt::Display;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Duration, Instant};
mod process;
mod rng;
mod target;

#[derive(Clone)]
pub struct Rng {
    mt: [u32; 624],
    index: usize,
}

#[derive(Debug)]
struct Finding(String);
impl Display for Finding {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for Finding {}
pub fn finding(message: impl Display) -> anyhow::Error {
    Finding(message.to_string()).into()
}
pub fn is_finding(error: &anyhow::Error) -> bool {
    error.is::<Finding>()
}
pub fn ensure_candidate(condition: bool, message: impl Display) -> Result<()> {
    if !condition {
        return Err(finding(message));
    }
    Ok(())
}

pub fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap().to_owned()
}
pub fn default_bald() -> PathBuf {
    root().join("target/release").join(format!("bald{}", std::env::consts::EXE_SUFFIX))
}
fn search_path() -> std::ffi::OsString {
    let path = std::env::var_os("PATH").unwrap_or_default();
    let extra = std::env::var_os("BALD_TEST_CROSS_BIN").map(PathBuf::from);
    std::env::join_paths(extra.into_iter().chain(std::env::split_paths(&path))).unwrap_or(path)
}
pub fn which(tool: &str) -> Option<PathBuf> {
    std::env::split_paths(&search_path())
        .map(|p| p.join(tool))
        .flat_map(|p| if cfg!(windows) && p.extension().is_none() { vec![p.with_extension("exe"), p] } else { vec![p] })
        .find(|p| p.is_file())
        .and_then(|p| std::path::absolute(p).ok())
}
pub fn symlink(target: &Path, link: &Path) -> Result<()> {
    #[cfg(unix)]
    std::os::unix::fs::symlink(target, link)?;
    #[cfg(not(unix))]
    fs::copy(target, link)?;
    Ok(())
}

pub fn run(cmd: &mut Command, seconds: u64) -> Result<Output> {
    process::capture(cmd, Duration::from_secs(seconds)).with_context(|| format!("running {cmd:?}"))
}
/// Run `cmd` and kill its process group after `after`, as an interrupted
/// build does: whether it was killed before it finished.
pub fn interrupt(cmd: &mut Command, after: Duration) -> Result<bool> {
    match process::capture(cmd, after) {
        Ok(_) => Ok(false),
        Err(error) if error.is::<process::Timeout>() => Ok(true),
        Err(error) => Err(error.context(format!("running {cmd:?}"))),
    }
}
pub fn checked(cmd: &mut Command, seconds: u64, candidate: bool) -> Result<Output> {
    if candidate {
        cmd.env("BALD_CACHE", "0");
    }
    let output = run(cmd, seconds)
        .map_err(|err| if candidate && err.is::<process::Timeout>() { finding(format!("{err:#}")) } else { err })?;
    if !output.status.success() {
        let message = format!("{cmd:?} failed ({})\n{}", output.status, String::from_utf8_lossy(&output.stderr));
        if candidate {
            return Err(finding(message));
        }
        bail!(message)
    }
    Ok(output)
}

pub const RUNTIME_C: &str = include_str!("start.c");
/// The single target of WebAssembly campaigns: they compile with clang and
/// compare with the reference wasm-ld in the `lld` mode.
pub const WASM32: Target = Target { name: "wasm32", triple: None, cflags: &[], qemu: None };
pub const FREESTANDING: &[&str] =
    &["-ffreestanding", "-nostdlib", "-fno-stack-protector", "-fno-asynchronous-unwind-tables"];
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub struct Target {
    pub name: &'static str,
    pub triple: Option<&'static str>,
    pub cflags: &'static [&'static str],
    pub qemu: Option<&'static str>,
}
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
enum Outcome {
    Accepted,
    Rejected,
    Skipped,
}
pub struct Case {
    pub dir: PathBuf,
    pub bald: PathBuf,
    pub target: Target,
    pub mode: &'static str,
    pub seed: u64,
    pub index: usize,
    outcome: Cell<Outcome>,
}
impl Case {
    pub fn cmd(&self, tool: impl AsRef<OsStr>) -> Command {
        let mut cmd = Command::new(tool);
        cmd.current_dir(&self.dir);
        if std::env::var_os("BALD_TEST_CROSS_BIN").is_some() {
            cmd.env("PATH", search_path());
        }
        cmd
    }
    pub fn write(&self, name: impl AsRef<Path>, data: impl AsRef<[u8]>) -> Result<()> {
        Ok(fs::write(self.dir.join(name), data)?)
    }
    pub fn skip(&self) {
        self.outcome.set(Outcome::Skipped);
    }
    pub fn matched_rejection(&self) {
        self.outcome.set(Outcome::Rejected);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Selection {
    Rounds,
    Sequential,
    Random,
    NativeRandom,
    Native,
    /// [`WASM32`] alone, with sequential case seeds.
    Wasm,
}
struct Options {
    targets: Vec<Target>,
    modes: Vec<&'static str>,
    budget: Duration,
    seed: u64,
    bald: PathBuf,
}
fn options(selection: Selection, tools: &[&str]) -> Result<Options> {
    let mut targets = Vec::new();
    let mut modes = Vec::new();
    let mut positional = Vec::new();
    let mut args = std::env::args().skip(1);
    let mut bald = default_bald();
    while let Some(arg) = args.next() {
        let mut value = || args.next().with_context(|| format!("{arg} requires a value"));
        match arg.as_str() {
            "--bald" => bald = std::path::absolute(value()?)?,
            "--arch" => {
                for name in value()?.split(',') {
                    let t = *target::TARGETS
                        .iter()
                        .find(|t| t.name == name)
                        .ok_or_else(|| anyhow!("unknown --arch {name}"))?;
                    ensure!(t.available(tools), "--arch {name}: toolchain or QEMU missing");
                    if !targets.contains(&t) {
                        targets.push(t);
                    }
                }
            }
            "--mode" => {
                for mode in value()?.split(',') {
                    let m = match mode {
                        "gnu" => "gnu",
                        "lld" => "lld",
                        _ => bail!("unknown --mode {mode}"),
                    };
                    if !modes.contains(&m) {
                        modes.push(m);
                    }
                }
            }
            "-h" | "--help" => {
                println!(
                    "Usage: {} [seconds] [seed] [--bald PATH] [--arch LIST] [--mode gnu,lld]",
                    std::env::args().next().unwrap()
                );
                std::process::exit(0);
            }
            _ => positional.push(arg),
        }
    }
    ensure!(positional.len() <= 2, "expected [seconds] [seed]");
    let seconds = positional.first().map(|s| s.parse::<f64>()).transpose()?.unwrap_or(60.);
    let seed = positional.get(1).map(|s| s.parse::<u64>()).transpose()?.unwrap_or(0);
    if selection == Selection::Wasm {
        ensure!(targets.is_empty(), "WebAssembly campaigns take no --arch");
        ensure!(modes.iter().all(|m| *m == "lld"), "WebAssembly campaigns compare with wasm-ld only");
        let ready = tools.iter().all(|t| which(t).is_some())
            && bald_test_support_lld::reference_lld_path(bald_test_support_lld::Flavor::WasmLd).is_file();
        return Ok(Options {
            targets: if ready { vec![WASM32] } else { vec![] },
            modes: vec!["lld"],
            budget: Duration::try_from_secs_f64(seconds)?,
            seed,
            bald,
        });
    }
    if targets.is_empty() {
        targets.extend(target::TARGETS.into_iter().filter(|t| t.available(tools)));
    }
    if modes.is_empty() {
        modes.extend(["gnu", "lld"]);
    }
    if matches!(selection, Selection::Native | Selection::NativeRandom) {
        targets.retain(|t| t.name == "x86_64" && cfg!(target_arch = "x86_64"));
    }
    if selection == Selection::Native {
        modes.retain(|m| *m == "gnu");
    }
    Ok(Options { targets, modes, budget: Duration::try_from_secs_f64(seconds)?, seed, bald })
}

#[derive(Default)]
struct Counts {
    accepted: usize,
    rejected: usize,
    skipped: usize,
    states: BTreeSet<Vec<String>>,
    totals: BTreeMap<String, usize>,
}
impl Counts {
    fn record(&mut self, case: &Case) -> Result<()> {
        match case.outcome.get() {
            Outcome::Skipped => {
                self.skipped += 1;
                return Ok(());
            }
            Outcome::Rejected => self.rejected += 1,
            Outcome::Accepted => self.accepted += 1,
        }
        let pair = format!("{}/{}", case.target.name, case.mode);
        let mut keys = vec![pair.clone()];
        for key in [case.target.name, case.mode, &pair] {
            *self.totals.entry(key.to_owned()).or_default() += 1;
        }
        for name in ["manifest.json", "shape.json", "model.json"] {
            let path = case.dir.join(name);
            if !path.is_file() {
                continue;
            }
            let manifest: serde_json::Value = serde_json::from_slice(&fs::read(path)?)?;
            if manifest["gc_sections"] == true {
                keys.push("gc-sections".to_owned());
            }
            if let Some(flags) = manifest["coverage"].as_object() {
                for (key, value) in flags {
                    if !key.starts_with("arch_")
                        && !key.starts_with("mode_")
                        && (value == true || value.as_u64().is_some_and(|n| n > 0))
                    {
                        keys.push(key.clone());
                    }
                }
            }
            break;
        }
        for key in keys.iter().skip(1) {
            *self.totals.entry(key.clone()).or_default() += 1;
        }
        self.states.insert(keys);
        Ok(())
    }
}

fn campaign(
    label: &str,
    tools: &[&str],
    selection: Selection,
    action: impl FnMut(&Case, &mut Rng) -> Result<()>,
) -> Result<()> {
    let opts = options(selection, tools)?;
    execute(label, tools, selection, opts, action)
}

fn round_pair(pairs: &mut [(Target, &'static str)], schedule: &mut Rng, index: usize) -> (Target, &'static str) {
    let pos = index % pairs.len();
    if pos == 0 {
        schedule.shuffle(pairs);
    }
    pairs[pos]
}

fn execute(
    label: &str,
    tools: &[&str],
    selection: Selection,
    opts: Options,
    mut action: impl FnMut(&Case, &mut Rng) -> Result<()>,
) -> Result<()> {
    let Options { targets, modes, budget, seed, bald } = opts;
    if targets.is_empty() || modes.is_empty() {
        println!("skipping {label}: missing compatible toolchain ({})", tools.join(", "));
        return Ok(());
    }
    ensure!(bald.is_file(), "build the linker first ({} missing)", bald.display());
    let mut seeds = Rng::new(seed);
    let mut schedule = Rng::new(seed);
    let mut pairs: Vec<_> = targets.iter().flat_map(|&t| modes.iter().map(move |&m| (t, m))).collect();
    let work = tempfile::Builder::new().prefix("bald-semantic-").tempdir()?;
    let mut counts = Counts::default();
    let start = Instant::now();
    let mut index = 0;
    while index == 0 || start.elapsed() < budget {
        let case_seed = if matches!(selection, Selection::Sequential | Selection::Wasm) {
            seed.wrapping_add(index as u64)
        } else {
            seeds.bits(64)
        };
        let mut rng = Rng::new(case_seed);
        let (target, mode) = match selection {
            Selection::Rounds | Selection::Sequential | Selection::Wasm => round_pair(&mut pairs, &mut schedule, index),
            Selection::Random => (rng.choice(&targets), rng.choice(&modes)),
            Selection::NativeRandom => (targets[0], rng.choice(&modes)),
            Selection::Native => pairs[0],
        };
        let dir = work.path().join(format!("case-{index:06}"));
        fs::create_dir(&dir)?;
        let case = Case {
            dir,
            bald: bald.clone(),
            target,
            mode,
            seed: case_seed,
            index,
            outcome: Cell::new(Outcome::Accepted),
        };
        if let Err(err) = action(&case, &mut rng).and_then(|()| counts.record(&case)) {
            let path = work.keep();
            let message = format!("case {index}, seed {case_seed}, {} {mode}: {err:#}", target.name);
            let _ = fs::write(
                case.dir.join("REPRO.txt"),
                format!("{message}\nargs {:?}\n", std::env::args_os().collect::<Vec<_>>()),
            );
            eprintln!("preserved at {} (workspace {})", case.dir.display(), path.display());
            return Err(err.context(format!("{label} case {index}, seed {case_seed}, {} {mode}", target.name)));
        }
        fs::remove_dir_all(case.dir)?;
        index += 1;
    }
    let compared = counts.accepted + counts.rejected;
    let status = if compared == 0 { "no comparisons" } else { "clean" };
    let tally = counts.totals.iter().map(|(k, n)| format!("{k} {n}")).collect::<Vec<_>>().join(", ");
    println!(
        "{index} {label} cases — {status} ({compared} compared, {} accepted, {} matched rejections, {} skipped, {} distinct recorded coverage combinations) [{tally}]",
        counts.accepted,
        counts.rejected,
        counts.skipped,
        counts.states.len()
    );
    Ok(())
}

fn launch(result: Result<()>) {
    if let Err(error) = result {
        if is_finding(&error) {
            eprintln!("FINDING {error:#}");
            std::process::exit(1);
        }
        eprintln!("harness error: {error:#}");
        std::process::exit(2);
    }
}
pub fn semantic(label: &str, tools: &[&str], action: impl FnMut(&Case, &mut Rng) -> Result<()>) {
    launch(campaign(label, tools, Selection::Rounds, action))
}
pub fn semantic_native(label: &str, tools: &[&str], action: impl FnMut(&Case, &mut Rng) -> Result<()>) {
    launch(campaign(label, tools, Selection::Native, action))
}
pub fn semantic_random(
    label: &str,
    tools: &[&str],
    native_only: bool,
    action: impl FnMut(&Case, &mut Rng) -> Result<()>,
) {
    launch(campaign(label, tools, if native_only { Selection::NativeRandom } else { Selection::Random }, action))
}
/// A WebAssembly campaign: case `index` uses seed `seed + index`, so a
/// reported seed reproduces with `[seconds] SEED`.
pub fn semantic_wasm(label: &str, tools: &[&str], action: impl FnMut(&Case, &mut Rng) -> Result<()>) {
    launch(campaign(label, tools, Selection::Wasm, action))
}
pub fn semantic_sequential(label: &str, tools: &[&str], action: impl FnMut(&Case, &mut Rng) -> Result<()>) {
    launch(campaign(label, tools, Selection::Sequential, action))
}

#[cfg(test)]
mod tests;
