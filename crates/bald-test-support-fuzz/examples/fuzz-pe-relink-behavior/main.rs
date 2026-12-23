//! Apply seeded source edits and compare incremental PE relinks with full links.
mod compare;
mod model;
use anyhow::{Context, Result, bail, ensure};
use bald_test_support_fuzz::{Rng, root, run, which};
use bald_test_support_fuzz_jobs::nothing_checked;
use model::{IMPORTS, Program};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, VecDeque};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Output};
use std::time::Instant;
use std::{env, fs};

struct Options {
    bald: PathBuf,
    arch: String,
    seed: u64,
    seeds: u64,
    steps: usize,
    seconds: Option<f64>,
    keep: bool,
    work: Option<PathBuf>,
    debug: bool,
    limit: u64,
}
#[derive(Default)]
struct Totals {
    generator: usize,
    invalid: usize,
    steps: usize,
    findings: usize,
    verdicts: BTreeMap<&'static str, usize>,
}
struct Session<'a> {
    args: &'a Options,
    seed: u64,
    dir: PathBuf,
    compiled: BTreeMap<String, Vec<u8>>,
    log: VecDeque<String>,
}
enum Check {
    Invalid,
    Passed,
    Failed(String),
}

impl Session<'_> {
    fn run(&mut self, cmd: &mut Command) -> Result<Output> {
        let output = run(cmd, 120)?;
        self.log.push_back(format!("$ {cmd:?}\n{}", String::from_utf8_lossy(&output.stderr)));
        if self.log.len() > 12 {
            self.log.pop_front();
        }
        Ok(output)
    }
    fn setup(&mut self) -> Result<()> {
        for d in ["src", "obj", "live", "scratch", "aux"] {
            fs::create_dir_all(self.dir.join(d))?;
        }
        let tool = match self.args.arch.as_str() {
            "x64" => "i386:x86-64",
            "arm64" => "arm64",
            _ => "i386",
        };
        let mut libraries: BTreeMap<&str, Vec<String>> = BTreeMap::new();
        let runtime = [("kernel32", "ExitProcess", Some(4)), ("msvcrt", "printf", None)];
        for (dll, name, stdcall) in runtime.into_iter().chain(IMPORTS.iter().map(|i| (i.dll, i.name, i.stdcall))) {
            let label = match stdcall {
                Some(bytes) if self.args.arch == "i386" => format!("{name}@{bytes}"),
                _ => name.to_owned(),
            };
            libraries.entry(dll).or_default().push(label);
        }
        for (dll, mut names) in libraries {
            names.sort_unstable();
            let def = self.dir.join("aux").join(format!("{dll}.def"));
            fs::write(&def, format!("LIBRARY {dll}.dll\nEXPORTS\n{}\n", names.join("\n")))?;
            let mut cmd = Command::new("llvm-dlltool");
            cmd.args(["-m", tool, "-d"]).arg(&def).arg("-l").arg(def.with_extension("lib"));
            if self.args.arch == "i386" {
                cmd.arg("-k");
            }
            ensure!(self.run(&mut cmd)?.status.success(), "{}", self.log.back().unwrap());
        }
        Ok(())
    }
    fn compile(&mut self, p: &Program) -> Result<bool> {
        let triple = match self.args.arch.as_str() {
            "x64" => "x86_64",
            "arm64" => "aarch64",
            _ => "i686",
        };
        let src = self.dir.join("src");
        let header = p.header();
        let sources = p.sources();
        let write = |name: &str, s: &str| -> Result<()> {
            let path = src.join(name);
            if fs::read_to_string(&path).as_deref().ok() != Some(s) {
                fs::write(path, s)?;
            }
            Ok(())
        };
        write("shared.h", &header)?;
        for s in &sources {
            write(&s.name, &s.text)?;
        }
        for s in sources {
            let mut hash = Sha256::new();
            hash.update(&s.text);
            hash.update(s.opt);
            if s.includes {
                hash.update(&header);
            }
            let digest = hash.finalize().to_vec();
            let obj = self.dir.join("obj").join(&s.name).with_extension("obj");
            if self.compiled.get(&s.name) == Some(&digest) && obj.exists() {
                continue;
            }
            let cpp = s.name.ends_with(".cpp");
            let mut cmd = Command::new(if cpp { "clang++" } else { "clang" });
            cmd.arg(format!("--target={triple}-pc-windows-msvc")).arg("-c");
            if cpp {
                cmd.args(["-fno-exceptions", "-fno-rtti", "-fno-threadsafe-statics"]);
            }
            cmd.args(["-fno-builtin", s.opt, "-I"]).arg(&src).arg(src.join(&s.name)).arg("-o").arg(&obj);
            if self.args.debug {
                cmd.args(["-g", "-gcodeview"]);
            }
            if !self.run(&mut cmd)?.status.success() {
                self.compiled.remove(&s.name);
                return Ok(false);
            }
            self.compiled.insert(s.name, digest);
        }
        Ok(true)
    }
    fn link(&mut self, cache: bool) -> Result<(bool, &'static str, String)> {
        let out = self.dir.join(if cache { "live" } else { "scratch" });
        let mut cmd = Command::new(&self.args.bald);
        if cache {
            cmd.env_remove("BALD_CACHE");
        } else {
            cmd.env("BALD_CACHE", "0");
        }
        if self.seed.is_multiple_of(2) {
            cmd.env("BALD_INTERNAL_TEST_PE_REPLACE", "0");
        }
        cmd.args(["--no-fork", "--stats", "/incremental", "/entry:entry", "/subsystem:console", "/nodefaultlib"])
            .arg(format!("/out:{}", out.join("prog.exe").display()));
        if self.args.debug {
            cmd.args(["/debug:full", "/pdbaltpath:prog.pdb"]).arg(format!("/pdb:{}", out.join("prog.pdb").display()));
        }
        // main precedes all units in the source map, and edits keep unit names stable.
        for name in self.compiled.keys() {
            cmd.arg(self.dir.join("obj").join(name).with_extension("obj"));
        }
        cmd.arg(self.dir.join("aux/kernel32.lib")).arg(self.dir.join("aux/msvcrt.lib"));
        let output = self.run(&mut cmd)?;
        let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
        let verdict = if stderr.contains("patch-link") {
            if stderr.contains(" pe-replace:") { "replace" } else { "patch" }
        } else if stderr.contains("null-link") {
            "null"
        } else {
            "full"
        };
        Ok((output.status.success(), verdict, stderr))
    }
    fn check(&mut self, totals: &mut Totals) -> Result<Check> {
        let (live_ok, verdict, live_err) = self.link(true)?;
        let (scratch_ok, _, scratch_err) = self.link(false)?;
        if !live_ok && !scratch_ok {
            return Ok(Check::Invalid);
        }
        if live_ok != scratch_ok {
            let succeeded = if scratch_ok { "scratch" } else { "incremental" };
            return Ok(Check::Failed(format!(
                "only the {succeeded} link succeeded\nincremental: {live_err}\nscratch: {scratch_err}"
            )));
        }
        *totals.verdicts.entry(verdict).or_default() += 1;
        let live = self.dir.join("live/prog.exe");
        let scratch = self.dir.join("scratch/prog.exe");
        if self.args.debug {
            for image in [&live, &scratch] {
                let output = self.run(
                    Command::new("llvm-pdbutil")
                        .args(["dump", "-summary", "-section-headers", "-symbols"])
                        .arg(image.with_extension("pdb")),
                )?;
                if !output.status.success() {
                    return Ok(Check::Failed(format!(
                        "PDB after a {verdict} link is unreadable: {}",
                        String::from_utf8_lossy(&output.stderr)
                    )));
                }
            }
        }
        Ok(match compare::check(&live, &scratch, verdict, self.args.limit) {
            Ok(()) => Check::Passed,
            Err(error) => Check::Failed(format!("{error:#}")),
        })
    }

    fn keep(&self, step: usize, edits: &[String], finding: &str) -> Result<PathBuf> {
        let arch = &self.args.arch;
        let seed = self.seed;
        let target = self.dir.parent().unwrap().join("findings").join(format!("{arch}-seed{seed}-step{step}"));
        if target.exists() {
            fs::remove_dir_all(&target)?;
        }
        copy_tree(&self.dir, &target)?;
        let debug = if self.args.debug { " --debug" } else { "" };
        let log = self.log.iter().cloned().collect::<Vec<_>>().join("\n");
        fs::write(
            target.join("REPRO.txt"),
            format!(
                "arch {arch}, seed {seed}, failed at step {step}\nreplay: {:?} --arch {arch} --seed {seed} --seeds 1 --steps {step} --bald {:?} --max-insns {}{debug}\n\nedits:\n{}\n\nfinding:\n{finding}\n\nlast commands:\n{log}",
                env::current_exe()?,
                self.args.bald,
                self.args.limit,
                edits.join("\n")
            ),
        )?;
        Ok(target)
    }
}

fn copy_tree(src: &Path, dst: &Path) -> Result<()> {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let target = dst.join(entry.file_name());
        if entry.file_type()?.is_dir() {
            copy_tree(&entry.path(), &target)?;
        } else {
            fs::copy(entry.path(), target)?;
        }
    }
    Ok(())
}
fn fuzz_seed(args: &Options, seed: u64, work: &Path, totals: &mut Totals) -> Result<()> {
    let arch = &args.arch;
    let dir = work.join(format!("{arch}-seed{seed}"));
    if dir.exists() {
        fs::remove_dir_all(&dir)?;
    }
    let mut session = Session { args, seed, dir, compiled: BTreeMap::new(), log: VecDeque::new() };
    let mut r = Rng::new(seed);
    let mut p = Program::new(&mut r);
    session.setup()?;
    let mut edits = vec!["0: initial program".into()];
    if !session.compile(&p)? {
        totals.generator += 1;
        eprintln!("{arch} seed {seed} does not compile: {}", session.log.back().unwrap());
        return Ok(());
    }
    let mut result = session.check(totals)?;
    if matches!(result, Check::Invalid) {
        totals.generator += 1;
        eprintln!("{arch} seed {seed} does not link: {}", session.log.back().unwrap());
        return Ok(());
    }
    let mut step = 0;
    while matches!(result, Check::Passed) && step < args.steps {
        step += 1;
        let saved = p.clone();
        let Some(edit) = p.edit(&mut r) else { continue };
        edits.push(format!("{step}: {edit}"));
        if !session.compile(&p)? {
            totals.generator += 1;
            eprintln!("{arch} seed {seed} step {step}: {edit} does not compile: {}", session.log.back().unwrap());
            edits.last_mut().unwrap().push_str(" (does not compile: undone)");
            p = saved;
            ensure!(session.compile(&p)?, "could not rebuild the previous program");
            continue;
        }
        totals.steps += 1;
        result = session.check(totals)?;
        if matches!(result, Check::Invalid) {
            totals.invalid += 1;
            edits.last_mut().unwrap().push_str(" (both links refused: undone)");
            p = saved;
            ensure!(session.compile(&p)?, "could not rebuild the previous program");
            result = session.check(totals)?;
            if matches!(result, Check::Invalid) {
                result = Check::Failed("undoing an edit both links refused leaves a program neither links".into());
            }
        }
    }
    if let Check::Failed(message) = result {
        let target = session.keep(step, &edits, &message)?;
        totals.findings += 1;
        eprintln!(
            "FINDING {arch} seed {seed} step {step}: {}\n  kept in {}",
            message.lines().next().unwrap_or_default(),
            target.display()
        );
    } else if !args.keep {
        fs::remove_dir_all(session.dir)?;
    }
    Ok(())
}
fn campaign() -> Result<bool> {
    let mut o = Options {
        bald: root().join("target/ci-test").join(format!("bald{}", env::consts::EXE_SUFFIX)),
        arch: "x64".into(),
        seed: 1,
        seeds: 1000,
        steps: 25,
        seconds: None,
        keep: false,
        work: None,
        debug: false,
        limit: 20_000_000,
    };
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        let mut value = || args.next().with_context(|| format!("missing value for {arg}"));
        match arg.as_str() {
            "--arch" => {
                o.arch = value()?;
                ensure!(matches!(o.arch.as_str(), "x64" | "arm64" | "i386"), "unsupported arch {}", o.arch);
            }
            "--bald" => o.bald = value()?.into(),
            "--seed" => o.seed = value()?.parse()?,
            "--seeds" => o.seeds = value()?.parse()?,
            "--steps" => o.steps = value()?.parse()?,
            "--seconds" => o.seconds = Some(value()?.parse()?),
            "--work" => o.work = Some(value()?.into()),
            "--max-insns" => o.limit = value()?.parse()?,
            "--debug" => o.debug = true,
            "--keep" => o.keep = true,
            "--help" | "-h" => {
                println!(
                    "fuzz-pe-relink-behavior [--bald PATH] [--arch x64|arm64|i386] [--seed N] [--seeds N] [--steps N] [--seconds S] [--work DIR] [--keep] [--debug] [--max-insns N]"
                );
                return Ok(true);
            }
            _ => bail!("unknown option: {arg}"),
        }
    }
    for tool in ["clang", "clang++", "llvm-dlltool"] {
        if which(tool).is_none() {
            nothing_checked(format!("{tool} not found"));
        }
    }
    ensure!(o.bald.is_file(), "no Bald binary at {}", o.bald.display());
    let work = if let Some(w) = &o.work {
        std::path::absolute(w)?
    } else {
        tempfile::Builder::new().prefix("bald-pe-relink-behavior-").tempdir()?.keep()
    };
    fs::create_dir_all(work.join("findings"))?;
    let mut totals = Totals::default();
    let start = Instant::now();
    let mut seeds = 0;
    for seed in (o.seed..).take(o.seeds as usize) {
        if o.seconds.is_some_and(|s| start.elapsed().as_secs_f64() > s) {
            break;
        }
        fuzz_seed(&o, seed, &work, &mut totals)?;
        seeds += 1;
    }
    let verdicts = totals.verdicts.iter().map(|(k, v)| format!("{k} {v}")).collect::<Vec<_>>().join(", ");
    println!(
        "{}: {seeds} seeds, {} edits ({verdicts}), {} undone, {} generator failures, {} findings",
        o.arch, totals.steps, totals.invalid, totals.generator, totals.findings
    );
    ensure!(totals.steps > 0, "no edit was checked");
    let ok = totals.findings == 0 && totals.generator == 0;
    if !ok {
        println!("findings in {}", work.join("findings").display());
    } else if o.work.is_none() && !o.keep {
        fs::remove_dir_all(work)?;
    }
    Ok(ok)
}

fn main() -> ExitCode {
    match campaign() {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(e) => {
            eprintln!("harness: {e:#}");
            ExitCode::from(2)
        }
    }
}

#[test]
fn replay_source_bytes() {
    // Hash the generated header, entry point, then units in link order.
    // The original driver produced these digests for seed 1.
    let mut rng = Rng::new(1);
    let mut p = Program::new(&mut rng);
    let digest = |p: &Program| {
        let mut h = Sha256::new();
        h.update(p.header());
        for src in p.sources() {
            h.update(src.text);
        }
        h.finalize().iter().map(|b| format!("{b:02x}")).collect::<String>()
    };
    assert_eq!(digest(&p), "9af789d9e59ef2f69a707df5319a70c6cfac073e54300af7891daffac5fa3500");
    for _ in 0..100 {
        p.edit(&mut rng);
    }
    assert_eq!(digest(&p), "bd76419f101ea8c6fa5a244e148fdd1b80629a50de818d4aaba037f200d1e44e");
}
