//! Common driver for the PE model tests. Every case gets its own directory.
//! Keep the inputs, commands and images on either a harness or a linker error.
pub mod coff;

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use anyhow::{Context, Result, bail, ensure};
use bald_test_support_fuzz::{Rng, checked, root, run, symlink, which};
use bald_test_support_fuzz_jobs::nothing_checked;
use bald_test_support_lld::{Flavor, reference_lld_path};
use serde_json::Value;

pub const ENTRY: &str = "__declspec(dllimport) void __stdcall ExitProcess(unsigned);\n";
pub const WRITE: &str = include_str!("write.c");
pub const KERNEL32: &[&str] = &["ExitProcess", "GetStdHandle", "WriteFile"];
pub const X64: &str = "x64";

#[derive(Debug, Default)]
pub struct Outcome {
    pub rejected: bool,
    pub measured: usize,
    pub mode: &'static str,
    pub candidate: bool,
}

pub struct Case<'a> {
    pub dir: PathBuf,
    pub bald: &'a Path,
    pub arch: &'static str,
    pub native: bool,
    pub gnu: Option<&'a Path>,
    /// The Lean checker of finished images (`--checker`).
    pub checker: Option<&'a Path>,
}

impl Case<'_> {
    pub fn triple(&self) -> &'static str {
        if self.gnu.is_some() {
            "x86_64-w64-mingw32"
        } else if self.arch == X64 {
            "x86_64-pc-windows-msvc"
        } else {
            "aarch64-pc-windows-msvc"
        }
    }
    pub fn cmd(&self, tool: impl AsRef<std::ffi::OsStr>) -> Command {
        let mut c = Command::new(tool);
        c.current_dir(&self.dir);
        c
    }
    pub fn manifest(&self, document: Value) -> Result<()> {
        fs::write(self.dir.join("manifest.json"), serde_json::to_vec_pretty(&document)?)?;
        Ok(())
    }
    pub fn compile(&self, stem: &str, ext: &str, source: &str, flags: &[&str]) -> Result<String> {
        let file = format!("{stem}.{ext}");
        fs::write(self.dir.join(&file), source)?;
        let obj = format!("{stem}.obj");
        checked(
            self.cmd(if ext == "cc" { "clang++" } else { "clang" })
                .arg(format!("--target={}", self.triple()))
                .args(flags)
                .args(["-c", &file, "-o", &obj]),
            60,
            false,
        )?;
        Ok(obj)
    }
    pub fn c(&self, stem: &str, source: &str) -> Result<String> {
        self.compile(
            stem,
            "c",
            source,
            &["-O1", "-fno-stack-protector", "-mno-stack-arg-probe", "-fno-asynchronous-unwind-tables"],
        )
    }
    pub fn asm(&self, stem: &str, src: &str) -> Result<String> {
        self.compile(stem, "s", src, &[])
    }
    pub fn kernel(&self, imports: &[&str]) -> Result<String> {
        fs::write(self.dir.join("kernel32.def"), format!("LIBRARY kernel32.dll\nEXPORTS\n{}\n", imports.join("\n")))?;
        checked(
            self.cmd(reference_lld_path(Flavor::LldLink)).arg(format!("/machine:{}", self.arch)).args([
                "/def:kernel32.def",
                "/dll",
                "/noentry",
                "/out:kernel32.dll",
            ]),
            60,
            false,
        )?;
        Ok("kernel32.lib".into())
    }
    pub fn archive(&self, name: &str, members: &[String], gnu: bool) -> Result<String> {
        let mut cmd = if gnu {
            let mut cmd = self.cmd("llvm-ar");
            cmd.args(["rcs", "--format=gnu", name]);
            cmd
        } else {
            let mut cmd = self.cmd(reference_lld_path(Flavor::LldLink));
            cmd.arg("/lib").arg(format!("/out:{name}"));
            cmd
        };
        checked(cmd.args(members), 60, false)?;
        Ok(name.to_owned())
    }
    pub fn link_cmd(&self, candidate: bool) -> Command {
        if candidate {
            let mut cmd = self.cmd(self.bald);
            cmd.args(["-flavor", "link", "--no-fork"]).env("BALD_CACHE", "0");
            cmd
        } else {
            self.cmd(reference_lld_path(Flavor::LldLink))
        }
    }
    pub fn image(&self, candidate: bool, out: &str, arguments: &[String]) -> Result<()> {
        let mut cmd = if let Some(gnu) = self.gnu {
            let mut cmd = if candidate {
                let link = self.dir.join("x86_64-w64-mingw32-ld");
                symlink(self.bald, &link)?;
                let mut cmd = self.cmd(link);
                cmd.arg("--no-fork");
                cmd
            } else {
                self.cmd(gnu)
            };
            cmd.args(["-m", "i386pep", "-e", "mainCRTStartup", "--subsystem", "console", "-o", out]);
            cmd
        } else {
            let mut cmd = self.link_cmd(candidate);
            cmd.arg(format!("/machine:{}", self.arch))
                .args([
                    "/nodefaultlib",
                    "/subsystem:console",
                    "/entry:mainCRTStartup",
                    "/debug:symtab",
                    "/incremental:no",
                ])
                .arg(format!("/out:{out}"));
            cmd
        };
        checked(cmd.args(arguments), 60, candidate)?;
        self.audit(out)
    }
    /// Have the Lean checker read a finished image, if one was given.
    pub fn audit(&self, image: &str) -> Result<()> {
        if let Some(checker) = self.checker {
            checked(self.cmd(checker).arg(image), 60, false).with_context(|| format!("the checker refuses {image}"))?;
        }
        Ok(())
    }
    pub fn symbols(&self, image: &str, pattern: &str) -> Result<BTreeMap<String, u64>> {
        let nm = checked(self.cmd("llvm-nm").args(["--defined-only", image]), 30, false)?;
        let pattern = regex_lite::Regex::new(&format!("^{pattern}$"))?;
        let mut symbols = BTreeMap::new();
        for line in std::str::from_utf8(&nm.stdout)?.lines() {
            let mut words = line.split_whitespace();
            if let (Some(address), Some(kind), Some(name)) = (words.next(), words.next(), words.next())
                && matches!(kind, "T" | "t" | "D" | "d" | "R" | "r" | "B" | "b")
                && pattern.is_match(name)
            {
                symbols.insert(name.to_string(), u64::from_str_radix(address, 16)?);
            }
        }
        Ok(symbols)
    }
    pub fn execute(&self, image: &str) -> Result<(u32, String)> {
        if self.native {
            let output = run(&mut self.cmd(self.dir.join(image)), 30)?;
            let code = output.status.code().context("terminated by signal")? as u32;
            ensure!(code < 0xc000_0000, "{image} fault: {code:#x}");
            return Ok((code, output.stdout.into_iter().map(char::from).collect()));
        }
        let mut cmd = Command::new("uv");
        cmd.args(["run", "--managed-python", "--script"])
            .arg(root().join("scripts/pe-emulate.py"))
            .arg(self.dir.join(image))
            .args(["--json", "--max-insns", "2000000"]);
        let info: Value = serde_json::from_slice(&checked(&mut cmd, 120, false)?.stdout)?;
        ensure!(info["fault"].is_null(), "{image}: {}", info["fault"]);
        Ok((
            info["exit_code"].as_u64().context("missing exit code")? as u32,
            info["stdout"].as_str().context("missing stdout")?.to_string(),
        ))
    }
    pub fn link_pair(
        &self,
        arguments: &[String],
        outcome: &mut Outcome,
        mut check: impl FnMut(&str, bool) -> Result<()>,
    ) -> Result<()> {
        for (candidate, out) in [(false, "ref.exe"), (true, "bald.exe")] {
            outcome.candidate = candidate;
            self.image(candidate, out, arguments)?;
            check(out, candidate).with_context(|| format!("checking {out}"))?;
        }
        Ok(())
    }
    pub fn crt_flags(&self, gc: bool) -> Vec<String> {
        if self.gnu.is_some() {
            if gc { vec!["--gc-sections".into()] } else { vec![] }
        } else {
            vec![if gc { "/opt:ref" } else { "/opt:noref" }.to_owned()]
        }
    }
    pub fn units(
        &self,
        args: &mut Vec<String>,
        order: &[usize],
        archived: &BTreeSet<usize>,
        gnu_format: bool,
    ) -> Result<()> {
        args.push("entry.obj".into());
        args.extend(order.iter().map(|unit| format!("unit-{unit}.obj")));
        if !archived.is_empty() {
            let members: Vec<_> = archived.iter().map(|unit| format!("unit-{unit}.obj")).collect();
            args.push(self.archive(if gnu_format { "units.a" } else { "units.lib" }, &members, gnu_format)?);
        }
        Ok(())
    }
}
pub fn pick_units(count: usize, rng: &mut Rng) -> (Vec<usize>, BTreeSet<usize>) {
    let mut archived: BTreeSet<_> = (0..count).filter(|_| rng.chance(0.35)).collect();
    if archived.len() == count {
        archived.remove(&rng.below(count));
    }
    ((0..count).filter(|i| !archived.contains(i)).collect(), archived)
}
pub fn include_asm(lines: &[String]) -> String {
    format!("__asm__(\"{}\\n\");\n", lines.join("\\n").replace('"', "\\\""))
}
type Exercise = fn(&Case<'_>, &mut Rng, &mut Outcome) -> Result<()>;

pub fn launch(name: &str, exercise: Exercise) -> ExitCode {
    match campaign(name, exercise) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("harness: {error:#}");
            ExitCode::from(2)
        }
    }
}

fn campaign(name: &str, exercise: Exercise) -> Result<bool> {
    let archive = name == "archive-members-pe";
    let x64_only = archive || name == "weak-resolution-pe";
    let mingw = matches!(name, "init-order-pe" | "tls-semantic-pe");
    let native_option = matches!(name, "tls-semantic-pe" | "unwind-semantic-pe");
    let mut args = env::args().skip(1);
    let mut seed = None;
    let mut positional = vec![];
    let mut count = None;
    let mut work = env::temp_dir().join("bald-fuzz-probes");
    let mut bald = None;
    let mut checker = None;
    let mut native = false;
    let mut targets = vec![X64, "arm64"];
    let options = name == "options-pe";
    if options {
        targets.push("x86");
    }
    while let Some(arg) = args.next() {
        let mut value = || args.next().with_context(|| format!("missing value for {arg}"));
        match arg.as_str() {
            "--bald" => bald = Some(PathBuf::from(value()?)),
            "--checker" => checker = Some(std::path::absolute(value()?)?),
            "--seed" => seed = Some(value()?.parse::<u64>()?),
            "--seeds" => count = Some(value()?.parse::<u64>()?),
            "--work" => work = PathBuf::from(value()?),
            "--native" if native_option => native = true,
            "--arch" if !x64_only => {
                targets = value()?
                    .split(',')
                    .map(|s| match s {
                        "x64" => Ok(X64),
                        "arm64" => Ok("arm64"),
                        "x86" if options => Ok("x86"),
                        _ => bail!("unknown architecture {s}"),
                    })
                    .collect::<Result<_>>()?
            }
            "-h" | "--help" => {
                println!(
                    "fuzz-{name} [seconds] [seed] [--seed N] [--seeds N] [--bald PATH] [--work DIR] [--checker PeLinkRuntimeReplay]{}{}",
                    if x64_only { "" } else { " [--arch x64,arm64]" },
                    if native_option { " [--native]" } else { "" }
                );
                return Ok(true);
            }
            _ if !arg.starts_with('-') && positional.len() < 2 => positional.push(arg),
            _ => bail!("unexpected argument {arg}"),
        }
    }
    ensure!(!native || cfg!(windows), "--native requires Windows");
    let tools: &[&str] = match name {
        "archive-members-pe" => &["clang"],
        "weak-resolution-pe" => &[],
        "options-pe" => &["llvm-ar"],
        "export-relink-pe" => &["clang"],
        "unwind-semantic-pe" => &["clang++", "llvm-nm"],
        "pdb-semantic-pe" => &["clang++", "llvm-pdbutil", "llvm-symbolizer", "llvm-readobj"],
        _ if mingw => &["clang", "llvm-nm", "llvm-ar"],
        _ => &["clang", "llvm-nm"],
    };
    for tool in tools {
        if which(tool).is_none() {
            nothing_checked(format!("{tool} not found"));
        }
    }
    let budget = positional.first().map(|s| s.parse::<f64>()).transpose()?.unwrap_or_default();
    ensure!(budget.is_finite() && budget >= 0.0, "seconds must be finite and nonnegative");
    let count = count.unwrap_or(if budget > 0. { u64::MAX } else { 50 });
    let first = positional.get(1).map(|s| s.parse::<u64>()).transpose()?.or(seed).unwrap_or_else(|| {
        u64::from(SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default().subsec_nanos()) % (1 << 20)
    });
    let bald = bald
        .or_else(|| {
            ["ci-test", "release", "debug"]
                .iter()
                .map(|s| root().join("target").join(s).join("bald").with_extension(env::consts::EXE_EXTENSION))
                .find(|p| p.is_file())
        })
        .context("no Bald binary built")?;
    let bald = std::path::absolute(bald)?;
    ensure!(bald.is_file(), "missing {}", bald.display());
    let gnu = env::var_os("BALD_REFERENCE_MINGW_LD")
        .map(PathBuf::from)
        .unwrap_or_else(|| "/opt/bald-test/binutils-2.44-x86_64-w64-mingw32/bin/x86_64-w64-mingw32-ld".into());
    let modes = if !native && gnu.is_file() { &["msvc", "gnu"][..] } else { &["msvc"][..] };
    let parent = std::path::absolute(work)?.join(name);
    fs::create_dir_all(&parent)?;
    let mut findings = 0;
    let mut rejected = 0;
    let mut cases = 0;
    let mut tallies = BTreeMap::new();
    let start = Instant::now();
    for seed in (first..).take(count as usize) {
        if budget > 0. && start.elapsed().as_secs_f64() > budget {
            break;
        }
        let mut rng = Rng::new(seed);
        let mode = if mingw { rng.choice(modes) } else { "msvc" };
        let arch = if x64_only || mode == "gnu" { X64 } else { rng.choice(&targets) };
        if !targets.contains(&arch) {
            continue;
        }
        let id = if archive {
            seed.to_string()
        } else if mingw {
            format!("{seed}-{arch}-{mode}")
        } else {
            format!("{seed}-{arch}")
        };
        let dir = parent.join(&id);
        let dir = match fs::create_dir(&dir) {
            Ok(()) => dir,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                tempfile::Builder::new().prefix(&format!("{id}-")).tempdir_in(&parent)?.keep()
            }
            Err(e) => return Err(e.into()),
        };
        let c = Case {
            dir,
            bald: &bald,
            arch,
            native,
            gnu: (mode == "gnu").then_some(gnu.as_path()),
            checker: checker.as_deref(),
        };
        let mut out = Outcome { mode, ..Default::default() };
        let result = exercise(&c, &mut rng, &mut out);
        if result.is_ok() {
            fs::remove_dir_all(&c.dir)?;
        }
        if out.rejected {
            rejected += 1;
            continue;
        }
        if result.is_ok() || out.candidate {
            cases += 1;
            let tally = tallies.entry((arch, out.mode)).or_insert((0, 0usize));
            tally.0 += 1;
            tally.1 += out.measured;
        }
        if let Err(error) = result {
            findings += 1;
            println!(
                "seed {seed} ({arch} {}): {}: {error:#} (case in {})",
                out.mode,
                if out.candidate { "FINDING" } else { "harness" },
                c.dir.display()
            );
        }
    }
    let metric = match name {
        "gc-semantic-pe" => "loaded nodes collected",
        "icf-semantic-pe" => "cases with folds",
        "pdb-semantic-pe" => "data symbols compared",
        "weak-resolution-pe" => "cases both linkers link",
        "export-relink-pe" => "edits patched",
        "options-pe" => "facts compared",
        _ => "",
    };
    for ((arch, mode), (total, measure)) in &tallies {
        print!("  {arch} {mode}: {total} cases");
        if !metric.is_empty() {
            print!(", {measure} {metric}");
        }
        println!();
    }
    println!("PE {name}: {cases} cases, {rejected} rejected, {findings} disagreeing or failing");
    if !metric.is_empty() && cases > 0 && tallies.values().all(|(_, value)| *value == 0) {
        println!("FAILED: no {metric}");
        return Ok(false);
    }
    Ok(findings == 0 && cases > 0)
}

#[derive(serde::Serialize)]
pub struct Entry {
    pub function: String,
    pub id: usize,
}
#[derive(serde::Serialize)]
pub struct Section {
    pub table: &'static str,
    pub suffix: &'static str,
    pub inline: Option<usize>,
    pub entries: Vec<Entry>,
}
pub fn add_entry(sections: &mut Vec<Section>, table: &'static str, suffix: &'static str, entry: Entry) {
    if let Some(sec) = sections.iter_mut().find(|s| s.table == table && s.suffix == suffix && s.inline.is_none()) {
        sec.entries.push(entry);
    } else {
        sections.push(Section { table, suffix, inline: None, entries: vec![entry] });
    }
}
