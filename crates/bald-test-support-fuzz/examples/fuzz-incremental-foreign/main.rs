//! Compare cached Mach-O and Wasm relinks with scratch links after each edit.
//!
//! Each case generates freestanding C units that call, read and point into
//! each other, links them, then applies batches of seeded edits, mostly
//! small ones that an in-place patch can take. After each batch the cached
//! link and a scratch link of the same objects must agree:
//! - a null link leaves the output's bytes alone;
//! - a byte-preserving route (null, a Wasm patch, a Mach-O plain patch)
//!   applied to an output identical to its scratch link stays identical;
//! - otherwise the two run alike: Wasm under Node, Mach-O in Unicorn through
//!   `scripts/fallback_emulation.py`. Identical images are not run again.
//!
//! Some relinks follow a link killed at a random point within the previous
//! link's duration, as an interrupted build leaves the output and cache.
mod model;
use anyhow::{Context, Result, bail};
use bald_test_support_fuzz::{
    Case, Rng, checked, ensure_candidate, finding, interrupt, root, run, semantic_native, which,
};
use bald_test_support_fuzz_jobs::nothing_checked;
use model::Program;
use serde_json::json;
use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::time::{Duration, Instant};

type Tally = BTreeMap<String, usize>;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Format {
    Wasm,
    MachO(&'static str),
}

impl Format {
    fn name(self) -> String {
        match self {
            Format::Wasm => "wasm".into(),
            Format::MachO(arch) => format!("macho-{arch}"),
        }
    }
    fn triple(self) -> String {
        match self {
            Format::Wasm => "wasm32".into(),
            Format::MachO(arch) => format!("{arch}-apple-macos11"),
        }
    }
}

/// What the host can build and run, probed once.
struct Tools {
    formats: Vec<Format>,
    nm: Option<PathBuf>,
}

fn compiles(triple: &str) -> bool {
    let Ok(dir) = tempfile::tempdir() else { return false };
    fs::write(dir.path().join("p.c"), "int p;\n").is_ok()
        && run(Command::new("clang").current_dir(dir.path()).arg(format!("--target={triple}")).args(["-c", "p.c"]), 60)
            .is_ok_and(|out| out.status.success())
}

fn llvm_nm() -> Option<PathBuf> {
    let versioned = (14..=24).rev().map(|v| format!("llvm-nm-{v}"));
    std::iter::once("llvm-nm".to_owned()).chain(versioned).find_map(|name| which(&name)).or_else(|| {
        let clang = which("clang")?.canonicalize().ok()?;
        Some(clang.parent()?.join("llvm-nm")).filter(|p| p.is_file())
    })
}

impl Tools {
    fn probe() -> Self {
        let mut formats = Vec::new();
        if which("node").is_some() && compiles("wasm32") {
            formats.push(Format::Wasm);
        }
        let nm = llvm_nm();
        if nm.is_some() && which("uv").is_some() {
            formats.extend(["arm64", "x86_64"].map(Format::MachO).into_iter().filter(|f| compiles(&f.triple())));
        }
        Tools { formats, nm }
    }
}

/// One case's fixed choices.
struct Setup {
    format: Format,
    cflags: Vec<&'static str>,
    link: Vec<&'static str>,
    /// rustc-style codegen unit names, which Wasm re-places.
    units: bool,
    /// Whether the emulator can run the image: it applies no chained fixups.
    runnable: bool,
}

impl Setup {
    fn new(format: Format, rng: &mut Rng) -> Self {
        let mut cflags = vec![rng.choice(&["-O0", "-O1", "-O2"])];
        if rng.chance(0.3) {
            cflags.push("-g");
        }
        let mut link = Vec::new();
        if rng.chance(0.8) {
            link.push("--incremental");
        }
        let (mut units, mut runnable) = (false, true);
        match format {
            Format::Wasm => {
                units = rng.chance(0.6);
                if rng.chance(0.3) {
                    link.push("--no-gc-sections");
                }
            }
            Format::MachO(_) => {
                cflags.push("-fno-stack-protector");
                runnable = rng.chance(0.75);
                if runnable {
                    link.push("-no_fixup_chains");
                }
                if rng.chance(0.4) {
                    link.push("-dead_strip");
                }
            }
        }
        Setup { format, cflags, link, units, runnable }
    }
    fn object(&self, stem: &str) -> String {
        if self.units { format!("{stem}.rcgu.o") } else { format!("{stem}.o") }
    }
    fn image(&self) -> &'static str {
        match self.format {
            Format::Wasm => "fuzz.wasm",
            Format::MachO(_) => "libfuzz.dylib",
        }
    }
}

struct Session<'a> {
    c: &'a Case,
    setup: Setup,
    nm: Option<&'a PathBuf>,
    /// The source each object was last compiled from.
    compiled: HashMap<String, String>,
    stems: Vec<String>,
}

impl Session<'_> {
    /// Compile only the units whose source changed.
    fn compile(&mut self, program: &Program) -> Result<()> {
        let sources = (0..program.units()).map(|i| (format!("u{i}"), program.source(i)));
        for (stem, source) in sources.chain([("entry".to_owned(), program.entry_source())]) {
            if self.compiled.get(&stem) == Some(&source) {
                continue;
            }
            self.c.write(format!("{stem}.c"), &source)?;
            let mut cmd = self.c.cmd("clang");
            cmd.arg(format!("--target={}", self.setup.format.triple())).arg("-c").args(&self.setup.cflags);
            checked(cmd.arg(format!("{stem}.c")).arg("-o").arg(self.setup.object(&stem)), 60, false)?;
            self.compiled.insert(stem, source);
        }
        self.stems = (0..program.units()).map(|i| format!("u{i}")).chain(["entry".to_owned()]).collect();
        Ok(())
    }

    fn link_command(&self, cached: bool) -> Command {
        let mut cmd = self.c.cmd(&self.c.bald);
        if cached {
            cmd.env("BALD_CACHE", self.c.dir.join("cache")).env("BALD_INTERNAL_REPLACE_SPACING", "0");
        } else {
            cmd.env("BALD_CACHE", "0");
        }
        match self.setup.format {
            Format::Wasm => cmd.args(["-flavor", "wasm", "--stats", "--no-entry", "--export=entry"]),
            Format::MachO(arch) => cmd
                .args(["-flavor", "darwin", "--no-fork", "--stats", "-dylib", "-arch", arch])
                .args(["-platform_version", "macos", "11", "11", "-install_name", "/fuzz"]),
        };
        let output = format!("{}/{}", if cached { "out" } else { "scratch" }, self.setup.image());
        cmd.args(&self.setup.link).arg("-o").arg(output);
        cmd.args(self.stems.iter().map(|stem| self.setup.object(stem)));
        cmd
    }

    fn output(&self, cached: bool) -> PathBuf {
        self.c.dir.join(if cached { "out" } else { "scratch" }).join(self.setup.image())
    }

    /// Link both ways: the cached link's route, its time, and whether its
    /// image is byte-identical to the scratch link's.
    fn link(&self) -> Result<(&'static str, Duration, bool)> {
        let started = Instant::now();
        let cached = run(&mut self.link_command(true), 60)?;
        let elapsed = started.elapsed();
        let scratch = run(&mut self.link_command(false), 60)?;
        let log = String::from_utf8_lossy(&cached.stderr);
        match (cached.status.success(), scratch.status.success()) {
            (true, true) => {}
            (false, true) => return Err(finding(format!("only the scratch link succeeded:\n{log}"))),
            (true, false) => {
                return Err(finding(format!(
                    "only the cached link succeeded:\n{}",
                    String::from_utf8_lossy(&scratch.stderr)
                )));
            }
            (false, false) => bail!("neither link succeeded:\n{log}"),
        }
        let identical = fs::read(self.output(true))? == fs::read(self.output(false))?;
        Ok((route(self.setup.format, &log), elapsed, identical))
    }

    /// Run both images: they must compute the same `entry()`.
    fn behave(&self) -> Result<()> {
        let (cached, scratch) = (self.output(true), self.output(false));
        match self.setup.format {
            Format::Wasm => {
                let script = "for (const path of process.argv.slice(1)) { let r; try { \
                    const m = new WebAssembly.Module(require('fs').readFileSync(path)); \
                    r = String(new WebAssembly.Instance(m, {}).exports.entry() >>> 0); \
                    } catch (e) { r = 'error: ' + e.message; } console.log(r); }";
                let out = checked(Command::new("node").args(["-e", script]).arg(&cached).arg(&scratch), 60, false)?;
                let text = String::from_utf8_lossy(&out.stdout);
                let lines: Vec<_> = text.lines().collect();
                if lines.get(1).is_none_or(|line| line.starts_with("error")) {
                    bail!("the scratch image does not run: {text}");
                }
                ensure_candidate(lines[0] == lines[1], format!("cached entry() {} != scratch {}", lines[0], lines[1]))
            }
            Format::MachO(arch) => {
                let results = |a: &PathBuf, b: &PathBuf| -> Result<serde_json::Value> {
                    let mut cmd = Command::new("uv");
                    cmd.args(["run", "-q", "--managed-python", "--python", "3.13", "--no-project"])
                        .args(["--with", "unicorn==2.1.4", "python"])
                        .arg(root().join("scripts/fallback_emulation.py"))
                        .args(["macho", arch])
                        .arg(self.nm.context("no llvm-nm")?)
                        .arg(a)
                        .arg(b);
                    Ok(serde_json::from_slice(&checked(&mut cmd, 120, false)?.stdout)?)
                };
                let pair = results(&cached, &scratch)?;
                if let Some(error) = pair.get("error") {
                    // The pair stops at the first fault: is it the scratch image's?
                    if results(&scratch, &scratch)?.get("error").is_some() {
                        bail!("the scratch image does not run: {error}");
                    }
                    return Err(finding(format!("the cached image does not run: {error}")));
                }
                let [a, b] = [0, 1].map(|i| pair["results"][i].clone());
                ensure_candidate(a == b, format!("cached entry() {a} != scratch {b}"))
            }
        }
    }
}

/// The cached link's route, and whether that route keeps the bytes a full
/// link of the same objects writes.
fn route(format: Format, log: &str) -> &'static str {
    if log.contains("null-link") {
        "null"
    } else if log.contains("replace-link") {
        "replace"
    } else if log.contains("patch-plain:") && !log.contains("patch-place") {
        "plain"
    } else if log.contains("patch-link") {
        if format == Format::Wasm { "patch" } else { "place" }
    } else {
        "full"
    }
}

fn byte_preserving(route: &str) -> bool {
    matches!(route, "null" | "plain" | "patch")
}

fn case(c: &Case, rng: &mut Rng, tools: &Tools) -> Result<()> {
    let format = rng.choice(&tools.formats);
    let setup = Setup::new(format, rng);
    let mut session = Session { c, setup, nm: tools.nm.as_ref(), compiled: HashMap::new(), stems: Vec::new() };
    let mut tally = Tally::new();
    let count = |tally: &mut Tally, key: &str| *tally.entry(key.to_owned()).or_default() += 1;
    count(&mut tally, &format.name());
    for dir in ["out", "scratch"] {
        fs::create_dir(c.dir.join(dir))?;
    }
    let mut program = Program::generate(rng);
    session.compile(&program)?;

    let (_, mut last, mut identical) = session.link()?;
    if !identical && session.setup.runnable {
        session.behave()?;
    }
    let first = fs::read(session.output(true))?;
    let (route, _, _) = session.link()?;
    ensure_candidate(first == fs::read(session.output(true))?, format!("unchanged relink ({route}) changed bytes"))?;

    let mut edits = Vec::new();
    for _ in 0..rng.int(5, 12) {
        let mut batch = vec![program.edit(rng)];
        if rng.chance(0.35) {
            batch.push(program.edit(rng));
        }
        for &edit in &batch {
            count(&mut tally, &format!("edit_{edit}"));
        }
        edits.extend(batch.iter().copied());
        if batch.iter().all(|&edit| edit == "skip") {
            continue;
        }
        session.compile(&program)?;
        if rng.chance(0.2) {
            let before = fs::read(session.output(true)).ok();
            let killed = interrupt(&mut session.link_command(true), last.mul_f64(rng.random()))?;
            count(&mut tally, if killed { "interrupted" } else { "uninterrupted" });
            // The attempt may have changed the output: its scratch identity is unknown.
            identical &= fs::read(session.output(true)).ok() == before;
        }
        let previous = fs::read(session.output(true)).unwrap_or_default();
        let (route, elapsed, now) = session.link().with_context(|| format!("relink after {batch:?}"))?;
        last = elapsed;
        count(&mut tally, route);
        if route == "null" && !previous.is_empty() {
            ensure_candidate(
                previous == fs::read(session.output(true))?,
                format!("null link after {batch:?} changed bytes"),
            )?;
        }
        if byte_preserving(route) && identical {
            ensure_candidate(now, format!("{route} link after {batch:?} differs from scratch"))?;
        }
        identical = now;
        if !identical && session.setup.runnable {
            count(&mut tally, "emulated");
            session.behave().with_context(|| format!("{route} link after {batch:?}"))?;
        }
    }
    let setup = &session.setup;
    let manifest = json!({
        "format": format.name(), "cflags": setup.cflags, "link": setup.link, "units": setup.units,
        "edits": edits, "coverage": tally,
    });
    c.write("manifest.json", serde_json::to_vec_pretty(&manifest)?)?;
    Ok(())
}

fn main() {
    let tools = Tools::probe();
    if tools.formats.is_empty() {
        nothing_checked("needs clang with node for Wasm, or uv and llvm-nm for Mach-O");
    }
    semantic_native("incremental-foreign", &["clang"], |c, rng| case(c, rng, &tools));
}

#[test]
fn routes_that_keep_scratch_bytes() {
    let wasm = |log| route(Format::Wasm, log);
    let macho = |log| route(Format::MachO("arm64"), log);
    assert_eq!(wasm("bald: patch-link: 1 ms"), "patch");
    assert_eq!(wasm("bald: replace-link: 1 ms\nbald: patch-link: 1 ms"), "replace");
    assert_eq!(macho("bald: patch-plain: 1 ms\nbald: patch-link: 1 ms"), "plain");
    assert_eq!(macho("bald: patch-place: 1 ms\nbald: patch-link: 1 ms"), "place");
    assert_eq!(macho("bald: null-link: 1 ms"), "null");
    assert!(["null", "plain", "patch"].into_iter().all(byte_preserving));
    assert!(!["replace", "place", "full"].into_iter().any(byte_preserving));
}

#[test]
fn edits_keep_programs_well_formed() {
    // Long seeded histories never leave a dangling reference: every name a
    // unit uses is one some unit defines.
    let mut rng = Rng::new(7);
    for _ in 0..50 {
        let mut program = Program::generate(&mut rng);
        for _ in 0..60 {
            program.edit(&mut rng);
            assert!(program.well_formed(), "{program:?}");
        }
    }
}

#[test]
fn edited_sources_compile() {
    if which("clang").is_none() {
        eprintln!("skipping: needs clang");
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let mut rng = Rng::new(11);
    for _ in 0..10 {
        let mut program = Program::generate(&mut rng);
        for _ in 0..10 {
            program.edit(&mut rng);
            let sources = (0..program.units()).map(|i| program.source(i)).chain([program.entry_source()]);
            for source in sources {
                fs::write(dir.path().join("u.c"), &source).unwrap();
                let mut cmd = Command::new("clang");
                cmd.current_dir(dir.path()).args(["-fsyntax-only", "-Werror", "u.c"]);
                assert!(run(&mut cmd, 60).unwrap().status.success(), "{source}");
            }
        }
    }
}
