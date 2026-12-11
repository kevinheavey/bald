use std::env;
use std::fs::{self, OpenOptions};
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use serde_json::{Value, json};

use super::fixture::{State, stable_unit};
use super::matrix::{Kind, LinkOption, Scenario, Target};
use super::{Config, HarnessResult, path, run};

const C_ENTRY: &str = "int run(int); int entry(void) { return run(4); }";
const PE_ENTRY: &str =
    "int run(int); int (*volatile audit_function)(int) = run; int entry(void) { return audit_function(4); }";
const M68K_RUNTIME: &str = "__attribute__((optnone)) unsigned __mulsi3(unsigned a,unsigned b){unsigned r=0;while(b){if(b&1)r+=a;a<<=1;b>>=1;}return r;}";
const WASM_RUNTIME: &str = "const m = new WebAssembly.Module(require('fs').readFileSync(process.argv[1]));\
    console.log(new WebAssembly.Instance(m, {}).exports.entry());";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Verdict {
    Full,
    Patch,
    Null,
    Replan,
}

impl Verdict {
    fn name(self) -> &'static str {
        match self {
            Self::Full => "full",
            Self::Patch => "patch",
            Self::Null => "null",
            Self::Replan => "replan",
        }
    }
}

struct Outcome {
    verdict: Verdict,
    replanned: bool,
    reasons: Vec<String>,
    reuse: Value,
}

impl Outcome {
    fn read(stderr: &str) -> Self {
        let replanned = stderr.contains("bald: incremental replan:");
        let marker = |word| {
            stderr
                .match_indices(word)
                .any(|(byte, _)| stderr[..byte].chars().next_back().is_none_or(|ch| !ch.is_alphanumeric() && ch != '_'))
        };
        let verdict = if marker("patch-link:") {
            Verdict::Patch
        } else if marker("null-link:") {
            Verdict::Null
        } else if replanned {
            Verdict::Replan
        } else {
            Verdict::Full
        };
        let reasons = stderr
            .lines()
            .filter(|line| {
                ["declined:", "fell back", "skipped:", "not recorded"].iter().any(|reason| line.contains(reason))
            })
            .map(str::to_owned)
            .collect();
        let reuse = stderr.lines().find_map(reuse_counts).unwrap_or(Value::Null);
        Self { verdict, replanned, reasons, reuse }
    }

    fn category(&self, scenario: &Scenario) -> &'static str {
        if self.verdict != Verdict::Full {
            return "supported";
        }
        let reasons = self.reasons.join(" ");
        let includes = |needles: &[&str]| needles.iter().any(|text| reasons.contains(text));
        if includes(&["performance policy:", "more than a patch pays for"]) {
            return "performance-policy";
        }
        for (prefix, category) in [
            ("capacity:", "capacity-limit"),
            ("capability:", "capability-limit"),
            ("proof:", "proof-limit"),
            ("state:", "state-limit"),
        ] {
            if reasons.contains(prefix) {
                return category;
            }
        }
        if includes(&[
            "no compatible cache",
            "existing output changed",
            "command line changed",
            "input manifest",
            "no incremental state",
            "no patch snapshot",
        ]) {
            return "proof-or-state-limit";
        }
        if scenario.policy_boundary {
            return "performance-boundary-probe";
        }
        if includes(&["side-output contract:", "PE side outputs changed", "map or base file", "a link map requires"]) {
            return "side-output-contract";
        }
        if includes(&["reserve", "slot", "room", "fit"]) {
            return "capacity-or-layout-limit";
        }
        "capability-or-proof-limit"
    }
}

fn reuse_counts(line: &str) -> Option<Value> {
    let (_, rest) = line.split_once("incremental replan: reused ")?;
    let (chunks, rest) = rest.split_once(" chunks (")?;
    let (bytes, rest) = rest.split_once(" bytes; ")?;
    let (relocated, rest) = rest.split_once(" relocated), rebuilt ")?;
    let rebuilt = rest.split_whitespace().next()?;
    Some(json!({
        "chunks": chunks.parse::<u64>().ok()?,
        "bytes": bytes.parse::<u64>().ok()?,
        "relocated_chunks": relocated.parse::<u64>().ok()?,
        "rebuilt_chunks": rebuilt.parse::<u64>().ok()?,
    }))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Link {
    Cached,
    Scratch,
    PolicyScratch,
}

pub(super) struct Case<'a> {
    config: &'a Config,
    target: &'a Target,
    scenario: &'a Scenario,
    directory: &'a Path,
    inputs: Vec<PathBuf>,
    units: Vec<String>,
    image: PathBuf,
    scratch: PathBuf,
    cache: PathBuf,
}

fn suffix(file: &Path, ending: &str) -> PathBuf {
    let mut value = file.as_os_str().to_owned();
    value.push(ending);
    value.into()
}

impl<'a> Case<'a> {
    pub(super) fn new(
        config: &'a Config,
        target: &'a Target,
        scenario: &'a Scenario,
        directory: &'a Path,
    ) -> HarnessResult<Self> {
        fs::create_dir_all(directory.join("scratch")).unwrap();
        let mut setup = Self {
            config,
            target,
            scenario,
            directory,
            inputs: ["a.o", "b.o", "entry.o"].map(|name| directory.join(name)).to_vec(),
            units: (0..scenario.changed_files.saturating_sub(1)).map(|index| format!("unit{index}")).collect(),
            image: directory.join("app"),
            scratch: directory.join("scratch/app"),
            cache: directory.join("cache"),
        };
        setup.compile("b", &stable_unit(scenario))?;
        if target.arch == "m68k" {
            setup.compile("runtime", M68K_RUNTIME)?;
            setup.inputs.push(directory.join("runtime.o"));
        }
        setup.compile("entry", if target.kind == Kind::Pe { PE_ENTRY } else { C_ENTRY })?;
        setup.inputs.extend(setup.units.iter().map(|name| directory.join(format!("{name}.o"))));
        setup.set_state(&State::new(None))?;
        if scenario.tail {
            setup.inputs.rotate_left(1);
        }
        Ok(setup)
    }

    fn log(&self, command: &Command, cache: Option<&Path>) {
        let args: Vec<_> = std::iter::once(command.get_program())
            .chain(command.get_args())
            .map(|value| value.to_string_lossy())
            .collect();
        let mut log = OpenOptions::new().append(true).create(true).open(self.directory.join("commands.jsonl")).unwrap();
        writeln!(log, "{}", json!({"argv": args, "BALD_CACHE": cache})).unwrap();
    }

    fn execute(&self, command: &mut Command) -> HarnessResult<String> {
        command.current_dir(self.directory);
        self.log(command, None);
        super::checked(command)
    }

    fn compile(&self, name: &str, source: &str) -> HarnessResult<()> {
        let source_file = self.directory.join(format!("{name}.c"));
        fs::write(&source_file, source).unwrap();
        let mut command = Command::new(&self.config.clang);
        command.arg(format!("--target={}", self.target.triple)).args([
            "-O1",
            "-ffreestanding",
            "-fno-stack-protector",
            "-fno-pic",
            "-fno-pie",
            "-ffunction-sections",
            "-fdata-sections",
        ]);
        if self.target.kind == Kind::MachO {
            command.args(["-fPIC", "-fvisibility=hidden"]);
        }
        if self.scenario.debug {
            command.arg("-g");
            if self.target.kind == Kind::Pe {
                command.arg("-gcodeview");
            }
        }
        self.execute(command.arg("-c").arg(source_file).arg("-o").arg(self.directory.join(format!("{name}.o"))))?;
        Ok(())
    }

    fn set_state(&mut self, state: &State) -> HarnessResult<()> {
        self.compile("a", &state.source(self.scenario))?;
        for name in &self.units {
            self.compile(name, &state.unit(name))?;
        }
        if self.scenario.archive {
            let archive = self.directory.join("liba.a");
            self.execute(Command::new(&self.config.ar).arg("rcs").arg(&archive).arg(self.directory.join("a.o")))?;
            self.inputs[0] = archive;
        }
        if self.scenario.policy_boundary && self.scenario.payload_mib != 0 {
            // Large foreground inputs omit hashes. Let their timestamps settle
            // before the unchanged control exercises the size policy.
            std::thread::sleep(Duration::from_millis(75));
        }
        Ok(())
    }

    fn command(&self, image: &Path) -> Command {
        let image = path(image);
        let option = self.scenario.option;
        let mut command = Command::new(&self.config.linker);
        if self.target.kind == Kind::Wasm {
            command.args(["-flavor", "wasm", "--stats"]);
        } else {
            if self.target.name == "elf-ppc64be" {
                // Clang emits ELFv1 for this target, which needs GNU semantics.
                command.args(["-flavor", "ld.bfd"]);
            }
            command.args(["--no-fork", "--stats"]);
        }
        match self.target.kind {
            Kind::Elf => {
                command.args(["--incremental", "-e", "entry", "-o", image]);
                if self.target.arch == "armeb" && option != LinkOption::Relocatable {
                    command.arg("--be8");
                }
            }
            Kind::MachO => {
                command.arg("--incremental");
                if option != LinkOption::Relocatable {
                    command.arg("-dylib");
                }
                command.args([
                    "-arch",
                    self.target.arch,
                    "-platform_version",
                    "macos",
                    "11.0",
                    "11.0",
                    "-o",
                    image,
                    "-install_name",
                    "/audit.dylib",
                ]);
            }
            Kind::Pe => {
                command
                    .args(["/incremental", "/entry:entry", "/subsystem:console", "/nodefaultlib"])
                    .arg(format!("/out:{image}"));
            }
            Kind::Wasm => {
                command.args(["--incremental", "--no-entry", "--export=entry", "-o", image]);
                if self.target.arch == "wasm64" {
                    command.arg("-mwasm64");
                }
            }
        }
        match (self.target.kind, option) {
            (Kind::Pe, LinkOption::Icf) => {
                command.arg("/opt:icf");
            }
            (_, LinkOption::Icf) => {
                command.arg("--icf=all");
            }
            (Kind::Elf, LinkOption::Map) => {
                command.arg(format!("-Map={image}.map"));
            }
            (Kind::MachO, LinkOption::Map) => {
                command.arg("-map").arg(format!("{image}.map"));
            }
            (Kind::Pe, LinkOption::Map) => {
                command.arg(format!("/map:{image}.map"));
            }
            (Kind::Wasm, LinkOption::Map) => {
                command.arg(format!("--Map={image}.map"));
            }
            (_, LinkOption::BuildId) => {
                command.arg("--build-id=sha1");
            }
            (_, LinkOption::Classic) => {
                command.arg("-no_fixup_chains");
            }
            (_, LinkOption::EmitRelocs) => {
                command.arg("--emit-relocs");
            }
            (_, LinkOption::Relocatable) => {
                command.arg("-r");
            }
            (_, LinkOption::Default) => {}
        }
        if self.target.kind == Kind::Pe && self.scenario.debug {
            command.arg("/debug:full").arg(format!("/pdb:{image}.pdb")).arg("/pdbaltpath:audit.pdb");
        }
        command.args(&self.inputs).current_dir(self.directory);
        command
    }

    fn link(&self, label: &str, kind: Link) -> HarnessResult<Outcome> {
        let image = if kind == Link::Cached { &self.image } else { &self.scratch };
        let mut command = self.command(image);
        for (name, _) in env::vars_os() {
            if ["BALD_", "WILD_", "RELD_"].iter().any(|prefix| name.as_encoded_bytes().starts_with(prefix.as_bytes())) {
                command.env_remove(name);
            }
        }
        let cache = match kind {
            Link::Cached => self.cache.clone(),
            Link::Scratch => "0".into(),
            Link::PolicyScratch => {
                // Seed the same adaptive policy without sharing any reuse state.
                let fresh = self.directory.join("scratch/policy-cache");
                for entry in fs::read_dir(fresh.parent().unwrap()).unwrap().map(Result::unwrap) {
                    if entry.file_name().as_encoded_bytes().starts_with(b"policy-cache") {
                        fs::remove_file(entry.path()).unwrap();
                    }
                }
                for ending in [".pe-hot", ".pe-reserve"] {
                    let source = suffix(&self.cache, ending);
                    if source.exists() {
                        fs::copy(source, suffix(&fresh, ending)).unwrap();
                    }
                }
                fresh
            }
        };
        command.env("BALD_CACHE", &cache);
        self.log(&command, Some(&cache));
        let output = run(&mut command)?;
        let stderr = String::from_utf8_lossy(&output.stderr);
        fs::write(self.directory.join(format!("{label}.stderr")), stderr.as_bytes()).unwrap();
        if !output.status.success() {
            return Err(format!("link failed: {command:?}\n{stderr}"));
        }
        Ok(Outcome::read(&stderr))
    }

    fn behavior(&self) -> HarnessResult<[Value; 2]> {
        if self.scenario.option == LinkOption::Relocatable {
            return Ok([Value::Null, Value::Null]);
        }
        if self.target.kind == Kind::Wasm {
            let value = |image: &Path| -> HarnessResult<Value> {
                let result = self.execute(Command::new(&self.config.node).args(["-e", WASM_RUNTIME]).arg(image))?;
                Ok(json!(result.trim()))
            };
            return Ok([value(&self.image)?, value(&self.scratch)?]);
        }
        self.config.emulator.compare(self.target, &self.config.nm, &self.image, &self.scratch)
    }

    fn verify(&self, label: &str, replanned: bool) -> HarnessResult<Value> {
        self.link(&format!("{label}-scratch"), Link::Scratch)?;
        let identical = fs::read(&self.image).unwrap() == fs::read(&self.scratch).unwrap();
        let mut policy_identical = identical;
        if replanned && self.target.kind == Kind::Pe && !identical {
            let outcome = self.link(&format!("{label}-policy-scratch"), Link::PolicyScratch)?;
            if outcome.verdict != Verdict::Full {
                return Err("fresh policy reference unexpectedly reused linking work".into());
            }
            policy_identical = fs::read(&self.image).unwrap() == fs::read(&self.scratch).unwrap();
        }
        if (matches!(self.target.kind, Kind::Elf | Kind::Wasm) && !identical) || (replanned && !policy_identical) {
            return Err("relink differs from scratch bytes under the same layout policy".into());
        }
        if self.scenario.option == LinkOption::Map {
            let actual = fs::read_to_string(suffix(&self.image, ".map")).unwrap();
            let expected = fs::read_to_string(suffix(&self.scratch, ".map"))
                .unwrap()
                .replace(path(&self.scratch), path(&self.image));
            if actual != expected {
                return Err("relink map differs from scratch map".into());
            }
        }
        let [actual, expected] = self.behavior()?;
        if actual != expected {
            return Err(format!("relink behavior {actual} != scratch {expected}"));
        }
        if actual.is_null() && matches!(self.target.kind, Kind::Pe | Kind::MachO) && !identical {
            return Err("different images without a behavioral oracle".into());
        }
        fs::copy(&self.image, self.directory.join(format!("{label}.image"))).unwrap();
        let validation = if actual.is_null() {
            "scratch-bytes"
        } else if identical {
            "scratch-bytes-and-execution"
        } else {
            "scratch-execution"
        };
        Ok(json!({
            "byte_identical": identical,
            "same_policy_byte_identical": policy_identical,
            "behavior": actual,
            "validation": validation,
        }))
    }

    fn row(&self, step: &str, outcome: &Outcome) -> HarnessResult<Value> {
        let verdict = outcome.verdict.name();
        let unchanged = step.ends_with("unchanged");
        if self.config.require_incremental {
            if unchanged && outcome.verdict != Verdict::Null {
                return Err(format!(
                    "unchanged link did not reuse its image: {step}: {verdict}: {:?}",
                    outcome.reasons
                ));
            }
            if !unchanged && outcome.verdict == Verdict::Full {
                return Err(format!(
                    "capability case fell back to full linking: {step}: {verdict}: {:?}",
                    outcome.reasons
                ));
            }
        }
        let objects: serde_json::Map<_, _> = fs::read_dir(self.directory)
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|path| path.extension().is_some_and(|extension| extension == "o"))
            .map(|path| {
                (path.file_name().unwrap().to_string_lossy().into_owned(), json!(path.metadata().unwrap().len()))
            })
            .collect();
        Ok(json!({
            "reuse": outcome.reuse, "target": self.target.name, "scenario": self.scenario.name,
            "step": step, "verdict": verdict, "category": outcome.category(self.scenario),
            "reasons": outcome.reasons, "evidence": self.directory, "object_sizes": objects,
        }))
    }

    pub(super) fn run(mut self) -> HarnessResult<Vec<Value>> {
        if self.link("cold", Link::Cached)?.verdict != Verdict::Full {
            return Err("cold control unexpectedly reused output".into());
        }
        let map = suffix(&self.image, ".map");
        let original_map = (self.scenario.option == LinkOption::Map).then(|| {
            let bytes = fs::read(&map).unwrap();
            fs::remove_file(&map).unwrap();
            bytes
        });
        let unchanged = self.link("unchanged", Link::Cached)?;
        if original_map.is_some_and(|expected| fs::read(&map).ok() != Some(expected)) {
            return Err("unchanged relink did not restore the map".into());
        }
        let mut rows = vec![self.row("unchanged", &unchanged)?];
        let edits = self.scenario.edits.iter().copied().map(|edit| (edit.label(), Some(edit)));
        for (index, (label, edit)) in
            edits.chain([("revert".into(), None), ("repeat".into(), self.scenario.edits.first().copied())]).enumerate()
        {
            let label = format!("{index}-{label}");
            self.set_state(&State::new(edit))?;
            fs::copy(self.directory.join("a.c"), self.directory.join(format!("{label}.c"))).unwrap();
            if self.scenario.recover_maps {
                if index.is_multiple_of(2) {
                    fs::remove_file(&map).unwrap();
                } else {
                    fs::write(&map, "externally edited map\n").unwrap();
                }
            }
            let outcome = self.link(&label, Link::Cached)?;
            let validation = self.verify(&label, outcome.replanned)?;
            let mut row = self.row(&label, &outcome)?;
            row.as_object_mut().unwrap().extend(validation.as_object().unwrap().clone());
            rows.push(row);
            let expected = self.scenario.recover_maps.then(|| {
                let bytes = fs::read(&map).unwrap();
                if index.is_multiple_of(2) {
                    fs::write(&map, "external edit before unchanged link\n").unwrap();
                } else {
                    fs::remove_file(&map).unwrap();
                }
                bytes
            });
            let label = format!("{label}-unchanged");
            let follow = self.link(&label, Link::Cached)?;
            if expected.is_some_and(|bytes| fs::read(&map).ok() != Some(bytes)) {
                return Err("unchanged relink did not restore the current map".into());
            }
            rows.push(self.row(&label, &follow)?);
        }
        Ok(rows)
    }
}
