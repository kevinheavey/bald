//! WebAssembly for the relink fuzzer: generated programs compiled for
//! wasm32 and wasm64, how to link each kind of module from them, how to run
//! one, and the Lean checkers to hold every relink against.
//!
//! Null links, in-place patches and full links must all write the scratch
//! link's bytes. A re-placing patch, which `--incremental` links take, lays the
//! changed objects out anew: from then on the module matches the scratch link in
//! what the program returns and exports. `BALD_RELINK_FUZZ_LEAN` names the
//! checkers' directory. See `scripts/README.md`.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::Command;

use bald_test_support_relink::exec::{available, checked, output};
use bald_test_support_relink::session::{Format, LinkRun, Same, Spec, bytes_equal};
use bald_test_support_relink_dialect::{self as dialect, Dialect, HIDDEN_VISIBILITIES};
use bald_test_support_verdict::Verdict;

/// What a run links: the same generated programs for each.
pub struct Variant {
    pub name: &'static str,
    compile: &'static [&'static str],
    link: &'static [&'static str],
    /// How `run.mjs` has to load the module.
    run: &'static [&'static str],
    /// Always `--incremental`, and never `--emit-relocs`, which gives up the
    /// room a re-placing patch needs.
    roomy: bool,
    /// Objects named `*.rcgu.o`, in an rlib if archived: rustc's codegen units, which may also come and go.
    units: bool,
    /// Units as rustc's mostly are: each name defined once, no constructors
    /// and only `run` exported. The rest makes most changes of size link in full.
    plain: bool,
}

pub const STATIC: Variant = Variant {
    name: "static",
    compile: &["--target=wasm32"],
    link: &["-mwasm32"],
    run: &[],
    roomy: false,
    units: false,
    plain: false,
};
pub const ROOMY: Variant = Variant { name: "roomy", roomy: true, ..STATIC };
pub const PLAIN: Variant = Variant { name: "plain", plain: true, ..ROOMY };
pub const UNITS: Variant = Variant { name: "units", units: true, ..ROOMY };
pub const RUST: Variant = Variant { name: "rust", plain: true, ..UNITS };
pub const SHARED: Variant = Variant {
    name: "shared",
    compile: &["--target=wasm32", "-fPIC"],
    link: &["-mwasm32", "--experimental-pic", "--shared"],
    ..STATIC
};
pub const PIE: Variant =
    Variant { name: "pie", link: &["-mwasm32", "--experimental-pic", "-pie", "--import-memory"], ..SHARED };
pub const THREADS: Variant = Variant {
    name: "threads",
    compile: &["--target=wasm32", "-matomics", "-mbulk-memory", "-pthread"],
    link: &["-mwasm32", "--shared-memory", "--import-memory", "--max-memory=1048576"],
    run: &["threads"],
    ..STATIC
};
pub const WIDE: Variant =
    Variant { name: "wasm64", compile: &["--target=wasm64"], link: &["-mwasm64"], run: &["wasm64"], ..STATIC };

pub struct Wasm {
    linker: PathBuf,
    dialect: Dialect,
    variant: Variant,
    /// Whether Node is there and can load this variant.
    node: bool,
    /// A directory with `WasmLinkValidMain` and `WasmLinkMeaningReplay`, to
    /// check every module the cached link leaves.
    checkers: Option<PathBuf>,
}

const FLAGS: &[&str] = &[
    "--incremental",
    "--emit-relocs",
    "--no-gc-sections",
    "--export-dynamic",
    "--export-all",
    "--strip-debug",
    "--build-id=0x1234",
    "--no-merge-data-segments",
    "--export-if-defined=fuzz_shown",
];

/// Runs a module; see the script.
const RUNNER: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/src/run.mjs");

impl Wasm {
    /// Links with `linker`, which takes `-flavor wasm`; none without the tools to
    /// compile the programs.
    pub fn new(linker: PathBuf, variant: Variant) -> Option<Self> {
        let probe = tempfile::tempdir().ok()?;
        let clang = Command::new("clang")
            .args(["--target=wasm32", "-c", "-x", "c", "-", "-o"])
            .arg(probe.path().join("probe.o"))
            .stdin(std::process::Stdio::null())
            .output()
            .is_ok_and(|o| o.status.success());
        if !clang || !available("llvm-ar") {
            eprintln!("skipping: clang without the WebAssembly backend, or no llvm-ar");
            return None;
        }
        let wide = variant.run.contains(&"wasm64");
        // Node 22 has no 64-bit tables.
        let table = "new WebAssembly.Table({initial: 1n, element: 'anyfunc', address: 'i64'})";
        let node = available("node")
            && (!wide || Command::new("node").args(["-e", table]).output().is_ok_and(|o| o.status.success()));
        let checkers = std::env::var_os("BALD_RELINK_FUZZ_LEAN").map(PathBuf::from);
        // Such links often match a scratch link in behaviour only.
        if variant.units && !node && checkers.is_none() {
            eprintln!("skipping: no Node.js to run the modules, and no Lean checkers");
            return None;
        }
        Some(Wasm {
            linker,
            dialect: Dialect {
                tls: variant.name == "threads",
                weak: !variant.plain,
                visibilities: HIDDEN_VISIBILITIES,
                opt_levels: &["-O1", "-O2", "-Os", "-g"],
                hub_tail: "__attribute__((export_name(\"run\"))) unsigned run(void) \
                           { return fuzz_check(); }\n",
                call_hook: None,
                data_hook: None,
                table: (!variant.plain).then_some("fuzz_table"),
                custom_section: None,
                imports: &["fuzz_host_a", "fuzz_host_b"],
                shapes: true,
                archives: !variant.plain,
                wasm: Some(dialect::Wasm {
                    indirect_calls: !wide,
                    globals: !variant.compile.contains(&"-fPIC"),
                    comdats: !variant.plain,
                }),
                cxx: false,
            },
            node,
            variant,
            checkers,
        })
    }

    /// What the linker is given besides the output and how to report.
    fn arguments(&self, spec: &Spec) -> Vec<OsString> {
        let mut flags = vec!["--no-entry", "--allow-undefined"];
        flags.extend(self.variant.link);
        flags.extend(spec.flags(FLAGS));
        flags.retain(|f| !self.variant.roomy || *f != "--emit-relocs");
        flags.retain(|f| !self.variant.plain || !["--export-dynamic", "--export-all"].contains(f));
        if self.variant.roomy && !flags.contains(&"--incremental") {
            flags.push("--incremental");
        }
        let files = std::iter::once(spec.hub)
            .chain(spec.objects.iter().map(PathBuf::as_path))
            .chain(spec.archive)
            .chain(spec.duplicates);
        flags.into_iter().map(OsString::from).chain(files.map(|f| f.as_os_str().to_owned())).collect()
    }

    /// Run the Lean checkers, if there are any, on the module `path` that
    /// `spec` was linked into.
    fn verify(&self, path: &Path, spec: &Spec) -> Result<(), String> {
        let Some(checkers) = &self.checkers else { return Ok(()) };
        let verdict = checked(Command::new(checkers.join("WasmLinkValidMain")).arg(path), 300)?;
        if verdict.trim() != "valid" {
            return Err(format!("the module is not valid: {verdict}"));
        }
        let mut command = Command::new(checkers.join("WasmLinkMeaningReplay"));
        let result = output(command.arg(path).args(self.arguments(spec)), 300)?;
        if !result.status.success() {
            let reason = String::from_utf8_lossy(&result.stderr).replace(&*path.to_string_lossy(), "module");
            return Err(format!("the module does not preserve its inputs: {reason}\n{command:?}"));
        }
        Ok(())
    }
}

impl Format for Wasm {
    fn name(&self) -> String {
        format!("wasm {}", self.variant.name)
    }

    fn object_suffix(&self) -> &'static str {
        if self.variant.units { "rcgu.o" } else { "o" }
    }

    fn archive_name(&self) -> &'static str {
        if self.variant.units { "libfuzz.rlib" } else { "libfuzz.a" }
    }

    fn duplicates(&self) -> Option<&'static str> {
        (!self.variant.plain).then_some(if self.variant.units { "libdup.rlib" } else { "libdup.a" })
    }

    fn dialect(&self) -> &Dialect {
        &self.dialect
    }

    fn compile(&self, source: &Path, object: &Path, flags: &[&str]) -> Result<(), String> {
        let mut command = Command::new("clang");
        command.args(["-x", "c++", "-fwasm-exceptions", "-w", "-c"]);
        command.args(self.variant.compile).args(flags);
        checked(command.arg(source).arg("-o").arg(object), 120).map(drop)
    }

    fn archive(&self, archive: &Path, members: &[PathBuf]) -> Result<(), String> {
        checked(Command::new("llvm-ar").arg("rcs").arg(archive).args(members), 60).map(drop)
    }

    fn link_flags(&self) -> &[&'static str] {
        FLAGS
    }

    fn link(&self, spec: &Spec, out: &Path, cache: bool) -> LinkRun {
        let mut command = Command::new(&self.linker);
        // Wasm caches only when incremental (the default outside these
        // tests) or with a named cache.
        if cache {
            command.env("BALD_CACHE", out.join("prog.wasm.cache"));
        } else {
            command.env("BALD_CACHE", "0");
        }
        command.args(["-flavor", "wasm", "--stats"]).args(self.arguments(spec));
        command.arg("-o").arg(out.join("prog.wasm"));
        let mut run = LinkRun::default();
        run.run(&mut command);
        run.outputs.push("prog.wasm".into());
        run
    }

    fn compare(
        &self,
        live: &Path,
        scratch: &Path,
        verdicts: &[Verdict],
        diverged: bool,
        spec: &Spec,
    ) -> Result<Same, String> {
        let bytes = bytes_equal(live, scratch);
        if bytes.is_err() && !diverged && !verdicts.contains(&Verdict::Replace) {
            return bytes.map(|()| Same::Bytes);
        }
        self.verify(live, spec)?;
        // A re-placed module must return what the scratch link's does.
        Ok(if bytes.is_ok() { Same::Bytes } else { Same::Behaviour })
    }

    fn unrun(&self) -> Option<&'static str> {
        self.checkers.is_some().then_some("the Lean checkers compare the module with its inputs")
    }

    fn run(&self, out: &Path) -> Option<Result<String, String>> {
        let run = || checked(Command::new("node").arg(RUNNER).arg(out.join("prog.wasm")).args(self.variant.run), 60);
        self.node.then(run)
    }
}
