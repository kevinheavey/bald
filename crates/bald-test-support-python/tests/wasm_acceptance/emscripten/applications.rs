use std::collections::BTreeMap;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use bald_test_support_lld::{Flavor, reference_lld_path};
use serde_json::{Value, json};

use super::super::{absolute, canonical_linkers, checked, digest, directory, logged, required_path, save, workspace};
use super::{MEMORY64, Sdk};

const APPS: &[&str] = &["zlib", "lua", "json"];
const MODES: &[&str] = &["native", "debug", "unoptimized", "full", "thin"];
const LUA_EXCEPTION_LINK_FLAGS: &str =
    "-Wl,-mllvm,-wasm-enable-sjlj,-mllvm,-wasm-use-legacy-eh=false,-mllvm,-exception-model=wasm";

fn select(variable: &str, choices: &[&str]) -> Vec<String> {
    let fallback = choices.join(",");
    let supplied = std::env::var(variable).unwrap_or(fallback);
    let selected: Vec<_> = supplied.split(',').map(str::to_owned).collect();
    let mut seen = std::collections::BTreeSet::new();
    for name in &selected {
        assert!(choices.contains(&name.as_str()), "{variable}: invalid value {name:?}");
        assert!(seen.insert(name), "{variable}: duplicate value {name:?}");
    }
    selected
}

fn optional_path(variable: &str) -> Option<PathBuf> {
    std::env::var_os(variable).map(absolute)
}

fn option_path(prefix: &str, path: &Path) -> OsString {
    let mut option = OsString::from(prefix);
    option.push(path);
    option
}

fn lto(mode: &str) -> bool {
    matches!(mode, "full" | "thin")
}

fn pin_string<'a>(pin: &'a Value, name: &str) -> &'a str {
    pin[name].as_str().unwrap_or_else(|| panic!("missing {name} in source pin {pin}"))
}

fn download(sources: &Path, name: &str, pin: &Value) -> PathBuf {
    let filename = if name == "json" { "json.hpp".to_owned() } else { format!("{name}.tar.gz") };
    let path = sources.join(filename);
    let expected = pin_string(pin, "sha256");
    if !path.exists() {
        let partial = tempfile::NamedTempFile::new_in(sources).unwrap();
        for (index, url) in [pin["url"].as_str(), pin["mirror"].as_str()].into_iter().flatten().enumerate() {
            let log = sources.join(format!("{name}-download-{index}.log"));
            let output = logged(
                Command::new("curl")
                    .args(["--fail", "--silent", "--show-error", "--location", "--retry", "2"])
                    .arg("--output")
                    .arg(partial.path())
                    .arg(url),
                &log,
                None,
            );
            if output.status.success() {
                assert_eq!(digest(partial.path()), expected, "{name}: source checksum mismatch");
                partial.persist(&path).unwrap();
                return path;
            }
        }
        panic!("{name}: could not download the pinned source, see {}", sources.display());
    }
    assert_eq!(digest(&path), expected, "{name}: source checksum mismatch");
    path
}

fn unpack(sources: &Path, package: &Path, name: &str) {
    checked(
        bald_test_support_python::command()
            .args(["-c", "import sys, tarfile; tarfile.open(sys.argv[1]).extractall(sys.argv[2], filter='data')"])
            .arg(package)
            .arg(sources),
        &sources.join(format!("{name}-extract.log")),
    );
}

struct Sources {
    root: PathBuf,
    files: Vec<PathBuf>,
    fixture: PathBuf,
}

impl Sources {
    fn prepare(directory: &Path, fixtures: &Path, app: &str, pin: &Value) -> Self {
        let archive = download(directory, app, pin);
        let fixture = fixtures.join(if app == "json" { "json.cpp".into() } else { format!("{app}.c") });
        if app == "json" {
            return Self { root: directory.to_path_buf(), files: Vec::new(), fixture };
        }
        unpack(directory, &archive, app);
        let mut root = directory.join(format!("{app}-{}", pin_string(pin, "version")));
        if app == "lua" {
            root.push("src");
        }
        let mut files: Vec<_> = fs::read_dir(&root)
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|path| {
                path.extension() == Some(OsStr::new("c"))
                    && !matches!(
                        path.file_name().and_then(OsStr::to_str),
                        Some("lua.c" | "luac.c" | "example.c" | "minigzip.c")
                    )
            })
            .collect();
        files.sort();
        Self { root, files, fixture }
    }
}

struct Wasi {
    sdk: Option<PathBuf>,
    sysroot: PathBuf,
    resource: Option<PathBuf>,
    backend: Option<PathBuf>,
    reference: PathBuf,
    wasmtime: PathBuf,
}

impl Wasi {
    fn configured() -> Option<Self> {
        let sdk = optional_path("BALD_TEST_WASI_SDK");
        let sysroot = sdk
            .as_ref()
            .map(|path| path.join("share/wasi-sysroot"))
            .or_else(|| optional_path("BALD_TEST_WASI_SYSROOT"))?;
        let reference = sdk
            .as_ref()
            .map(|path| path.join("bin/wasm-ld"))
            .or_else(|| optional_path("BALD_TEST_WASM_REFERENCE"))
            .unwrap_or_else(|| reference_lld_path(Flavor::WasmLd));
        let resource = if sdk.is_some() { None } else { Some(required_path("BALD_TEST_WASI_RESOURCE_DIR")) };
        Some(Self {
            sdk,
            sysroot,
            resource,
            backend: optional_path("BALD_TEST_WASM_BACKEND"),
            reference,
            wasmtime: required_path("BALD_TEST_WASMTIME"),
        })
    }

    fn compiler(&self) -> PathBuf {
        self.sdk.as_ref().map_or_else(|| PathBuf::from("/usr/bin/clang-18"), |sdk| sdk.join("bin/clang"))
    }

    fn ar(&self) -> PathBuf {
        self.sdk.as_ref().map_or_else(|| PathBuf::from("/usr/bin/llvm-ar-18"), |sdk| sdk.join("bin/llvm-ar"))
    }

    fn supports(&self, app: &str) -> bool {
        app == "zlib" || (app == "lua" && self.sdk.is_some())
    }

    fn compile_flags(&self, app: &str, fixtures: &Path, flags: &mut Vec<OsString>) {
        flags.push(if self.sdk.is_some() { "--target=wasm32-wasip1".into() } else { "--target=wasm32-wasi".into() });
        flags.push(option_path("--sysroot=", &self.sysroot));
        if let Some(resource) = &self.resource {
            flags.push(option_path("-resource-dir=", resource));
            flags.extend(["-isystem", "/usr/lib/llvm-18/lib/clang/18/include"].map(OsString::from));
        }
        if app == "lua" {
            flags.extend(
                ["-D_POSIX_C_SOURCE=200809L", "-D_WASI_EMULATED_SIGNAL", "-D_WASI_EMULATED_PROCESS_CLOCKS", "-include"]
                    .map(OsString::from),
            );
            flags.push(fixtures.join("lua-wasi-config.h").into_os_string());
            flags.extend(["-mllvm", "-wasm-enable-sjlj", "-mllvm", "-wasm-use-legacy-eh=false"].map(OsString::from));
        }
    }

    fn link_flags(&self, app: &str, mode: &str, candidate: bool, linker: &Path, flags: &mut Vec<OsString>) {
        flags.push(option_path("-fuse-ld=", linker));
        flags.push("-Wl,-z,stack-size=1048576".into());
        if candidate && self.sdk.is_none() {
            flags.push("-Wl,--lto-library=/usr/lib/llvm-18/lib/libLTO.so".into());
        }
        if app == "lua" {
            flags.extend(["-lsetjmp", "-lwasi-emulated-signal", "-lwasi-emulated-process-clocks"].map(OsString::from));
            if lto(mode) {
                flags.push(LUA_EXCEPTION_LINK_FLAGS.into());
            }
        }
        if candidate && self.sdk.is_some() && lto(mode) {
            flags.push(option_path("-Wl,--lto-backend=", self.backend.as_ref().unwrap()));
            flags.push("-Wl,--verbose".into());
        }
    }
}

struct Matrix {
    sdk: Sdk,
    root: PathBuf,
    fixtures: PathBuf,
    wasi: Option<Wasi>,
    node: OsString,
    lua_tests: bool,
}

impl Matrix {
    fn command(&self, work: &Path, program: impl AsRef<OsStr>) -> Command {
        let mut command = self.sdk.command(work, program);
        for key in ["EM_LLVM_ROOT", "BALD_LTO_ADAPTER", "BALD_REAL_LINKER"] {
            command.env_remove(key);
        }
        command
    }

    fn wasi_runner(&self) -> PathBuf {
        let file = self.root.join("wasi.js");
        let preopens = if self.lua_tests { "{'.':process.cwd(),'/dev':'/dev'}" } else { "{'.':process.cwd()}" };
        fs::write(&file, format!(
            "const fs=require('fs');const {{WASI}}=require('wasi');const w=new WASI({{version:'preview1',args:[],env:{{}},preopens:{preopens},returnOnExit:true}});const m=new WebAssembly.Module(fs.readFileSync(process.argv[2]));process.exitCode=w.start(new WebAssembly.Instance(m,{{wasi_snapshot_preview1:w.wasiImport}}));\n"
        )).unwrap();
        file
    }

    fn version(&self, program: impl AsRef<OsStr>, name: &str) -> String {
        checked(self.command(&self.root, program).arg("--version"), &self.root.join(format!("{name}-version.log")))
            .trim()
            .to_owned()
    }
}

struct Cell<'a> {
    matrix: &'a Matrix,
    source: &'a Sources,
    app: &'a str,
    mode: &'a str,
    width: &'a str,
    wasi: Option<&'a Wasi>,
    name: String,
    work: PathBuf,
}

impl<'a> Cell<'a> {
    fn new(
        matrix: &'a Matrix,
        source: &'a Sources,
        app: &'a str,
        mode: &'a str,
        width: &'a str,
        wasi: Option<&'a Wasi>,
    ) -> Self {
        let runtime = if wasi.is_some() { "wasi" } else { "emscripten" };
        let suffix = if matrix.lua_tests { "-upstream" } else { "" };
        let name = format!("{runtime}-{app}-{width}-{mode}{suffix}");
        let work = matrix.root.join(&name);
        fs::create_dir_all(&work).unwrap();
        Self { matrix, source, app, mode, width, wasi, name, work }
    }

    fn compile_flags(&self) -> Vec<OsString> {
        let mut flags = vec![
            if self.mode == "unoptimized" { "-O0".into() } else { "-O2".into() },
            option_path("-I", &self.source.root),
        ];
        if self.app == "zlib" {
            flags.push("-DZ_HAVE_UNISTD_H".into());
        }
        if matches!(self.mode, "debug" | "unoptimized") {
            flags.push("-g".into());
        }
        if lto(self.mode) {
            flags.push(format!("-flto={}", self.mode).into());
        }
        if let Some(wasi) = self.wasi {
            wasi.compile_flags(self.app, &self.matrix.fixtures, &mut flags);
        } else {
            if self.width == "64" {
                flags.push(MEMORY64.into());
            }
            if self.app == "json" {
                flags.extend(["-std=c++17", "-fwasm-exceptions"].map(OsString::from));
            }
        }
        flags
    }

    fn compiler(&self) -> PathBuf {
        self.wasi.map_or_else(|| self.matrix.sdk.tool(if self.app == "json" { "em++" } else { "emcc" }), Wasi::compiler)
    }

    fn fixture(&self) -> PathBuf {
        if self.matrix.lua_tests {
            self.matrix.fixtures.join("lua-upstream.c")
        } else if self.wasi.is_some() && self.app == "lua" {
            self.matrix.fixtures.join("lua-wasi.c")
        } else {
            self.source.fixture.clone()
        }
    }

    fn compile_objects(&self, compiler: &Path, flags: &[OsString], stamp: &Value) -> Vec<PathBuf> {
        let stamp_path = self.work.join("build.json");
        let fixture = self.fixture();
        let sources: Vec<_> = self.source.files.iter().chain([&fixture]).collect();
        let objects: Vec<_> = (0..sources.len()).map(|i| self.work.join(format!("{i}.o"))).collect();
        let existing = fs::read(&stamp_path).ok().and_then(|bytes| serde_json::from_slice::<Value>(&bytes).ok());
        if existing.as_ref() != Some(stamp) || !objects.iter().all(|object| object.is_file()) {
            if stamp_path.exists() {
                fs::remove_file(&stamp_path).unwrap();
            }
            // Keep two independent compiler jobs in flight, as in the original matrix.
            for chunk in (0..sources.len()).step_by(2) {
                std::thread::scope(|scope| {
                    for index in chunk..(chunk + 2).min(sources.len()) {
                        let source = sources[index];
                        let object = &objects[index];
                        scope.spawn(move || {
                            checked(
                                self.matrix
                                    .command(&self.work, compiler)
                                    .args(flags)
                                    .arg("-c")
                                    .arg(source)
                                    .arg("-o")
                                    .arg(object),
                                &self.work.join(format!("compile-{index}.log")),
                            );
                        });
                    }
                });
            }
            save(&stamp_path, stamp);
        }

        let archive = self.work.join("application.a");
        if archive.exists() {
            fs::remove_file(&archive).unwrap();
        }
        if objects.len() == 1 {
            return objects;
        }
        let ar = self.wasi.map_or_else(|| self.matrix.sdk.llvm.join("llvm-ar"), Wasi::ar);
        checked(
            self.matrix.command(&self.work, ar).arg("rcs").arg(&archive).args(&objects[..objects.len() - 1]),
            &self.work.join("archive.log"),
        );
        vec![objects.last().unwrap().clone(), archive]
    }

    fn prepare(&self, pin: &Value, version: &Value) -> PreparedCell {
        let compiler = self.compiler();
        let flags = self.compile_flags();
        let fixture = self.fixture();
        let mut paths = vec![&self.source.fixture];
        let wasi_config = self.matrix.fixtures.join("lua-wasi-config.h");
        if fixture != self.source.fixture {
            paths.extend([&fixture, &wasi_config]);
        }
        let hashes: BTreeMap<_, _> =
            paths.into_iter().map(|path| (path.file_name().unwrap().to_str().unwrap(), digest(path))).collect();
        let flags_in_report: Vec<_> = flags.iter().map(|flag| flag.to_string_lossy()).collect();
        let stamp = json!({
            "flags": flags_in_report, "compiler": compiler, "version": version,
            "source": pin["sha256"], "fixtures": hashes,
        });
        let inputs = self.compile_objects(&compiler, &flags, &stamp);
        PreparedCell { compiler, flags, inputs, stamp }
    }

    fn link(&self, prepared: &PreparedCell, variant: &Variant<'_>) -> PathBuf {
        let output = self.work.join(format!("{}.{}", variant.label, if self.wasi.is_some() { "wasm" } else { "js" }));
        let log = self.work.join(format!("{}-link.log", variant.label));
        let mut flags = vec![OsString::from("-Wl,--threads=2")];
        if lto(self.mode) {
            flags.push("-Wl,--thinlto-jobs=2".into());
        }
        let partial_driver = workspace().join("scripts/wasm-partial-driver.py");
        let linker = if variant.partial { Some(partial_driver.as_path()) } else { variant.linker };

        let mut link = self.matrix.command(&self.work, &prepared.compiler);
        let mut overlay = None;
        if let Some(wasi) = self.wasi {
            wasi.link_flags(self.app, self.mode, linker.is_some(), linker.unwrap_or(&wasi.reference), &mut flags);
        } else {
            flags.extend(["-sENVIRONMENT=node", "-sEXIT_RUNTIME=1", "-sSTACK_SIZE=1048576"].map(OsString::from));
            if let Some(linker) = linker {
                // SDK LLD defaults to stack-last and only Bald accepts this spelling.
                flags.push("-Wl,--no-stack-first".into());
                let tools = tempfile::Builder::new().prefix("llvm-").tempdir_in(&self.work).unwrap();
                self.matrix.sdk.overlay(tools.path(), linker);
                link.env("EM_LLVM_ROOT", tools.path());
                overlay = Some(tools);
            }
        }
        if variant.partial {
            link.env("BALD_REAL_LINKER", variant.linker.unwrap());
        }
        checked(link.args(&prepared.flags).args(&prepared.inputs).args(&flags).arg("-o").arg(&output), &log);
        drop(overlay);
        if linker.is_some() && lto(self.mode) && self.wasi.is_some_and(|wasi| wasi.sdk.is_some()) {
            assert!(fs::read_to_string(&log).unwrap().contains("bald-wasm: using LTO backend"), "{}", log.display());
        }
        output
    }

    fn runtimes(&self, output: &Path, variant: &Variant<'_>, wasi_runner: &Path) -> (&'static [&'static str], String) {
        let mut work = self.work.clone();
        let expected = if self.matrix.lua_tests {
            work.push(format!("{}-tests", variant.label));
            if work.exists() {
                fs::remove_dir_all(&work).unwrap();
            }
            checked(
                Command::new("cp").arg("-R").arg(self.matrix.root.join("sources/lua-5.5.1-tests")).arg(&work),
                &self.work.join(format!("{}-copy-tests.log", variant.label)),
            );
            "lua-upstream=ok".to_owned()
        } else {
            format!("{}=ok", self.app)
        };
        let mut node = self.matrix.command(&work, &self.matrix.node);
        if self.wasi.is_some() {
            node.arg(wasi_runner);
        }
        let run = |command: &mut Command, engine: &str| {
            let log = self.work.join(format!("{}-{engine}.log", variant.label));
            let observed = checked(command.arg(output), &log);
            if self.matrix.lua_tests {
                assert!(
                    observed.contains("final OK !!!") && observed.trim().ends_with(&expected),
                    "upstream Lua suite did not complete, see {}",
                    log.display(),
                );
            } else {
                assert_eq!(observed.trim(), expected, "see {}", log.display());
            }
        };
        run(&mut node, "runtime");
        if let Some(wasi) = self.wasi {
            let mut wasmtime = self.matrix.command(&work, &wasi.wasmtime);
            wasmtime.args(["run", "-W", "exceptions=y", "--dir=."]);
            if self.matrix.lua_tests {
                wasmtime.arg("--dir=/dev");
            }
            run(&mut wasmtime, "wasmtime");
            (&["Node", "Wasmtime"], expected)
        } else {
            (&["Node"], expected)
        }
    }

    fn run(&self, pin: &Value, variants: &[Variant<'_>], wasi_runner: &Path, report: &mut Value) {
        let version = if self.wasi.is_some() { &report["wasi_compiler"] } else { &report["sdk"] };
        let prepared = self.prepare(pin, version);
        for variant in variants {
            let output = self.link(&prepared, variant);
            let (engines, result) = self.runtimes(&output, variant, wasi_runner);
            let wasm = output.with_extension("wasm");
            report["runs"].as_array_mut().unwrap().push(json!({
                "case": self.name, "linker": variant.name, "partial": variant.partial,
                "result": result, "engines": engines, "compile_flags": prepared.stamp["flags"],
                "fixture_sha256": prepared.stamp["fixtures"], "wasm_sha256": digest(&wasm),
                "wasm_bytes": fs::metadata(wasm).unwrap().len(),
            }));
            save(&self.matrix.root.join("acceptance.json"), report);
            eprintln!("PASS: {} {} {}", self.name, variant.label, engines.join(","));
        }
    }
}

struct PreparedCell {
    compiler: PathBuf,
    flags: Vec<OsString>,
    inputs: Vec<PathBuf>,
    stamp: Value,
}

struct Variant<'a> {
    name: String,
    label: String,
    linker: Option<&'a Path>,
    partial: bool,
}

fn variants(linkers: &[PathBuf]) -> Vec<Variant<'_>> {
    let mut variants = vec![Variant { name: "lld".into(), label: "lld-direct".into(), linker: None, partial: false }];
    for (i, linker) in linkers.iter().enumerate() {
        let name = format!("{i}-{}", linker.file_name().unwrap().to_string_lossy());
        for (partial, route) in [(false, "direct"), (true, "partial")] {
            variants.push(Variant {
                label: format!("{name}-{route}"),
                name: name.clone(),
                linker: Some(linker),
                partial,
            });
        }
    }
    variants
}

fn backend_identity(backend: &Path) -> Value {
    let manifest = if backend.is_file() { backend.to_path_buf() } else { backend.join("backend.json") };
    let identity: Value = serde_json::from_slice(&fs::read(&manifest).unwrap()).unwrap();
    let root = manifest.parent().unwrap();
    json!({
        "path": manifest, "manifest": identity,
        "sha256": {"library": digest(&root.join(pin_string(&identity, "library"))),
                   "helper": digest(&root.join(pin_string(&identity, "helper")))},
    })
}

#[test]
#[ignore = "requires a pinned Emscripten SDK and Bald linkers, plus Wasmtime for WASI"]
fn pinned_application_matrix() {
    let sdk = Sdk::from_environment();
    let root = directory("BALD_WASM_APPLICATIONS_DIRECTORY", "bald-wasm-applications-");
    let fixtures = workspace().join("scripts/fixtures/wasm-compat");
    let node = sdk.node();
    let matrix = Matrix {
        sdk,
        root,
        fixtures,
        wasi: Wasi::configured(),
        node,
        lua_tests: std::env::var_os("BALD_WASM_APPLICATIONS_LUA_TESTS").is_some(),
    };
    let wasi_only = std::env::var_os("BALD_WASM_APPLICATIONS_WASI_ONLY").is_some();
    let apps = select("BALD_WASM_APPLICATIONS_CASES", APPS);
    let modes = select("BALD_WASM_APPLICATIONS_MODES", MODES);
    let widths = if wasi_only && std::env::var_os("BALD_WASM_APPLICATIONS_WIDTHS").is_none() {
        vec!["32".to_owned()]
    } else {
        select("BALD_WASM_APPLICATIONS_WIDTHS", &["32", "64"])
    };
    if wasi_only {
        assert_eq!(widths, ["32"], "WASI SDK 33 has no wasm64 sysroot");
        let wasi = matrix.wasi.as_ref().expect("WASI-only needs BALD_TEST_WASI_SDK or BALD_TEST_WASI_SYSROOT");
        assert!(apps.iter().all(|app| wasi.supports(app)), "WASI-only supports zlib, plus Lua with BALD_TEST_WASI_SDK");
    }
    if matrix.lua_tests {
        assert!(
            wasi_only && apps == ["lua"] && matrix.wasi.as_ref().unwrap().sdk.is_some(),
            "upstream Lua tests require WASI-only, BALD_TEST_WASI_SDK, and a single Lua application selection"
        );
    }
    if let Some(wasi) = &matrix.wasi
        && wasi.sdk.is_some()
        && modes.iter().any(|mode| lto(mode))
    {
        assert!(wasi.backend.is_some(), "WASI SDK LTO requires BALD_TEST_WASM_BACKEND");
    }

    let sources = matrix.root.join("sources");
    fs::create_dir_all(&sources).unwrap();
    let pins: Value =
        serde_json::from_slice(&fs::read(matrix.fixtures.join("application-sources.json")).unwrap()).unwrap();
    let linkers = canonical_linkers();
    let variants = variants(&linkers);
    let linker_pins: BTreeMap<_, _> = variants
        .iter()
        .filter(|variant| !variant.partial)
        .filter_map(|variant| {
            variant.linker.map(|linker| (&variant.name, json!({"path": linker, "sha256": digest(linker)})))
        })
        .collect();
    let cells = if wasi_only { 0 } else { apps.len() * widths.len() }
        + apps.iter().filter(|app| matrix.wasi.as_ref().is_some_and(|wasi| wasi.supports(app))).count();
    let expected_runs = cells * modes.len() * variants.len();
    assert!(expected_runs > 0);
    let mut report = json!({
        "status": "running", "sdk": matrix.version(matrix.sdk.tool("emcc"), "sdk"),
        "node": matrix.version(&matrix.node, "node"),
        "linkers": linker_pins, "sources": {}, "runs": [], "expected_runs": expected_runs,
    });
    save(&matrix.root.join("acceptance.json"), &report);
    let wasi_runner = matrix.wasi_runner();
    if let Some(wasi) = &matrix.wasi {
        report["wasi_compiler"] = json!(matrix.version(wasi.compiler(), "wasi"));
        report["wasmtime"] = json!(matrix.version(&wasi.wasmtime, "wasmtime"));
        if wasi.sdk.is_none() {
            let version = matrix.version(&wasi.reference, "reference-wasm-ld");
            report["reference_wasm_ld"] = json!({"path": wasi.reference, "version": version.lines().next().unwrap()});
        }
        if let Some(backend) = &wasi.backend {
            report["wasi_lto_backend"] = backend_identity(backend);
        }
    }
    if matrix.lua_tests {
        let pin = &pins["lua_tests"];
        let archive = download(&sources, "lua-tests", pin);
        unpack(&sources, &archive, "lua-tests");
        report["lua_tests"] = json!({
            "url": pin["url"], "sha256": pin["sha256"], "controls": {"_port": true, "_soft": true, "T": false},
        });
    }
    eprintln!("Wasm application matrix output: {}", matrix.root.display());

    for app in &apps {
        let pin = &pins[app];
        let source = Sources::prepare(&sources, &matrix.fixtures, app, pin);
        report["sources"][app] = json!({
            "version": pin["version"], "url": pin["url"], "sha256": pin["sha256"], "fixture_sha256": digest(&source.fixture),
        });
        if !wasi_only {
            for width in &widths {
                for mode in &modes {
                    Cell::new(&matrix, &source, app, mode, width, None).run(pin, &variants, &wasi_runner, &mut report);
                }
            }
        }
        if let Some(wasi) = matrix.wasi.as_ref().filter(|wasi| wasi.supports(app)) {
            for mode in &modes {
                Cell::new(&matrix, &source, app, mode, "32", Some(wasi)).run(pin, &variants, &wasi_runner, &mut report);
            }
        }
    }
    assert_eq!(report["runs"].as_array().unwrap().len(), expected_runs);
    report["status"] = json!("passed");
    save(&matrix.root.join("acceptance.json"), &report);
}
