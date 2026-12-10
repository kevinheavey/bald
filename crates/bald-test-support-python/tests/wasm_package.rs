#![cfg(any(target_os = "linux", target_os = "macos", windows))]

use std::ffi::{OsStr, OsString};
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

use bald_sha256::sha256;
use bald_test_support_drivers::output_with_timeout;
use serde_json::{Value, json};

const BACKEND: &str = "lib/bald/wasm-lto";
const SOURCE: &str = "int helper(int x) { return x*2; } int unused(void) { return 99; }";
const CALLER: &str = "extern int helper(int); int result(void) { return helper(21); }";
const CHECK: &str = r#"
const fs = require('fs');
const e = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(process.argv[1]))).exports;
if (e.result() !== 42) process.exit(1);
"#;
const PREVIOUS: &[u8] = b"previous output";

fn run(command: &mut Command) -> Output {
    let (output, timed_out) = output_with_timeout(command, Duration::from_secs(120));
    assert!(!timed_out, "{command:?} timed out");
    output
}

fn checked(command: &mut Command) -> Output {
    let output = run(command);
    assert!(output.status.success(), "{command:?}: {}\n{}", output.status, String::from_utf8_lossy(&output.stderr));
    output
}

fn bin(name: &str) -> String {
    format!("{name}{}", std::env::consts::EXE_SUFFIX)
}

fn workspace() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn tool(var: &str, fallback: &str) -> PathBuf {
    let name = std::env::var_os(var).unwrap_or_else(|| fallback.into());
    let path = Path::new(&name);
    if path.components().count() > 1 {
        return std::path::absolute(path).unwrap();
    }
    std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default())
        .flat_map(|directory| {
            let mut suffixed = OsString::from(&name);
            suffixed.push(std::env::consts::EXE_SUFFIX);
            [directory.join(&name), directory.join(suffixed)]
        })
        .find(|file| file.is_file())
        .and_then(|path| std::path::absolute(path).ok())
        .unwrap_or_else(|| panic!("could not locate {name:?} (set {var})"))
}

fn flag(prefix: &str, path: &Path) -> OsString {
    let mut option = OsString::from(prefix);
    option.push(path);
    option
}

fn copy_tree(from: &Path, to: &Path) {
    fs::create_dir(to).unwrap();
    for next in fs::read_dir(from).unwrap() {
        let next = next.unwrap();
        let target = to.join(next.file_name());
        if next.path().is_dir() {
            copy_tree(&next.path(), &target);
        } else {
            fs::copy(next.path(), target).unwrap();
        }
    }
}

fn load(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn save(path: &Path, json: &Value) {
    fs::write(path, json.to_string()).unwrap();
}

struct Package {
    root: tempfile::TempDir,
    relocated: PathBuf,
    backend: PathBuf,
    manifest: PathBuf,
    definition: Value,
    helper: PathBuf,
    library: PathBuf,
    clang: PathBuf,
    node: PathBuf,
    empty: PathBuf,
    memory64: bool,
}

impl Package {
    fn install(source: &Path) -> Self {
        let metadata = load(&source.join("package.json"));
        for (name, digest) in metadata["sha256"].as_object().unwrap() {
            let actual: String =
                sha256(&fs::read(source.join(name)).unwrap()).iter().map(|byte| format!("{byte:02x}")).collect();
            assert_eq!(digest, &actual, "{name}");
        }
        let root = tempfile::Builder::new().prefix("bald-package-test-").tempdir().unwrap();
        let original = root.path().join("original");
        let relocated = root.path().join("relocated toolchain");
        copy_tree(source, &original);
        fs::rename(original, &relocated).unwrap();
        let backend = relocated.join(BACKEND);
        let manifest = backend.join("backend.json");
        let definition = load(&manifest);
        let helper = backend.join(definition["helper"].as_str().unwrap());
        let library = backend.join(definition["library"].as_str().unwrap());
        let empty = root.path().join("empty-path");
        fs::create_dir(&empty).unwrap();
        let clang = tool("CLANG", "clang");
        let node = tool("NODE", "node");
        let options = checked(Command::new(&node).arg("--v8-options"));
        let memory64 = String::from_utf8_lossy(&options.stdout).contains("--experimental-wasm-memory64");
        Self { root, relocated, backend, manifest, definition, helper, library, clang, node, empty, memory64 }
    }

    fn file(&self, name: &str) -> PathBuf {
        self.root.path().join(name)
    }

    fn compile(&self, width: &str, mode: &str) -> (PathBuf, PathBuf) {
        let code = self.file("source.c");
        let object = self.file("ir.o");
        let native = self.file("native.o");
        let target = format!("--target={width}");
        fs::write(&code, SOURCE).unwrap();
        checked(
            Command::new(&self.clang)
                .arg(&target)
                .args(["-O2", "-c"])
                .arg(format!("-flto={mode}"))
                .arg(&code)
                .arg("-o")
                .arg(&object),
        );
        fs::write(&code, CALLER).unwrap();
        checked(Command::new(&self.clang).arg(target).arg("-c").arg(code).arg("-o").arg(&native));
        (object, native)
    }

    fn isolated(&self, program: impl AsRef<OsStr>) -> Command {
        let mut command = Command::new(program);
        for key in [
            "LD_LIBRARY_PATH",
            "LD_PRELOAD",
            "DYLD_LIBRARY_PATH",
            "DYLD_FALLBACK_LIBRARY_PATH",
            "DYLD_INSERT_LIBRARIES",
            "BALD_LTO_ADAPTER",
        ] {
            command.env_remove(key);
        }
        command.env("PATH", &self.empty);
        command
    }

    fn link(&self, name: &str, wide: bool) -> Command {
        let mut command = self.isolated(self.relocated.join("bin").join(bin(name)));
        if name == "bald" {
            command.args(["-flavor", "wasm"]);
        }
        if wide {
            command.arg("-mwasm64");
        }
        command
    }

    fn result(&self, wide: bool, path: &Path) {
        let mut command = Command::new(&self.node);
        if wide && self.memory64 {
            command.arg("--experimental-wasm-memory64");
        }
        checked(command.args(["-e", CHECK]).arg(path));
    }

    fn assert_trace(&self, trace: &str) {
        if cfg!(any(target_os = "linux", target_os = "macos")) {
            let libraries: Vec<_> = trace
                .lines()
                .filter(|line| {
                    (!cfg!(target_os = "linux") || line.contains("calling init:"))
                        && (line.contains("/libLLVM") || line.contains("/libLTO"))
                })
                .collect();
            assert!(!libraries.is_empty(), "loader trace did not show the LTO backend\n{trace}");
            for library in libraries {
                assert!(library.contains(self.relocated.to_str().unwrap()), "external LLVM library: {library}");
            }
        }
    }

    fn exercise(&self, wide: bool, ir: &Path, native: &Path) {
        for linker in ["bald-wasm", "bald"] {
            for controls in [
                vec![],
                ["--lto-CGO3", "--lto-partitions=2", "--save-temps"].map(OsString::from).to_vec(),
                vec![flag("--lto-backend=", &self.backend)],
            ] {
                let image = self.file("result.wasm");
                let mut command = self.link(linker, wide);
                command
                    .args(["--no-entry", "--export=result"])
                    .arg(ir)
                    .arg(native)
                    .args(controls)
                    .arg("-o")
                    .arg(&image);
                if cfg!(target_os = "linux") {
                    command.env("LD_DEBUG", "libs");
                } else if cfg!(target_os = "macos") {
                    command.env("DYLD_PRINT_LIBRARIES", "1");
                }
                let output = checked(&mut command);
                self.assert_trace(&String::from_utf8_lossy(&output.stderr));
                self.result(wide, &image);
            }
        }

        let partial = self.file("partial.o");
        let image = self.file("partial.wasm");
        checked(self.link("bald-wasm", wide).args(["-r", "--lto-CGO2"]).arg(ir).arg(native).arg("-o").arg(&partial));
        let saved = self.helper.with_extension("saved");
        fs::rename(&self.helper, &saved).unwrap();
        let mut command = self.link("bald-wasm", wide);
        let result = run(command.args(["--no-entry", "--export=result"]).arg(partial).arg("-o").arg(&image));
        fs::rename(saved, &self.helper).unwrap();
        assert!(result.status.success(), "{command:?}: {}", String::from_utf8_lossy(&result.stderr));
        self.result(wide, &image);
    }

    fn fail(&self, ir: &Path, options: &[OsString], diagnostic: Option<&str>) {
        let image = self.file("protected.wasm");
        fs::write(&image, PREVIOUS).unwrap();
        let output = run(self.link("bald-wasm", true).arg("--no-entry").args(options).arg(ir).arg("-o").arg(&image));
        let text = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{options:?} were accepted");
        if let Some(diagnostic) = diagnostic {
            assert!(text.contains(diagnostic), "{options:?}: expected {diagnostic:?}\n{text}");
        }
        assert_eq!(fs::read(image).unwrap(), PREVIOUS);
    }

    fn invalid_backends(&self, ir: &Path) {
        let disabled = self.library.with_extension("disabled");
        fs::rename(&self.library, &disabled).unwrap();
        self.fail(ir, &[], None);
        fs::rename(disabled, &self.library).unwrap();

        let helper = fs::read(&self.helper).unwrap();
        fs::OpenOptions::new().append(true).open(&self.helper).unwrap().write_all(b"changed").unwrap();
        self.fail(ir, &[], Some("SHA256 mismatch"));
        fs::write(&self.helper, helper).unwrap();

        let mut missing_hash = self.definition.clone();
        missing_hash.as_object_mut().unwrap().remove("helper_sha256");
        save(&self.manifest, &missing_hash);
        self.fail(ir, &[], Some("missing or invalid adapter SHA256"));

        for (key, value, message) in [
            ("llvm_major", json!(99), "expects LLVM 99"),
            ("helper", json!("missing-helper"), "helper not found"),
            ("library", json!("../outside.so"), "relative path"),
            ("helper_sha256", json!("0".repeat(64)), "SHA256 mismatch"),
            ("helper_sha256", json!("invalid"), "invalid adapter SHA256"),
            ("helper_sha256", json!(42), "invalid adapter SHA256"),
        ] {
            let mut definition = self.definition.clone();
            definition[key] = value;
            save(&self.manifest, &definition);
            self.fail(ir, &[], Some(message));
        }
        save(&self.manifest, &self.definition);
    }

    fn explicit_selection(&self, ir: &Path, native: &Path) {
        let standalone = self.file(&bin("standalone"));
        fs::copy(self.relocated.join("bin").join(bin("bald-wasm")), &standalone).unwrap();
        let explicit = self.file("explicit.wasm");
        checked(
            self.isolated(standalone)
                .args(["-mwasm64", "--no-entry", "--export=result"])
                .arg(flag("--lto-backend=", &self.backend))
                .arg(ir)
                .arg(native)
                .arg("-o")
                .arg(&explicit),
        );
        self.result(true, &explicit);

        let mut broken = self.definition.clone();
        broken["helper"] = json!("missing-helper");
        save(&self.manifest, &broken);
        let overridden = self.file("override.wasm");
        checked(
            self.link("bald-wasm", true)
                .args(["--no-entry", "--export=result"])
                .arg(flag("--lto-library=", &self.library))
                .arg(flag("--lto-adapter=", &self.helper))
                .arg(ir)
                .arg(native)
                .arg("-o")
                .arg(&overridden),
        );
        save(&self.manifest, &self.definition);
        self.result(true, &overridden);

        for (option, file) in [
            ("--lto-library=", "missing.so"),
            ("--lto-adapter=", "missing-worker"),
            ("--lto-backend=", "missing-backend"),
        ] {
            self.fail(ir, &[flag(option, &self.file(file))], None);
        }
        self.fail(
            ir,
            &[flag("--lto-backend=", &self.backend), flag("--lto-adapter=", &self.helper)],
            Some("cannot be combined"),
        );
    }

    fn compiler_driver(&self) {
        let source = self.file("driver.c");
        fs::write(&source, "int result(void) { return 42; }").unwrap();
        let image = self.file("driver.wasm");
        let output = checked(
            self.isolated(&self.clang)
                .args(["--target=wasm32", "-nostdlib", "-flto=thin"])
                .arg(flag("-fuse-ld=", &self.relocated.join("bin").join(bin("wasm-ld"))))
                .args(["-Werror=unused-command-line-argument", "-Wl,--no-entry,--export=result,--lto-CGO3,--verbose"])
                .arg(source)
                .arg("-o")
                .arg(&image),
        );
        let text = String::from_utf8_lossy(&output.stderr);
        assert!(text.contains("bald-wasm: using LTO backend"), "{text}");
        self.result(false, &image);
    }

    fn refuses_overwrite(&self) {
        let manifest = self.relocated.join("package.json");
        let before = fs::read(&manifest).unwrap();
        let output = run(bald_test_support_python::command()
            .arg(workspace().join("scripts/package-wasm-toolchain.py"))
            .arg("--output")
            .arg(&self.relocated));
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success() && stderr.contains("must not exist"), "{stderr}");
        assert_eq!(fs::read(manifest).unwrap(), before);
    }
}

#[test]
#[ignore = "requires a native Wasm package, matching Clang, Node, and managed Python"]
fn packaged_llvm_relocates_and_uses_strict_backend_selection() {
    let package = PathBuf::from(std::env::var_os("BALD_TEST_WASM_PACKAGE").expect("set BALD_TEST_WASM_PACKAGE"));
    let package = if package.is_absolute() { package } else { workspace().join(package) };
    let package = Package::install(&package);
    for (wide, width) in [(false, "wasm32"), (true, "wasm64")] {
        for mode in ["full", "thin"] {
            let (ir, native) = package.compile(width, mode);
            package.exercise(wide, &ir, &native);
        }
    }
    let (ir, native) = package.compile("wasm64", "thin");
    package.invalid_backends(&ir);
    package.explicit_selection(&ir, &native);
    package.compiler_driver();
    package.refuses_overwrite();
}
