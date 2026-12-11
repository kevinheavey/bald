#![cfg(target_os = "linux")]

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::{CString, OsStr};
use std::fs;
use std::io::{Seek, Write};
use std::os::unix::fs::{PermissionsExt, symlink};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

use bald_test_support_drivers::output_with_timeout;
use serde_json::{Value, json};

mod wasm_package_common;

use wasm_package_common::{
    BACKEND, CALLER, CHECK, PREVIOUS, SOURCE, bin, checked, checked_manifest, digest, find_tool, load, tool,
};

const LINKERS: [&str; 2] = ["bald-wasm", "bald"];
const RESULT: &str = "/work/result.wasm";

fn host_tool(name: &str) -> PathBuf {
    find_tool(OsStr::new(name)).unwrap_or_else(|| panic!("requires {name} on the host"))
}

fn dependencies(ldd: &Path, file: &Path) -> BTreeMap<String, PathBuf> {
    let output = checked(Command::new(ldd).arg(file).env("LC_ALL", "C"));
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(!text.contains("not found"), "unresolved dependency in {file:?}:\n{text}");
    text.lines()
        .filter_map(|line| {
            let (name, rest) = line.trim_start().split_once(" => ")?;
            let (path, _) = rest.rsplit_once(" (")?;
            Path::new(path).is_absolute().then(|| (name.to_owned(), PathBuf::from(path)))
        })
        .collect()
}

fn packaged_llvm(name: &str) -> bool {
    name.starts_with("libLLVM") || name.starts_with("libLTO")
}

fn selected_runtime(directory: Option<&Path>, name: &str, fallback: PathBuf) -> PathBuf {
    let Some(directory) = directory else { return fallback };
    let path = directory.join(name);
    let resolved = path.canonicalize().unwrap_or_else(|error| panic!("{path:?}: {error}"));
    assert!(resolved.starts_with(directory) && resolved.is_file(), "missing or external runtime library: {name}");
    resolved
}

fn copy_package(source: &Path, destination: &Path) {
    fs::create_dir_all(destination).unwrap();
    for entry in fs::read_dir(source).unwrap() {
        let entry = entry.unwrap();
        let target = destination.join(entry.file_name());
        let kind = entry.file_type().unwrap();
        if kind.is_symlink() {
            symlink(fs::read_link(entry.path()).unwrap(), target).unwrap();
        } else if kind.is_dir() {
            copy_package(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), target).unwrap();
        }
    }
}

fn add_devices(root: &Path) {
    for (name, minor) in [("null", 3), ("zero", 5), ("random", 8), ("urandom", 9)] {
        let path = root.join("dev").join(name);
        let name = CString::new(path.as_os_str().as_encoded_bytes()).unwrap();
        // SAFETY: name is NUL terminated and valid for the duration of the call.
        let result = unsafe { libc::mknod(name.as_ptr(), libc::S_IFCHR | 0o666, libc::makedev(1, minor)) };
        assert_eq!(result, 0, "{path:?}: {}", std::io::Error::last_os_error());
    }
}

struct IsolatedRoot {
    root: PathBuf,
    unshare: PathBuf,
    chroot: PathBuf,
    clang: PathBuf,
    node: PathBuf,
    node_memory64_flag: bool,
    checks: Vec<Value>,
}

impl IsolatedRoot {
    fn path(&self, path: &str) -> PathBuf {
        self.root.join(path.strip_prefix('/').unwrap())
    }

    fn link(&mut self, linker: &str, inputs: &[String], flags: &[&str], output: &str, success: bool) -> String {
        let mount = format!("--mount-proc={}", self.root.join("proc").display());
        let mut command = Command::new(&self.unshare);
        command
            .args(["--mount", "--pid", "--fork", &mount])
            .arg(&self.chroot)
            .arg(&self.root)
            .arg(format!("/opt/bald/bin/{linker}"));
        if linker == "bald" {
            command.args(["-flavor", "wasm"]);
        }
        command.args(flags).args(inputs).args(["-o", output]).env_clear().envs([
            ("PATH", "/empty"),
            ("BALD_THREADS", "2"),
            ("LC_ALL", "C"),
            ("TMPDIR", "/tmp"),
        ]);
        let (Output { status, stderr, .. }, timed_out) = output_with_timeout(&mut command, Duration::from_secs(60));
        let stderr = String::from_utf8_lossy(&stderr);
        assert!(!timed_out, "{command:?} timed out");
        assert_eq!(status.success(), success, "{command:?}: {status}\n{stderr}");
        if success {
            self.checks.push(json!({"linker": linker, "inputs": inputs, "flags": flags}));
        }
        stderr.into_owned()
    }

    fn execute(&self, wide: bool) {
        let mut command = Command::new(&self.node);
        if wide && self.node_memory64_flag {
            command.arg("--experimental-wasm-memory64");
        }
        checked(command.args(["-e", CHECK]).arg(self.path(RESULT)));
    }

    fn compile(&self, wide: bool, output: &str, source: &str, lto: Option<&str>) {
        let mut input = tempfile::tempfile().unwrap();
        input.write_all(source.as_bytes()).unwrap();
        input.rewind().unwrap();
        let mut command = Command::new(&self.clang);
        command
            .arg(if wide { "--target=wasm64" } else { "--target=wasm32" })
            .args(["-O2", "-x", "c", "-c", "-"])
            .stdin(input);
        if let Some(mode) = lto {
            command.arg(format!("-flto={mode}"));
        }
        checked(command.arg("-o").arg(self.path(output)));
    }
}

fn width_name(wide: bool) -> &'static str {
    if wide { "True" } else { "False" }
}

fn base_flags(wide: bool) -> Vec<&'static str> {
    let mut flags = Vec::new();
    if wide {
        flags.push("-mwasm64");
    }
    flags.extend(["--no-entry", "--export=result"]);
    flags
}

fn partial(linker: &str, mode: &str, wide: bool) -> String {
    format!("/work/partial-{linker}-{mode}-{}.o", width_name(wide))
}

fn objects(mode: &str, wide: bool) -> [String; 2] {
    ["helper", "caller"].map(|name| format!("/work/{name}-{mode}-{}.o", width_name(wide)))
}

fn native(wide: bool) -> String {
    format!("/work/native-{}.o", width_name(wide))
}

fn has_cached_object(path: &Path) -> bool {
    fs::read_dir(path).is_ok_and(|entries| {
        entries.map(Result::unwrap).any(|entry| {
            entry.file_name().as_encoded_bytes().starts_with(b"llvmcache-")
                || (entry.file_type().unwrap().is_dir() && has_cached_object(&entry.path()))
        })
    })
}

fn check_lto(root: &mut IsolatedRoot) {
    for wide in [false, true] {
        root.compile(wide, &native(wide), "int result(void){return 42;}", None);
        let base = base_flags(wide);
        for mode in ["full", "thin"] {
            let inputs = objects(mode, wide);
            root.compile(wide, &inputs[0], SOURCE, Some(mode));
            root.compile(wide, &inputs[1], CALLER, None);
            for linker in LINKERS {
                for controls in [
                    &[][..],
                    &["--lto-CGO3", "--lto-partitions=2", "--save-temps"],
                    &["--lto-backend=/opt/bald/lib/bald/wasm-lto"],
                ] {
                    let flags = [base.as_slice(), controls].concat();
                    root.link(linker, &inputs, &flags, RESULT, true);
                    root.execute(wide);
                }
                if mode == "thin" {
                    let flags = [
                        base.as_slice(),
                        &[
                            "--thinlto-cache-dir=/work/cache",
                            "--thinlto-cache-policy=prune_interval=0s:cache_size_files=8",
                            "--thinlto-emit-index-files",
                            "--thinlto-emit-imports-files",
                        ],
                    ]
                    .concat();
                    for _ in 0..2 {
                        root.link(linker, &inputs, &flags, RESULT, true);
                        root.execute(wide);
                        assert!(has_cached_object(&root.path("/work/cache")), "ThinLTO cache stayed empty");
                    }
                    for suffix in [".thinlto.bc", ".imports"] {
                        assert!(root.path(&format!("{}{suffix}", inputs[0])).is_file());
                    }
                }
                let mut flags = vec!["-r", "--lto-CGO2"];
                if wide {
                    flags.insert(0, "-mwasm64");
                }
                root.link(linker, &inputs, &flags, &partial(linker, mode, wide), true);
            }
        }
    }
}

fn check_removed_backend(root: &mut IsolatedRoot, backend: &Path, build: &Path) -> bool {
    let inputs = objects("thin", true);
    let mut removed = Vec::new();
    for entry in fs::read_dir(backend).unwrap().map(Result::unwrap) {
        if entry.file_name().as_encoded_bytes().starts_with(b"libLLVM") {
            let saved = build.join(entry.file_name());
            fs::rename(entry.path(), &saved).unwrap();
            removed.push((entry.path(), saved));
        }
    }
    if !removed.is_empty() {
        for linker in LINKERS {
            let output = "/work/missing-runtime.wasm";
            fs::write(root.path(output), PREVIOUS).unwrap();
            let stderr = root.link(linker, &inputs, &base_flags(true), output, false);
            assert!(stderr.contains("libLLVM"), "{stderr}");
            assert_eq!(fs::read(root.path(output)).unwrap(), PREVIOUS);
        }
        for (path, saved) in &removed {
            fs::rename(saved, path).unwrap();
        }
    }

    fs::remove_dir_all(backend).unwrap();
    for linker in LINKERS {
        for wide in [false, true] {
            let flags = base_flags(wide);
            root.link(linker, &[native(wide)], &flags, RESULT, true);
            root.execute(wide);
            for mode in ["full", "thin"] {
                root.link(linker, &[partial(linker, mode, wide)], &flags, RESULT, true);
                root.execute(wide);
            }
        }
        let output = "/work/protected.wasm";
        fs::write(root.path(output), PREVIOUS).unwrap();
        let stderr = root.link(linker, &inputs, &base_flags(true), output, false);
        assert!(stderr.contains("bitcode") && stderr.contains("libLTO"), "{stderr}");
        assert_eq!(fs::read(root.path(output)).unwrap(), PREVIOUS);
    }
    !removed.is_empty()
}

#[test]
#[ignore = "requires Linux root, a packaged Wasm toolchain, patchelf, Clang, and Node"]
fn packaged_llvm_runs_without_a_host_installation() {
    // SAFETY: geteuid takes no arguments and has no preconditions.
    assert_eq!(unsafe { libc::geteuid() }, 0, "requires root for the isolated filesystem");
    let package = PathBuf::from(std::env::var_os("BALD_TEST_WASM_PACKAGE").expect("set BALD_TEST_WASM_PACKAGE"))
        .canonicalize()
        .unwrap();
    let metadata = checked_manifest(&package);
    let backend = package.join(BACKEND);
    let manifest = load(&backend.join("backend.json"));
    let ldd = host_tool("ldd");
    let patchelf = host_tool("patchelf");
    let mut runtime = BTreeMap::new();
    let mut interpreters = BTreeSet::new();
    for name in ["bald", "bald-wasm", "bald-wasm-lto"] {
        let frontend = package.join("bin").join(bin(name));
        let needed = dependencies(&ldd, &frontend);
        if !needed.is_empty() {
            let output = checked(Command::new(&patchelf).arg("--print-interpreter").arg(frontend));
            interpreters.insert(String::from_utf8(output.stdout).unwrap().trim().to_owned());
        }
        runtime.extend(needed);
    }
    for key in ["helper", "library"] {
        runtime.extend(dependencies(&ldd, &backend.join(manifest[key].as_str().unwrap())));
    }
    runtime.retain(|name, _| !packaged_llvm(name));
    let declared: BTreeSet<_> =
        metadata["system_dependencies"].as_array().unwrap().iter().map(|entry| entry.as_str().unwrap()).collect();
    assert_eq!(runtime.keys().map(String::as_str).collect::<BTreeSet<_>>(), declared, "stale runtime manifest");

    let runtime_dir = std::env::var_os("BALD_TEST_WASM_RUNTIME_LIB_DIR").map(PathBuf::from);
    let directory = runtime_dir.as_ref().map(|dir| dir.canonicalize().unwrap());
    for (name, path) in &mut runtime {
        *path = selected_runtime(directory.as_deref(), name, path.clone());
    }
    let build = tempfile::Builder::new().prefix("bald-no-host-llvm-").tempdir().unwrap();
    let node = tool("NODE", "node");
    let options = checked(Command::new(&node).arg("--v8-options"));
    let mut root = IsolatedRoot {
        root: build.path().join("root"),
        unshare: host_tool("unshare"),
        chroot: host_tool("chroot"),
        clang: tool("CLANG", "clang"),
        node,
        node_memory64_flag: String::from_utf8_lossy(&options.stdout).contains("--experimental-wasm-memory64"),
        checks: Vec::new(),
    };

    let installed = root.path("/opt/bald");
    copy_package(&package, &installed);
    for name in ["/lib", "/proc", "/dev", "/tmp", "/work", "/empty"] {
        fs::create_dir_all(root.path(name)).unwrap();
    }
    fs::set_permissions(root.path("/tmp"), fs::Permissions::from_mode(0o1777)).unwrap();
    for (name, path) in &runtime {
        fs::copy(path, root.path("/lib").join(name)).unwrap();
    }
    let mut loaders = BTreeMap::new();
    for interpreter in &interpreters {
        let path = PathBuf::from(interpreter);
        let name = path.file_name().unwrap().to_str().unwrap();
        let loader = selected_runtime(directory.as_deref(), name, path.clone());
        let destination = root.path(interpreter);
        fs::create_dir_all(destination.parent().unwrap()).unwrap();
        fs::copy(&loader, destination).unwrap();
        loaders.insert(interpreter.clone(), loader);
    }
    add_devices(&root.root);
    assert!(!root.path("/usr").exists() && !root.path("/etc").exists());
    assert!(
        fs::read_dir(root.path("/lib"))
            .unwrap()
            .map(Result::unwrap)
            .all(|entry| { !packaged_llvm(entry.file_name().to_str().unwrap()) })
    );

    check_lto(&mut root);
    let missing_llvm_dso_checked = check_removed_backend(&mut root, &installed.join(BACKEND), build.path());
    let successful_links = root.checks.len();
    if let Some(report) = std::env::var_os("BALD_TEST_WASM_ISOLATION_REPORT").map(PathBuf::from) {
        let runtime_sha256: BTreeMap<_, _> =
            runtime.iter().chain(&loaders).map(|(name, path)| (name, digest(path))).collect();
        let report_data = json!({
            "llvm_version": metadata["llvm_version"],
            "host": metadata["host"],
            "runtime_library_directory": runtime_dir,
            "runtime_sha256": runtime_sha256,
            "package_manifest_sha256": digest(&package.join("package.json")),
            "isolation": "fresh root; private mount and PID namespaces; private proc; no host /usr or LLVM",
            "system_dependencies": runtime.keys().collect::<Vec<_>>(),
            "elf_interpreters": interpreters,
            "successful_links": successful_links,
            "checks": root.checks,
            "missing_llvm_dso_checked": missing_llvm_dso_checked,
            "negative_control": "both entry points reject bitcode after removing the packaged backend; previous output preserved",
        });
        if let Some(parent) = report.parent().filter(|parent| !parent.as_os_str().is_empty()) {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(&report, format!("{}\n", serde_json::to_string_pretty(&report_data).unwrap())).unwrap();
    }
    println!("{successful_links} isolated links passed; no host LLVM available; negative controls passed.");
}
