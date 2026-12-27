use std::{
    path::{Path, PathBuf},
    process::{Command, Output},
};
use tempfile::TempDir;

struct Sdk {
    dir: TempDir,
    config: PathBuf,
    helper: PathBuf,
    log: PathBuf,
}

fn rustc(source: &str, output: &Path, args: &[&str]) {
    let compiler = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let result = Command::new(compiler)
        .args(["--edition=2024", "-o"])
        .arg(output)
        .args(args)
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures").join(source))
        .output()
        .unwrap();
    assert!(result.status.success(), "{result:?}");
}

impl Sdk {
    fn new() -> Self {
        let dir = TempDir::new().unwrap();
        let root = dir.path().join("SDK with spaces");
        let bin = root.join("bin");
        std::fs::create_dir_all(&bin).unwrap();
        for name in ["lib", "include"] {
            std::fs::create_dir(root.join(name)).unwrap();
        }
        let config = bin.join(format!("llvm-config{}", std::env::consts::EXE_SUFFIX));
        rustc("sdk.rs", &config, &[]);
        std::fs::copy(&config, bin.join(format!("clang++{}", std::env::consts::EXE_SUFFIX))).unwrap();
        let helper = root.join(format!("fixture{}", std::env::consts::DLL_SUFFIX));
        let log = root.join("compiler-args");
        let sdk = Self { dir, config, helper, log };
        sdk.library(None);
        sdk
    }

    fn library(&self, variant: Option<&str>) {
        let mut flags = vec!["--crate-type=cdylib"];
        if let Some(variant) = variant {
            flags.extend(["--cfg", variant]);
        }
        rustc("helper.rs", &self.helper, &flags);
    }

    fn command(&self) -> Command {
        // The mock compiler appends: each run starts a fresh log.
        let _ = std::fs::remove_file(&self.log);
        let mut command = Command::new(env!("CARGO_BIN_EXE_bald-lto-build"));
        command
            .current_dir(self.dir.path())
            .arg("--llvm-config")
            .arg(&self.config)
            .env("BALD_MOCK_HELPER", &self.helper)
            .env("BALD_MOCK_ARGS", &self.log);
        command
    }
}

fn success(output: Output) -> String {
    assert!(output.status.success(), "{output:?}");
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn builds_versioned_and_explicit_outputs_with_quoted_sdk_paths() {
    let sdk = Sdk::new();
    let install = sdk.dir.path().join("install with spaces");
    let output = success(sdk.command().arg("--install-dir").arg(&install).output().unwrap());
    let library = install.join(format!("{}bald-lto-23{}", std::env::consts::DLL_PREFIX, std::env::consts::DLL_SUFFIX));
    assert!(library.is_file());
    assert!(output.contains("LLVM 23.1.0 shared helper"));
    assert_eq!(std::fs::read(&library).unwrap(), std::fs::read(&sdk.helper).unwrap());
    let flags = std::fs::read_to_string(&sdk.log).unwrap();
    assert!(flags.lines().any(|flag| Path::new(flag).ends_with("adapter/main.cpp")));
    assert!(flags.lines().any(|flag| Path::new(flag).ends_with("adapter/metadata.cpp")));
    // An installed tool carries its sources: none are read from the checkout.
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap();
    assert!(!flags.lines().any(|flag| flag.ends_with(".cpp") && Path::new(flag).starts_with(&checkout)), "{flags}");
    // The mock derives its SDK from current_exe, whose spelling may differ
    // from a symlinked TMPDIR or use Windows verbatim prefixes. Compare the
    // reported native paths as complete compiler arguments.
    let directory = |kind| success(Command::new(&sdk.config).arg(kind).output().unwrap()).trim().to_owned();
    let include = format!("-I{}", directory("--includedir"));
    assert!(flags.lines().any(|flag| flag == include), "{flags}");
    assert!(flags.lines().any(|flag| flag == "-std=c++17"));
    if !cfg!(windows) {
        let library = directory("--libdir");
        let search = format!("-L{library}");
        assert!(flags.lines().any(|flag| flag == search), "{flags}");
        let arguments: Vec<_> = flags.lines().collect();
        assert!(
            arguments.windows(4).any(|args| args == ["-Xlinker", "-rpath", "-Xlinker", library.as_str()]),
            "{flags}"
        );
    }

    // The verifier runs outside this process, so even Windows can replace it.
    std::fs::write(&library, b"previous helper").unwrap();
    success(sdk.command().arg("--output").arg(&library).output().unwrap());
    assert_eq!(std::fs::read(&library).unwrap(), std::fs::read(&sdk.helper).unwrap());
    success(sdk.command().arg("--output=relative-helper").output().unwrap());
    assert!(sdk.dir.path().join("relative-helper").is_file());
}

#[test]
fn failed_builds_and_verification_leave_the_installed_helper_untouched() {
    let sdk = Sdk::new();
    let installed = sdk.dir.path().join("installed-helper");
    std::fs::write(&installed, b"previous helper").unwrap();
    let modified = std::fs::metadata(&installed).unwrap().modified().unwrap();
    for (variant, expected) in [
        ("static-sdk", "use a shared LLVM SDK"),
        ("compiler-failure", "C++ compiler"),
        ("wrong_version", "does not match SDK"),
        ("missing_symbol", "helper has no bald_wasm_runtime_libcalls"),
        ("null_lookup", "missing LLVM intrinsic lookup address"),
        ("bad_lookup", "accepted an invalid name"),
        ("invalid-library", "cannot load LTO library"),
    ] {
        let mut command = sdk.command();
        command.arg("--output").arg(&installed);
        if variant == "wrong_version" {
            // An explicit host triple must still run the native version check.
            command.arg("--target").arg(target_lexicon::HOST.to_string());
        }
        match variant {
            "static-sdk" => {
                command.env("BALD_MOCK_SHARED", "static");
            }
            "compiler-failure" => {
                command.env("BALD_MOCK_CXX_FAIL", "1");
            }
            "invalid-library" => {
                std::fs::write(&sdk.helper, b"invalid library").unwrap();
            }
            variant => sdk.library(Some(variant)),
        }
        let output = command.output().unwrap();
        assert!(!output.status.success(), "{variant}: {output:?}");
        assert!(String::from_utf8_lossy(&output.stderr).contains(expected), "{variant}: {output:?}");
        assert_eq!(std::fs::read(&installed).unwrap(), b"previous helper");
        assert_eq!(std::fs::metadata(&installed).unwrap().modified().unwrap(), modified);
        assert!(
            !std::fs::read_dir(sdk.dir.path())
                .unwrap()
                .any(|entry| { entry.unwrap().file_name().to_string_lossy().starts_with(".bald-lto-build-") })
        );
    }
}

#[test]
fn rejects_conflicting_options_and_reports_missing_tools() {
    for pair in [["--output", "--bundle-dir"], ["--install-dir", "--bundle-dir"]] {
        let output =
            Command::new(env!("CARGO_BIN_EXE_bald-lto-build")).args([pair[0], "out", pair[1], "dir"]).output().unwrap();
        assert!(!output.status.success());
        assert!(String::from_utf8_lossy(&output.stderr).contains("mutually exclusive"));
    }
    let output = Command::new(env!("CARGO_BIN_EXE_bald-lto-build"))
        .args(["--output", "out", "--install-dir", "dir"])
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("mutually exclusive"));
    let output = Command::new(env!("CARGO_BIN_EXE_bald-lto-build"))
        .args(["--llvm-config", "/missing/bald-llvm-config"])
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("cannot run"));
    success(Command::new(env!("CARGO_BIN_EXE_bald-lto-build")).arg("--help").output().unwrap());
    let version = success(Command::new(env!("CARGO_BIN_EXE_bald-lto-build")).arg("--version").output().unwrap());
    assert!(version.starts_with("bald-lto-build "), "{version}");
}

#[test]
fn cargo_sdk_selection_and_diagnostics() {
    let directory = TempDir::new().unwrap();
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../Cargo.toml");
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let output = Command::new(cargo)
        .args([
            "check",
            "--quiet",
            "--message-format=json",
            "--locked",
            "--offline",
            "-p",
            "bald-lto-built",
            "--features",
            "lto",
            "--manifest-path",
        ])
        .arg(manifest)
        .arg("--target-dir")
        .arg(directory.path())
        .env("LLVM_CONFIG", directory.path().join("missing-llvm-config"))
        .output()
        .unwrap();
    assert!(!output.status.success(), "{output:?}");
    let error = String::from_utf8_lossy(&output.stderr);
    for text in ["cannot build Bald's LLVM LTO helper", "missing-llvm-config", "LLVM_CONFIG", "--no-default-features"] {
        assert!(error.contains(text), "missing {text}: {error}");
    }
    for (platform, text) in [
        ("linux", "sudo apt-get install clang llvm-dev"),
        ("macos", "brew install llvm"),
        ("windows", "pacman -S --needed"),
        ("windows", "$env:LLVM_CONFIG = 'C:/msys64/clang64/bin/llvm-config.exe'"),
    ] {
        assert_eq!(
            error.contains(text),
            std::env::consts::OS == platform,
            "unexpected guidance for {platform}: {error}"
        );
    }
    for redundant in ["C++17", "CXX to its C++ compiler", "scripts/setup-windows.ps1"] {
        assert!(!error.contains(redundant), "{error}");
    }
    // Reuse the script Cargo just built, without requiring a second Rust
    // target or an LLVM installation to exercise the cross-build branch.
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    cross_build(&output.stdout, directory.path());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn cross_build(messages: &[u8], out: &Path) {
    let script = String::from_utf8_lossy(messages)
        .lines()
        .find_map(|line| {
            let item: serde_json::Value = serde_json::from_str(line).ok()?;
            let source = Path::new(item["target"]["src_path"].as_str()?);
            source.ends_with("bald-lto-built/build.rs").then(|| PathBuf::from(item["filenames"][0].as_str().unwrap()))
        })
        .unwrap();
    let sdk = Sdk::new();
    let bin = sdk.config.parent().unwrap();
    let library = bin.parent().unwrap().join("lib/libLTO.so");
    let mut command = Command::new(script);
    command
        .env("OUT_DIR", out)
        .env("HOST", "x86_64-unknown-linux-gnu")
        .env("TARGET", "aarch64-unknown-linux-gnu")
        .env("CARGO_CFG_TARGET_OS", "linux")
        .env("CARGO_CFG_TARGET_ARCH", "aarch64")
        .env("CARGO_CFG_TARGET_ENDIAN", "little")
        .env("LLVM_CONFIG", "wrong-config")
        .env("CXX", "wrong-cxx")
        .env("LLVM_CONFIG_aarch64_unknown_linux_gnu", &sdk.config)
        .env("CXX_aarch64_unknown_linux_gnu", bin.join("clang++"))
        .env("BALD_MOCK_HOST", "aarch64-unknown-linux-gnu")
        .env("BALD_MOCK_HELPER", &sdk.helper)
        .env("BALD_MOCK_ARGS", &sdk.log);
    let reject = |command: &mut Command, what: &str| {
        let output = command.output().unwrap();
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success() && error.contains(what) && error.contains("X86_64"), "{error}");
    };
    // Change only ELF e_machine. The fixtures must never be loaded.
    let mut foreign = std::fs::read(&sdk.helper).unwrap();
    std::fs::write(&library, &foreign).unwrap();
    reject(&mut command, "target libLTO");
    foreign[18..20].copy_from_slice(&183_u16.to_le_bytes()); // EM_AARCH64
    std::fs::write(&library, &foreign).unwrap();
    reject(&mut command, "target helper");
    std::fs::write(&sdk.helper, &foreign).unwrap();
    let directives = success(command.output().unwrap());
    assert!(directives.contains("cargo:rerun-if-env-changed=LLVM_CONFIG_aarch64_unknown_linux_gnu"));
    assert!(directives.contains("cargo:rerun-if-env-changed=CXX_aarch64_unknown_linux_gnu"));
    let installed = out.join("libbald-lto-23.so");
    assert_eq!(std::fs::read(&installed).unwrap(), foreign);
    let source = std::fs::read_to_string(out.join("built.rs")).unwrap();
    assert!(source.contains(r#"const LIBRARY: &str = "";"#), "{source}");
    assert!(!std::fs::read_to_string(&sdk.log).unwrap().contains("-rpath"));

    sdk.library(Some("missing_symbol"));
    let mut broken = std::fs::read(&sdk.helper).unwrap();
    broken[18..20].copy_from_slice(&183_u16.to_le_bytes());
    std::fs::write(&sdk.helper, broken).unwrap();
    let output = command.output().unwrap();
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success() && error.contains("bald_wasm_runtime_libcalls"), "{error}");
    assert_eq!(std::fs::read(&installed).unwrap(), foreign);
}

/// `cargo check -p bald-lto-built` with only Rust, a C toolchain for build
/// scripts and `extra` on PATH (no host LLVM), in `target`.
#[cfg(unix)]
fn check_without_host_llvm(target: &Path, extra: Option<&Path>, cxx: Option<&Path>, lto: bool) -> Output {
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let sysroot = Command::new(rustc).arg("--print=sysroot").output().unwrap();
    assert!(sysroot.status.success(), "{sysroot:?}");
    let bin = PathBuf::from(String::from_utf8(sysroot.stdout).unwrap().trim()).join("bin");
    let tools = target.join("tools");
    if !tools.exists() {
        std::fs::create_dir_all(&tools).unwrap();
        let path = std::env::var_os("PATH").unwrap_or_default();
        for name in ["cc", "ld", "as"] {
            if let Some(found) = std::env::split_paths(&path).map(|dir| dir.join(name)).find(|path| path.is_file()) {
                std::os::unix::fs::symlink(found, tools.join(name)).unwrap();
            }
        }
    }
    let path = std::env::join_paths([tools, bin.clone()].into_iter().chain(extra.map(Into::into))).unwrap();
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../Cargo.toml");
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let mut command = Command::new(cargo);
    command
        .args(["check", "--locked", "--offline", "-p", "bald-lto-built", "--manifest-path"])
        .arg(manifest)
        .arg("--target-dir")
        .arg(target.join("target"))
        .env("PATH", path)
        .env("RUSTC", bin.join("rustc"))
        .env_remove("LLVM_CONFIG")
        .env_remove("CXX")
        .env("BALD_MOCK_SHARED", "static");
    if let Some(cxx) = cxx {
        command.env("CXX", cxx);
    }
    if lto {
        command.args(["--features", "lto"]);
    }
    command.output().unwrap()
}

/// The default linkers enable LTO explicitly. Disabling it must skip SDK
/// detection even with a broken compiler; enabling it must fail with advice.
#[cfg(unix)]
#[test]
fn cargo_requires_a_usable_sdk_only_when_lto_is_enabled() {
    let directory = TempDir::new().unwrap();
    if !["/opt/homebrew/opt/llvm/bin/llvm-config", "/usr/local/opt/llvm/bin/llvm-config"]
        .iter()
        .any(|path| Path::new(path).is_file())
    {
        let output = check_without_host_llvm(directory.path(), None, None, true);
        assert!(!output.status.success(), "{output:?}");
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(error.contains("error: LLVM development files were not found."), "{error}");
        assert!(error.contains("--no-default-features"), "{error}");
    }
    let missing = directory.path().join("missing-cxx");
    let output = check_without_host_llvm(directory.path(), None, Some(&missing), false);
    assert!(output.status.success(), "{output:?}");
    assert!(!String::from_utf8_lossy(&output.stderr).contains("LLVM development files were not found."));

    let sdk = Sdk::new();
    let bin = sdk.config.parent().unwrap();
    std::fs::write(
        bin.parent().unwrap().join("lib").join(format!(
            "{}LTO{}",
            std::env::consts::DLL_PREFIX,
            std::env::consts::DLL_SUFFIX
        )),
        b"",
    )
    .unwrap();
    let output = check_without_host_llvm(directory.path(), Some(bin), None, true);
    assert!(!output.status.success(), "{output:?}");
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(error.contains("use a shared LLVM SDK"), "{error}");
    assert!(error.contains("cannot build Bald's LLVM LTO helper"), "{error}");
    let output = check_without_host_llvm(directory.path(), Some(bin), Some(&missing), false);
    assert!(output.status.success(), "{output:?}");
}

#[test]
fn the_llvm_sdk_abi_selects_the_compiler_flags() {
    let sdk = Sdk::new();
    for host in ["x86_64-w64-windows-gnu", "x86_64-pc-windows-msvc"] {
        success(
            sdk.command()
                .env("BALD_MOCK_HOST", host)
                .arg("--output")
                .arg(sdk.dir.path().join("adapter"))
                .output()
                .unwrap(),
        );
        let flags = std::fs::read_to_string(&sdk.log).unwrap();
        let msvc = host.ends_with("msvc");
        assert_eq!(flags.lines().any(|flag| flag == "-fms-runtime-lib=dll"), msvc, "{flags}");
        assert_eq!(flags.contains("LLVM-23.lib"), msvc, "{flags}");
        assert_eq!(flags.lines().any(|flag| flag == "-lLLVM-23"), !msvc, "{flags}");
        assert!(!flags.lines().any(|flag| flag == "-rpath"), "{flags}");
    }
}

#[cfg(windows)]
#[test]
fn msys2_liblto_is_found_in_the_sdk_bin_directory() {
    let sdk = Sdk::new();
    let library = sdk.config.parent().unwrap().join("libLTO.dll");
    std::fs::copy(&sdk.helper, &library).unwrap();
    assert_eq!(
        bald_lto_build_lib::sdk::library(&sdk.config.clone().into_os_string()).unwrap(),
        library.canonicalize().unwrap()
    );
}

#[test]
fn validates_target_and_runtime_options_before_building() {
    for (args, expected) in [
        (vec!["--target"], "requires a value"),
        (vec!["--target=invalid-triple"], "invalid --target"),
        (vec!["--target=wasm32-unknown-unknown"], "unsupported LLVM helper target"),
        (vec!["--target=aarch64-apple-darwin", "--target=aarch64-apple-darwin"], "more than once"),
        (vec!["--runtime-image=llvm", "--bundle-dir=dir"], "requires --target"),
        (vec!["--runtime-image=llvm", "--target=aarch64-apple-darwin"], "--bundle-dir"),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_bald-lto-build")).args(args).output().unwrap();
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success() && error.contains(expected), "{error}");
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn standalone_cross_build_installs_and_bundles_only_target_libraries() {
    let sdk = Sdk::new();
    let bin = sdk.config.parent().unwrap();
    let lib = bin.parent().unwrap().join("lib");
    let config = "LLVM_CONFIG_aarch64_unknown_linux_gnu";
    let cxx = "CXX_aarch64_unknown_linux_gnu";
    let cli = || {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_bald-lto-build"));
        cmd.current_dir(sdk.dir.path())
            .arg("--target=aarch64-unknown-linux-gnu")
            .env("LLVM_CONFIG", "wrong-config")
            .env("CXX", "wrong-compiler")
            .env(config, &sdk.config)
            .env(cxx, bin.join("clang++"))
            .env("BALD_MOCK_HOST", "aarch64-unknown-linux-gnu")
            .env("BALD_MOCK_LIBNAME", "libLLVM-23.so")
            .env("BALD_MOCK_HELPER", &sdk.helper)
            .env("BALD_MOCK_ARGS", &sdk.log);
        cmd
    };
    let reject = |cmd: &mut Command, text: &str| {
        let output = cmd.output().unwrap();
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success() && error.contains(text), "{error}");
    };
    reject(cli().env_remove(config).env_remove("LLVM_CONFIG"), "--llvm-config");
    reject(cli().env_remove(cxx).env_remove("CXX"), "--cxx");

    let host = std::fs::read(&sdk.helper).unwrap();
    let mut foreign = host.clone();
    foreign[18..20].copy_from_slice(&183_u16.to_le_bytes()); // EM_AARCH64
    let library = lib.join("libLTO.so");
    std::fs::write(&library, &host).unwrap();
    reject(&mut cli(), "target libLTO");
    std::fs::write(&library, &foreign).unwrap();
    let exact = sdk.dir.path().join("exact");
    std::fs::write(&exact, "previous").unwrap();
    reject(cli().arg("--output").arg(&exact), "target helper");
    assert_eq!(std::fs::read(&exact).unwrap(), b"previous");
    std::fs::write(&sdk.helper, &foreign).unwrap();
    success(cli().arg("--output").arg(&exact).output().unwrap());
    assert_eq!(std::fs::read(&exact).unwrap(), foreign);
    success(
        cli()
            .env(config, "bad")
            .env(cxx, "bad")
            .arg("--llvm-config")
            .arg(&sdk.config)
            .arg("--cxx")
            .arg(bin.join("clang++"))
            .args(["--install-dir", "installed"])
            .output()
            .unwrap(),
    );
    assert_eq!(std::fs::read(sdk.dir.path().join("installed/libbald-lto-23.so")).unwrap(), foreign);
    assert!(!std::fs::read_to_string(&sdk.log).unwrap().contains("-rpath"));

    let catalog = sdk.dir.path().join("catalog");
    let image = lib.join("libLLVM-23.so");
    let bundle = || {
        let mut cmd = cli();
        cmd.arg("--bundle-dir").arg(&catalog);
        cmd
    };
    reject(&mut bundle(), "--runtime-image");
    std::fs::write(&image, &host).unwrap();
    reject(&mut bundle(), "target libLLVM");
    assert!(!catalog.join("helpers.json").exists());
    std::fs::write(&image, &foreign).unwrap();
    success(bundle().output().unwrap());
    success(bundle().env("BALD_MOCK_LIBNAME", "missing.so").arg("--runtime-image").arg(&image).output().unwrap());
    let manifest: serde_json::Value =
        serde_json::from_slice(&std::fs::read(catalog.join("helpers.json")).unwrap()).unwrap();
    let entries = manifest["helpers"].as_array().unwrap();
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0]["llvm_version"], "LLVM version 23.1.0");
    let path = catalog.join(entries[0]["helper"].as_str().unwrap());
    assert!(path.ends_with("libbald-lto.so"));
    assert_eq!(std::fs::read(path).unwrap(), foreign);
}
