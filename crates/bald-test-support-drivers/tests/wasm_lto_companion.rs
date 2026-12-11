#![cfg(target_os = "linux")]

use std::ffi::OsString;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

use bald_test_support_drivers::output_with_timeout;

const RETURN_42: &str = "int result(void) { return 42; }\n";
const RUN_MODULE: &str = r#"
const fs = require('fs');
const bytes = fs.readFileSync(process.argv[1]);
if (!WebAssembly.validate(bytes)) throw Error('invalid module');
const module = new WebAssembly.Module(bytes);
console.log(new WebAssembly.Instance(module, {}).exports.result());
"#;

fn run(command: &mut Command) -> Output {
    let (result, timeout) =
        output_with_timeout(command.env("LLVM_DISABLE_SYMBOLIZATION", "1"), Duration::from_secs(120));
    assert!(
        !timeout && result.status.success(),
        "{command:?}: timed out={timeout}, status={}\n{}\n{}",
        result.status,
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
    result
}

struct Fixture {
    work: tempfile::TempDir,
    binary: PathBuf,
    companion: PathBuf,
    proxy: PathBuf,
    clang: OsString,
    node: OsString,
    extra_args: Vec<String>,
}

impl Fixture {
    fn new() -> Option<Self> {
        let binary = PathBuf::from(std::env::var_os("BALD_TEST_WASM_BINARY").expect("set BALD_TEST_WASM_BINARY"));
        let binary = binary.canonicalize().expect("locate bald-wasm");
        let clang = std::env::var_os("CLANG").unwrap_or_else(|| "clang".into());
        let node = std::env::var_os("NODE").unwrap_or_else(|| "node".into());
        for tool in [binary.as_os_str(), &clang, &node] {
            run(Command::new(tool).arg("--version"));
        }
        let companion = binary.with_file_name("bald-wasm-lto");
        if !companion.is_file() {
            eprintln!("skipping: requires the Linux LTO companion");
            return None;
        }
        let extra_args =
            shlex::split(&std::env::var("BALD_WASM_ARGS").unwrap_or_default()).expect("parse BALD_WASM_ARGS");
        let work = tempfile::tempdir().unwrap();
        let install = work.path().join("toolchain with spaces");
        fs::create_dir(&install).unwrap();
        let installed = install.join("bald-wasm");
        fs::copy(&binary, &installed).unwrap();
        let proxy = install.join("bald-wasm-lto");
        Some(Self { work, binary: installed, companion, proxy, clang, node, extra_args })
    }

    fn object(&self, name: &str, source: &str, flags: &[&str]) -> PathBuf {
        let source_path = self.work.path().join(format!("{name}.c"));
        let object = source_path.with_extension("o");
        fs::write(&source_path, source).unwrap();
        run(Command::new(&self.clang)
            .args(["--target=wasm32-unknown-unknown", "-O1", "-ffunction-sections", "-fdata-sections", "-c"])
            .arg(source_path)
            .arg("-o")
            .arg(&object)
            .args(flags));
        object
    }

    fn link(&self) -> Command {
        let mut command = Command::new(&self.binary);
        command.args(&self.extra_args).env("XDG_CACHE_HOME", self.work.path().join("cache"));
        command
    }

    fn proxy(&self, script: &str) {
        fs::write(&self.proxy, script).unwrap();
        fs::set_permissions(&self.proxy, fs::Permissions::from_mode(0o755)).unwrap();
    }

    fn check_result(&self, image: &Path) {
        let output = run(Command::new(&self.node).args(["-e", RUN_MODULE]).arg(image));
        assert_eq!(String::from_utf8(output.stdout).unwrap().trim(), "42", "{}", image.display());
    }
}

#[test]
#[ignore = "requires prebuilt standalone Wasm LTO binaries, Clang, and Node"]
fn response_arguments_survive_handoff_to_the_companion() {
    let Some(fixture) = Fixture::new() else { return };
    let object = fixture.object("handoff", RETURN_42, &["-flto=thin"]);
    let padding = fixture.object("handoff_padding", "const char padding[300000] = {1};", &[]);
    let image = fixture.work.path().join("handoff.wasm");
    let response = fixture.work.path().join("large response.rsp");
    // The full command is larger than Linux's exec argument limit. The proxy
    // removes the response file so the companion has to use expanded arguments.
    let mut arguments = fixture.extra_args.clone();
    arguments.extend(["--no-entry".into(), "--export=result".into()]);
    arguments.extend((0..100_000).map(|i| format!("--export-if-defined=unused_{i}")));
    arguments.extend([
        object.to_str().unwrap().into(),
        padding.to_str().unwrap().into(),
        "-o".into(),
        image.to_str().unwrap().into(),
    ]);
    let contents = arguments.iter().map(|arg| shlex::try_quote(arg).unwrap()).collect::<Vec<_>>().join("\n");
    fs::write(&response, contents).unwrap();
    fixture.proxy("#!/bin/sh\nset -e\n/bin/rm -- \"$TEST_RESPONSE\"\nexec \"$TEST_COMPANION\" \"$@\"\n");
    run(fixture
        .link()
        .env("TEST_RESPONSE", &response)
        .env("TEST_COMPANION", &fixture.companion)
        .arg(format!("@{}", response.display())));
    assert!(!response.exists(), "the companion proxy was never invoked");
    fixture.check_result(&image);
}

#[test]
#[ignore = "requires prebuilt standalone Wasm LTO binaries, Clang, and Node"]
fn small_lto_links_do_not_start_the_optional_companion() {
    let Some(fixture) = Fixture::new() else { return };
    fixture.proxy("#!/bin/sh\nexit 99\n");
    for mode in ["full", "thin"] {
        let object = fixture.object(mode, RETURN_42, &[&format!("-flto={mode}")]);
        let image = fixture.work.path().join(format!("{mode}.wasm"));
        run(fixture.link().args(["--no-entry", "--export=result"]).arg(object).arg("-o").arg(&image));
        fixture.check_result(&image);
    }
}
