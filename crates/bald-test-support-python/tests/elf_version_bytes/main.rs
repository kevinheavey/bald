#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use std::env;
use std::ffi::CString;
use std::fs;
use std::os::unix::ffi::OsStringExt as _;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use bald_test_support_drivers::output_with_timeout;
use bald_test_support_lld::{Flavor, reference_lld_path};

mod metadata;
mod repair_cases;
mod repairs;

const OTHER: &[u8] = b"other";
const NAMES: [&[u8]; 6] = [b"\xffchosen", b"chosen\xff", b"\xc3chosen", b"chosen\xc3", b"chosen", "chosené".as_bytes()];
const OPTIONS: [&str; 3] = ["version-script", "dynamic-list", "export-dynamic-symbol-list"];

fn checked(command: &mut Command, code: i32) {
    let (output, timed_out) = output_with_timeout(command, Duration::from_secs(180));
    assert!(
        !timed_out && output.status.code() == Some(code),
        "{command:?}: timed out={timed_out}, exit {}; expected {code}\n{}\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

fn assembly(name: &[u8], decoy: &[u8]) -> Vec<u8> {
    let mut source = Vec::new();
    let mut symbols = vec![(name, &b"11"[..]), (OTHER, &b"22"[..])];
    if decoy != name && decoy != OTHER {
        symbols.push((decoy, b"22"));
    }
    for (symbol, value) in symbols {
        for part in [
            b".text\n.globl \"",
            symbol,
            b"\"\n.type \"",
            symbol,
            b"\",@function\n\"",
            symbol,
            b"\": mov $",
            value,
            b",%eax; ret\n",
        ] {
            source.extend_from_slice(part);
        }
    }
    source.extend_from_slice(b".globl _start\n_start: call \"");
    source.extend_from_slice(name);
    source.extend_from_slice(b"\"; mov %eax,%edi; mov $60,%eax; syscall\n.section .note.GNU-stack,\"\",@progbits\n");
    source
}

fn pattern(option: &str, name: &[u8], glob: bool, parent: &[u8], child: &[u8]) -> Vec<u8> {
    let suffix: &[u8] = if glob { b"*" } else { b"" };
    if option == "version-script" {
        [parent, b" { global: \"", name, suffix, b"\"; local: *; }; ", child, b" {} ", parent, b";\n"].concat()
    } else {
        [&b"{ \""[..], name, suffix, b"\"; };\n"].concat()
    }
}

fn check_exports(metadata: &metadata::Metadata<'_>, name: &[u8], decoy: &[u8], selected: &[u8], image: &Path) {
    let unselected = if selected == name { OTHER } else { name };
    assert!(metadata.exports.contains_key(selected), "{image:?}: missing export {selected:?}");
    assert!(!metadata.exports.contains_key(unselected), "{image:?}: exported {unselected:?}");
    if decoy != name && selected == name {
        assert!(!metadata.exports.contains_key(decoy), "{image:?}: selected UTF-8 replacement {decoy:?}");
    }
}

const LOAD_IMAGE: &str = "BALD_TEST_VERSION_LOAD_IMAGE";
const LOAD_NAME: &str = "BALD_TEST_VERSION_LOAD_NAME";
const LOAD_EXPECTED: &str = "BALD_TEST_VERSION_LOAD_EXPECTED";
const LOAD_VERSION: &str = "BALD_TEST_VERSION_LOAD_NODE";

#[test]
#[ignore = "subprocess entry point for shared-library runtime assertions"]
fn shared_symbol_in_fresh_process() {
    let Some(image) = env::var_os(LOAD_IMAGE) else { return };
    let image = CString::new(image.into_vec()).unwrap();
    let symbol = CString::new(env::var_os(LOAD_NAME).unwrap().into_vec()).unwrap();
    let expected: i32 = env::var(LOAD_EXPECTED).unwrap().parse().unwrap();
    // SAFETY: the paths are NUL terminated. Each loaded library and function is
    // produced by this test with the C ABI and an int return value.
    unsafe {
        let library = libc::dlopen(image.as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL);
        assert!(!library.is_null(), "failed to load {image:?}");
        let address = if let Some(version) = env::var_os(LOAD_VERSION) {
            let version = CString::new(version.into_vec()).unwrap();
            libc::dlvsym(library, symbol.as_ptr(), version.as_ptr())
        } else {
            libc::dlsym(library, symbol.as_ptr())
        };
        assert!(!address.is_null(), "failed to resolve {symbol:?} in {image:?}");
        let function: unsafe extern "C" fn() -> i32 = std::mem::transmute(address);
        assert_eq!(function(), expected, "{symbol:?} in {image:?}");
        assert_eq!(libc::dlclose(library), 0);
    }
}

fn runtime(image: &Path, option: &str, symbol: &[u8], value: i32) {
    if option == "version-script" {
        checked(&mut shared_lookup(image, symbol, None, value), 0);
    } else {
        checked(&mut Command::new(image), 11);
    }
}

fn shared_lookup(image: &Path, symbol: &[u8], version: Option<&[u8]>, value: i32) -> Command {
    let mut command = Command::new(env::current_exe().unwrap());
    command
        .args(["--ignored", "--exact", "shared_symbol_in_fresh_process"])
        .env(LOAD_IMAGE, image)
        .env(LOAD_NAME, std::ffi::OsString::from_vec(symbol.to_vec()))
        .env(LOAD_EXPECTED, value.to_string())
        .env_remove(LOAD_VERSION);
    if let Some(version) = version {
        command.env(LOAD_VERSION, std::ffi::OsString::from_vec(version.to_vec()));
    }
    command
}

fn link(binary: &Path, option: &str, directory: &Path, image: &Path) {
    let mut command = Command::new(binary);
    if option == "version-script" {
        command.arg("-shared");
    } else {
        command.args(["-pie", "-e", "_start", "-dynamic-linker", "/lib64/ld-linux-x86-64.so.2"]);
    }
    checked(
        command
            .arg(format!("--{option}={}", directory.join("list").display()))
            .arg(directory.join("input.o"))
            .arg("-o")
            .arg(image),
        0,
    );
}

fn suite(candidate: Option<&Path>) {
    let scratch = tempfile::Builder::new().prefix("bald-version-bytes-").tempdir().unwrap();
    let root = if let Some(directory) = env::var_os("BALD_TEST_VERSION_BYTES_DIR") {
        let path = PathBuf::from(directory).join(if candidate.is_some() { "candidate" } else { "reference" });
        fs::create_dir_all(&path).unwrap();
        path.canonicalize().unwrap()
    } else {
        scratch.path().to_path_buf()
    };
    let lld = reference_lld_path(Flavor::LdLld);
    let mut cases = 0;
    for (frontend, linker, parent, child) in [
        ("gnu", Path::new("ld"), &b"VER"[..], &b"CHILD"[..]),
        ("lld", lld.as_path(), &b"\"VER_\xff\""[..], &b"\"CHILD_\xc3\""[..]),
    ] {
        let driver = candidate.map(|candidate| {
            let name = if frontend == "gnu" { "ld.bfd" } else { "ld.lld" };
            let path = root.join("candidate-drivers").join(name);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            if path.symlink_metadata().is_ok() {
                fs::remove_file(&path).unwrap();
            }
            symlink(candidate, &path).unwrap();
            path
        });
        for option in OPTIONS {
            for (index, name) in NAMES.into_iter().enumerate() {
                let decoy = String::from_utf8_lossy(name);
                let decoy = decoy.as_bytes();
                for &glob in if frontend == "lld" && index < 4 { &[false, true][..] } else { &[false][..] } {
                    let mode = if glob { "glob" } else { "literal" };
                    let directory = root.join(format!("{frontend}-{option}-{index}-{mode}"));
                    fs::create_dir_all(&directory).unwrap();
                    let source = directory.join("input.s");
                    fs::write(&source, assembly(name, decoy)).unwrap();
                    checked(Command::new("clang").arg("-c").arg(source).arg("-o").arg(directory.join("input.o")), 0);
                    for selected in [name, OTHER, name] {
                        fs::write(directory.join("list"), pattern(option, selected, glob, parent, child)).unwrap();
                        let reference = directory.join("reference.elf");
                        link(linker, option, &directory, &reference);
                        let reference_bytes = fs::read(&reference).unwrap();
                        let expected = metadata::read(&reference_bytes);
                        check_exports(&expected, name, decoy, selected, &reference);
                        if option == "version-script" {
                            assert_eq!(expected.exports[selected], expected.versions[parent].index);
                            let parents = if frontend == "gnu" { &[parent][..] } else { &[][..] };
                            assert_eq!(expected.versions[child].parents, parents, "{reference:?}: version parents");
                        }
                        let value = if selected == name { 11 } else { 22 };
                        if let Some(driver) = &driver {
                            let candidate = directory.join("candidate.elf");
                            link(driver, option, &directory, &candidate);
                            let original = fs::read(&candidate).unwrap();
                            let actual = metadata::read(&original);
                            check_exports(&actual, name, decoy, selected, &candidate);
                            if option == "version-script" {
                                assert_eq!(actual.exports[selected], actual.versions[parent].index);
                                assert_eq!(
                                    actual.versions[child].parents, expected.versions[child].parents,
                                    "{candidate:?}: version parents differ from {frontend}"
                                );
                            }
                            link(driver, option, &directory, &candidate);
                            assert_eq!(fs::read(&candidate).unwrap(), original, "{candidate:?}: repeated link changed");
                            runtime(&candidate, option, selected, value);
                        }
                        runtime(&reference, option, selected, value);
                    }
                    cases += 1;
                }
            }
        }
    }
    assert_eq!(cases, 48);
    println!("Passed {cases} cases with three edits each");
}

#[test]
#[ignore = "requires Clang and the GNU and LLD reference linkers"]
fn byte_version_references() {
    suite(None);
}

#[test]
#[ignore = "requires Clang, the GNU and LLD reference linkers, and BALD_TEST_LINKER"]
fn byte_version_candidate() {
    let linker = env::var_os("BALD_TEST_LINKER").expect("set BALD_TEST_LINKER for the candidate comparison");
    suite(Some(&PathBuf::from(linker).canonicalize().unwrap()));
}
