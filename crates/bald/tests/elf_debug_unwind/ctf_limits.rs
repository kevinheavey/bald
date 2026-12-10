#![cfg(target_os = "linux")]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_drivers::output_with_timeout;
use serde_json::{Value, json};

const LIMIT_PREFIX: &str = "BALD_INTERNAL_CTF_MAX_";
const DENIAL_SHIM: &str = include_str!("../../../../scripts/fixtures/native-ctf/deny-libctf.c");

fn run(command: &mut Command) -> Result<Output, String> {
    let (output, timed_out) = output_with_timeout(command, Duration::from_secs(60));
    if timed_out {
        return Err(format!("{command:?} timed out"));
    }
    Ok(output)
}

fn checked(command: &mut Command) -> Result<(), String> {
    let output = run(command)?;
    if !output.status.success() {
        return Err(format!(
            "{command:?}: {}\n{}{}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        ));
    }
    Ok(())
}

struct Suite<'a> {
    root: &'a Path,
    linker: PathBuf,
    shim: PathBuf,
    results: Vec<Value>,
}

impl<'a> Suite<'a> {
    fn new(root: &'a Path) -> Result<Self, String> {
        let shim_source = root.join("deny-libctf.c");
        fs::write(&shim_source, DENIAL_SHIM).map_err(|err| err.to_string())?;
        let shim = root.join("deny-libctf.so");
        checked(Command::new("gcc").args(["-shared", "-fPIC"]).arg(&shim_source).args(["-ldl", "-o"]).arg(&shim))?;
        Ok(Self { root, linker: bald_bfd_executable(), shim, results: Vec::new() })
    }

    fn case(
        &mut self,
        name: &str,
        input: &Path,
        overrides: &[(&str, &str)],
        expected_error: Option<&str>,
    ) -> Result<(), String> {
        let output_path = self.root.join(format!("{name}.o"));
        let mut command = Command::new(&self.linker);
        for (key, _) in std::env::vars_os().filter(|(k, _)| k.to_string_lossy().starts_with(LIMIT_PREFIX)) {
            command.env_remove(key);
        }
        command
            .env("BALD_CACHE", "0")
            .env("LD_PRELOAD", &self.shim)
            .envs(overrides.iter().copied())
            .args(["--no-fork", "-r"])
            .arg(input)
            .arg("-o")
            .arg(&output_path);
        let output = run(&mut command)?;
        let stderr = String::from_utf8_lossy(&output.stderr);
        let accepted = match expected_error {
            Some(diagnostic) => !output.status.success() && stderr.contains(diagnostic),
            None => output.status.success() && output_path.is_file(),
        };
        if !accepted {
            return Err(format!("{name}: expected {expected_error:?}, got {}\n{stderr}", output.status));
        }
        self.results.push(json!({"name": name, "returncode": output.status.code(), "stderr": stderr}));
        Ok(())
    }

    fn wrapped(&self, name: &str, input: &Path, model: u64, dictionaries: &[&[u8]]) -> Result<PathBuf, String> {
        let archive = self.root.join(format!("{name}.ctf"));
        fs::write(&archive, archive_bytes(model, dictionaries)).map_err(|err| err.to_string())?;
        let object = self.root.join(format!("{name}.o"));
        checked(
            Command::new("objcopy")
                .arg("--update-section")
                .arg(format!(".ctf={}", archive.display()))
                .arg(input)
                .arg(&object),
        )?;
        Ok(object)
    }
}

fn archive_bytes(model: u64, dictionaries: &[&[u8]]) -> Vec<u8> {
    let members_start = 40 + 16 * dictionaries.len();
    let mut names = Vec::new();
    let mut members = Vec::new();
    let mut entries = Vec::new();
    for (index, dictionary) in dictionaries.iter().enumerate() {
        entries.push(names.len() as u64);
        entries.push(members.len() as u64);
        names.extend_from_slice(if index == 0 { b".ctf\0" } else { b"two\0" });
        let member_len = dictionary.len() + 8;
        members.extend_from_slice(&(member_len as u64).to_le_bytes());
        members.extend_from_slice(dictionary);
        members.resize(members.len().next_multiple_of(8), 0);
    }
    let names_start = members_start + members.len();
    [0x8b47_f2a4_d762_3eeb, model, dictionaries.len() as u64, names_start as u64, members_start as u64]
        .into_iter()
        .chain(entries)
        .flat_map(u64::to_le_bytes)
        .chain(members)
        .chain(names)
        .collect()
}

fn check_cases(suite: &mut Suite<'_>) -> Result<(), String> {
    let source = suite.root.join("input.c");
    let input = suite.root.join("input.o");
    let plain = suite.root.join("plain.o");
    fs::write(&source, "struct node { struct node *next; long value; }; struct node root;\n")
        .map_err(|err| err.to_string())?;
    checked(Command::new("gcc").args(["-gctf", "-c"]).arg(&source).arg("-o").arg(&input))?;
    checked(Command::new("gcc").arg("-c").arg(&source).arg("-o").arg(&plain))?;

    suite.case("default", &input, &[], None)?;
    suite.case("low-types", &input, &[("BALD_INTERNAL_CTF_MAX_TYPES", "1")], Some("limit"))?;
    suite.case("low-strings", &input, &[("BALD_INTERNAL_CTF_MAX_STRINGS", "1")], Some("limit"))?;
    suite.case("low-references", &input, &[("BALD_INTERNAL_CTF_MAX_REFERENCES", "1")], Some("ELF symbols for CTF"))?;
    suite.case("raised-types", &input, &[("BALD_INTERNAL_CTF_MAX_TYPES", "2000000")], None)?;
    suite.case(
        "other-limit-remains",
        &input,
        &[("BALD_INTERNAL_CTF_MAX_TYPES", "2000000"), ("BALD_INTERNAL_CTF_MAX_BYTES", "1")],
        Some("limit"),
    )?;
    for suffix in ["BYTES", "STRINGS", "TYPES", "REFERENCES", "DICTIONARIES"] {
        let key = format!("{LIMIT_PREFIX}{suffix}");
        for (index, value) in ["", "0", "-1", "+1", "01", "999999999999999999999999"].into_iter().enumerate() {
            suite.case(&format!("invalid-{suffix}-{index}"), &input, &[(&key, value)], Some(&key))?;
        }
    }
    suite.case(
        "type-id-overflow",
        &input,
        &[("BALD_INTERNAL_CTF_MAX_TYPES", "2147483648")],
        Some("BALD_INTERNAL_CTF_MAX_TYPES"),
    )?;
    suite.case(
        "ordinary-link-refuses-bad-ctf-config",
        &plain,
        &[("BALD_INTERNAL_CTF_MAX_TYPES", "invalid")],
        Some("BALD_INTERNAL_CTF_MAX_TYPES"),
    )?;

    let peer = suite.root.join("peer.o");
    checked(Command::new("objcopy").args(["--rename-section", ".note.GNU-stack=.ctf"]).arg(&input).arg(&peer))?;
    suite.case("empty-ctf-peer", &peer, &[], None)?;

    let raw = suite.root.join("raw.ctf");
    checked(Command::new("objcopy").arg("--dump-section").arg(format!(".ctf={}", raw.display())).arg(&input))?;
    let dictionary = fs::read(raw).map_err(|err| err.to_string())?;
    let model = if fs::read(&input).map_err(|err| err.to_string())?[4] == 1 { 1 } else { 2 };
    let right = suite.wrapped("matching-archive", &input, model, &[&dictionary])?;
    let wrong = suite.wrapped("different-archive", &input, 3 - model, &[&dictionary])?;
    suite.case("matching-model", &right, &[], None)?;
    suite.case("different-model", &wrong, &[], Some("CTF data model disagrees with ELF class"))?;
    let multiple = suite.wrapped("two-dictionaries", &input, model, &[&dictionary, &dictionary])?;
    suite.case(
        "low-dictionaries",
        &multiple,
        &[("BALD_INTERNAL_CTF_MAX_DICTIONARIES", "1")],
        Some("dictionary limit"),
    )?;
    suite.case("raised-dictionaries", &multiple, &[("BALD_INTERNAL_CTF_MAX_DICTIONARIES", "2")], None)?;
    Ok(())
}

#[test]
fn native_ctf_budget_overrides_and_archive_models() {
    for tool in ["gcc", "objcopy"] {
        if Command::new(tool).arg("--version").output().is_err() {
            eprintln!("skipping: {tool} unavailable for native CTF limit tests");
            return;
        }
    }
    let temp = tempfile::Builder::new().prefix("bald-native-ctf-limits-").tempdir().unwrap();
    let mut suite = Suite::new(temp.path()).unwrap();
    let result = check_cases(&mut suite);
    let saved = json!({"passed": suite.results, "failed": result.as_ref().err().into_iter().collect::<Vec<_>>()});
    fs::write(temp.path().join("results.json"), format!("{saved:#}\n")).unwrap();
    if let Err(error) = result {
        panic!("native CTF limit check failed in {}: {error}", temp.keep().display());
    }
    assert_eq!(suite.results.len(), 43);
}
