use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use bald_test_support_drivers::output_with_timeout;

fn checked(command: &mut Command) {
    let (out, timed_out) = output_with_timeout(command.env("BALD_CACHE", "0"), Duration::from_secs(90));
    assert!(
        !timed_out && out.status.success(),
        "{command:?}: {}, timed out={timed_out}\n{}{}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

fn workspace() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

fn binary(variable: &str) -> PathBuf {
    let path = PathBuf::from(std::env::var_os(variable).unwrap_or_else(|| panic!("set {variable}")));
    if path.is_absolute() { path } else { workspace().join(path) }
}

fn address_range(text: &str) -> Option<(u64, u64, &str)> {
    let (range, rest) = text.strip_prefix("[0x")?.split_once(')')?;
    let (lo, hi) = range.split_once(", 0x")?;
    Some((u64::from_str_radix(lo, 16).ok()?, u64::from_str_radix(hi, 16).ok()?, rest))
}

fn record<'a>(lines: &'a [&'a str], index: usize) -> impl Iterator<Item = &'a str> {
    assert_eq!(lines.get(index + 1), Some(&"  {"), "RAD dump record has no body");
    lines[index + 2..].iter().copied().take_while(|line| line.starts_with("    "))
}

fn check_dump(text: &str) {
    let lines: Vec<_> = text.lines().collect();
    let source = lines
        .iter()
        .find_map(|line| {
            let (_, path) = line.split_once("path: '")?;
            let (path, index) = path.split_once("} // source_file[")?;
            let path = path.trim_end().strip_suffix('\'')?;
            if !(path.ends_with("/second.cpp") || path.ends_with("\\second.cpp")) {
                return None;
            }
            index.trim_end().strip_suffix(']')?.parse::<u32>().ok()
        })
        .expect("RAD dump is missing the source record for second.cpp");
    let (helper_row, helper) = lines
        .iter()
        .enumerate()
        .find_map(|(i, line)| {
            let index = line.strip_prefix("  'helper': // procedures[")?.strip_suffix(']')?.parse::<u32>().ok()?;
            Some((i, index))
        })
        .expect("RAD dump is missing the helper procedure");
    let scope = record(&lines, helper_row)
        .find_map(|line| line.strip_prefix("    root_scope_idx: ")?.parse::<u32>().ok())
        .expect("RAD dump is missing helper's root scope");
    let scope_marker = format!("  // scope[{scope}]");
    let scope_row =
        lines.iter().position(|line| *line == scope_marker).expect("RAD dump is missing helper's scope record");
    let mut scope = record(&lines, scope_row);
    assert_eq!(scope.next(), Some(format!("    proc_idx: {helper} // helper").as_str()));
    let (start, end, _) = scope
        .find_map(|line| address_range(line.strip_prefix("    voff_ranges: ")?))
        .expect("RAD dump is missing helper's code address range");

    let marker = format!(" file: {source}, line: 6 }}");
    assert!(
        lines.iter().filter_map(|line| address_range(line.trim_start().strip_prefix("{ ")?)).any(|(lo, hi, rest)| rest
            .trim_end()
            == marker
            && start <= lo
            && lo < hi
            && hi <= end),
        "second.cpp:6 has no code range inside helper",
    );

    let shared_row = lines.iter().position(|line| *line == "  'Shared':").expect("RAD dump is missing Shared");
    let mut members = record(&lines, shared_row).skip_while(|line| *line != "    members:");
    assert_eq!(members.next(), Some("    members:"));
    assert_eq!(members.next(), Some("    {"));
    let fields: Vec<_> = members.take_while(|line| line.starts_with("      ")).collect();
    for (field, expected_offset) in [("value", 0), ("next", 8)] {
        let prefix = format!("      '{field}': {{ kind: DataField, type: ");
        let found = fields.iter().any(|line| {
            let Some(body) = line.strip_prefix(&prefix).and_then(|body| body.strip_suffix(" }")) else {
                return false;
            };
            let Some((ty, offset)) = body.split_once(", off: ") else {
                return false;
            };
            ty.parse::<u32>().is_ok_and(|ty| ty > 0) && offset.parse::<u64>().ok() == Some(expected_offset)
        });
        assert!(found, "RAD dump is missing Shared.{field} at byte offset {expected_offset}");
    }
}

fn run_case(pdb: bool) {
    let kind = if pdb { "pdb" } else { "elf" };
    let root = std::env::var_os("BALD_RAD_WORK")
        .map(PathBuf::from)
        .unwrap_or_else(|| tempfile::Builder::new().prefix("bald-rad-reader-").tempdir().unwrap().keep());
    let root = if root.is_absolute() { root } else { workspace().join(root) };
    let work = root.join(kind);
    fs::create_dir_all(&work).unwrap();
    let fixture = workspace().join("scripts/fixtures/debug-reader");
    for file in ["shared.h", "first.cpp", "second.cpp"] {
        fs::copy(fixture.join(file), work.join(file)).unwrap();
    }
    let bald = binary("BALD_RAD_BINARY");
    let rad = binary("BALD_RAD_READER");
    let clang = std::env::var_os("CLANGXX").unwrap_or_else(|| "clang++".into());
    let image = if pdb { "reader.exe" } else { "reader.elf" };
    let debug_input = if pdb { "reader.pdb" } else { image };
    for name in [image, debug_input, "reader.rdi", "reader.dump", "first.o", "second.o"] {
        match fs::remove_file(work.join(name)) {
            Ok(()) => {}
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error) => panic!("{name}: {error}"),
        }
    }
    let debug: &[&str] = if pdb {
        &["--target=x86_64-pc-windows-msvc", "-gcodeview"]
    } else {
        &["--target=x86_64-unknown-linux-gnu", "-gdwarf-4", "-fdeclspec"]
    };
    for name in ["first", "second"] {
        checked(
            Command::new(&clang)
                .current_dir(&work)
                .args(debug)
                .args(["-g", "-O0", "-fno-exceptions", "-fno-rtti", "-fno-stack-protector", "-c"])
                .arg(format!("{name}.cpp"))
                .arg("-o")
                .arg(format!("{name}.o")),
        );
    }
    let mut linker = Command::new(bald);
    linker.current_dir(&work);
    if pdb {
        linker.args([
            "/entry:entry",
            "/subsystem:console",
            "/nodefaultlib",
            "/incremental:no",
            "/debug:full",
            "/out:reader.exe",
            "/pdb:reader.pdb",
        ]);
    } else {
        linker.args(["-e", "entry", "-o", image]);
    }
    checked(linker.args(["first.o", "second.o"]));
    checked(Command::new(&rad).current_dir(&work).args(["--rdi", "--deterministic", debug_input, "--out:reader.rdi"]));
    checked(Command::new(&rad).current_dir(&work).args([
        "--dump",
        "--deterministic",
        "reader.rdi",
        "--out:reader.dump",
    ]));
    check_dump(&fs::read_to_string(work.join("reader.dump")).unwrap());
    println!("{kind}: RAD resolved helper, Shared.value, Shared.next and second.cpp:6");
}

#[test]
#[ignore = "requires Bald, Clang++, and the pinned RAD reader"]
fn rad_reads_elf() {
    run_case(false);
}

#[test]
#[ignore = "requires bald-pe, Clang++, and the pinned RAD reader"]
fn rad_reads_pdb() {
    run_case(true);
}
