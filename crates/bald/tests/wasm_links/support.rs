//! Helpers shared by this binary's modules.
// Most of this binary's modules run only on Linux; elsewhere their
// helpers here go unused.
#![cfg_attr(not(target_os = "linux"), allow(dead_code))]

use bald_test_support_base::elf_tools::available;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;
use bald_test_support_lld::Flavor;
use bald_test_support_lld::reference_lld_path;
use bald_test_support_wasm_objects::{wasm_link_output, wasm_linker};
use bald_test_support_wasm_reader::{indexed_names, leb, name};
use std::ffi::OsStr;
use std::ops::Range;
use std::path::Path;
use std::path::PathBuf;
use std::process::Command;
use std::process::Output;

/// Archives `members` into `dir/name`.
pub(crate) fn archive(dir: &Path, name: &str, members: &[PathBuf]) -> PathBuf {
    let path = dir.join(name);
    Command::new("llvm-ar").arg("rcs").arg(&path).args(members).checked_output();
    path
}

/// Compiles C `source` for wasm32 with `flags` into `dir/name.o`.
pub(crate) fn compile(dir: &Path, name: &str, source: &str, flags: &[&str]) -> PathBuf {
    compile_c(dir, name, source, &[], flags)
}

fn compile_c(dir: &Path, name: &str, source: &str, optim: &[&str], flags: &[&str]) -> PathBuf {
    let c = write_fixture(dir.join(format!("{name}.c")), source);
    let object = dir.join(format!("{name}.o"));
    Command::new("clang")
        .arg("--target=wasm32-unknown-unknown")
        .args(optim)
        .arg("-c")
        .args(flags)
        .input_output(&c, &object)
        .checked_output();
    object
}

pub(crate) fn link(reference: bool, args: &[&str], inputs: &[PathBuf], out: &Path) -> Output {
    wasm_linker(reference).args(args).args(inputs).arg("-o").arg(out).output().unwrap()
}

pub(crate) fn link_both(dir: &Path, args: &[&str], inputs: &[PathBuf]) -> (Vec<u8>, Vec<u8>) {
    let mut modules = Vec::new();
    for (label, reference) in [("ref", true), ("bald", false)] {
        let out_dir = dir.join(label);
        std::fs::create_dir_all(&out_dir).unwrap();
        let output =
            wasm_linker(reference).args(args).args(inputs).arg("-o").arg(out_dir.join("out.wasm")).output().unwrap();
        assert!(output.status.success(), "{label}: {}", String::from_utf8_lossy(&output.stderr));
        modules.push(std::fs::read(out_dir.join("out.wasm")).unwrap());
    }
    let bald = modules.pop().unwrap();
    (modules.pop().unwrap(), bald)
}

pub(crate) fn wasm_link(reference: bool, args: &[&OsStr], out: &Path) -> Vec<u8> {
    wasm_link_output(reference, args, out);
    std::fs::read(out).unwrap()
}

/// A scratch directory, when `tools` and the reference wasm-ld exist.
pub(crate) fn setup_with(tools: &[&str]) -> Option<tempfile::TempDir> {
    for tool in tools {
        if !available(tool) {
            eprintln!("skipping: {tool} not available");
            return None;
        }
    }
    if !reference_lld_path(Flavor::WasmLd).exists() {
        eprintln!("skipping: reference wasm-ld not available");
        return None;
    }
    Some(tempfile::tempdir().unwrap())
}

/// A scratch directory, when clang and the reference wasm-ld exist.
pub(crate) fn wasm_setup() -> Option<tempfile::TempDir> {
    setup_with(&["clang"])
}

/// A scratch directory, when clang, llvm-ar and the reference wasm-ld exist.
pub(crate) fn setup_with_ar() -> Option<tempfile::TempDir> {
    setup_with(&["clang", "llvm-ar"])
}

/// The names in one `name` subsection (1: functions, 7: globals, 9: data), in index
/// order.
pub(crate) fn names(module: &[u8], kind: u8) -> Vec<String> {
    indexed_names(module, kind).map(|(_, name)| name).collect()
}

/// Compiles C `source` at -O2 for wasm32 with `flags` into `dir/name.o`.
pub(crate) fn wasm_compile_o2(dir: &Path, name: &str, source: &str, flags: &[&str]) -> PathBuf {
    compile_c(dir, name, source, &["-O2"], flags)
}

/// Compiles C `source` at -O1 for wasm32 with `flags` into `dir/name.o`.
pub(crate) fn wasm_compile_o1(dir: &Path, name: &str, source: &str, flags: &[&str]) -> PathBuf {
    compile_c(dir, name, source, &["-O1"], flags)
}

/// The import section as `module.field` strings, in order.
pub(crate) fn imports(module: &[u8]) -> Vec<String> {
    bald_test_support_wasm_reader::imports(module)
        .map(|(module, field, kind)| {
            assert!(kind < 4, "unexpected import kind {kind}");
            format!("{module}.{field}")
        })
        .collect()
}

/// Section and subsection payloads in file order, with offsets into the original bytes.
pub(crate) fn section_ranges(data: &[u8], mut range: Range<usize>) -> impl Iterator<Item = (u8, Range<usize>)> {
    std::iter::from_fn(move || {
        let id = data[range.next()?];
        let size = leb(data, &mut range.start) as usize;
        let start = range.start;
        range.start += size;
        Some((id, start..range.start))
    })
}

/// Decode the first matching counted subsection of a versioned `linking` section.
pub(crate) fn linking_rows(payload: &[u8], table: u8, row: impl Fn(&mut usize) -> String) -> Vec<String> {
    let mut at = 0;
    leb(payload, &mut at);
    let mut rows = Vec::new();
    for (id, range) in section_ranges(payload, at..payload.len()) {
        if id == table {
            let mut pos = range.start;
            for _ in 0..leb(payload, &mut pos) {
                rows.push(row(&mut pos));
            }
            break;
        }
    }
    rows
}

/// Read symbol records in order. An unnamed import is distinct from an explicit empty name.
pub(crate) fn symbol_labels(payload: &[u8], label: impl Fn(u8, u64, Option<String>) -> String) -> Vec<String> {
    linking_rows(payload, 8, |at| {
        let kind = payload[*at];
        *at += 1;
        let flags = leb(payload, at);
        let undefined = flags & 0x10 != 0;
        let symbol = match kind {
            0 | 2 | 4 | 5 => {
                leb(payload, at);
                (!undefined || flags & 0x40 != 0).then(|| name(payload, at))
            }
            1 => {
                let data = name(payload, at);
                if !undefined {
                    for _ in 0..3 {
                        leb(payload, at);
                    }
                }
                Some(data)
            }
            3 => {
                leb(payload, at);
                Some("section".to_owned())
            }
            _ => panic!("unexpected symbol kind {kind}"),
        };
        label(kind, flags, symbol)
    })
}
