use std::fs;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::Command;

use bald_binary_read::endian::{ByteOrder, Le};
use serde_json::{Value, json};

use super::super::{evaluate, run, successful};

fn native_tools_available() -> bool {
    if ["cc", "ld"].into_iter().all(|tool| Command::new(tool).arg("--version").output().is_ok()) {
        return true;
    }
    eprintln!("skipping: native ELF fixture: requires cc and GNU ld");
    false
}

fn image(root: &Path, name: &str, address: u64, code: u8) -> PathBuf {
    let source = root.join(format!("{name}.s"));
    let object = source.with_extension("o");
    let image = root.join(name);
    fs::write(
        &source,
        format!(
            ".text\n.globl _start\n_start: mov ${code},%edi; mov $60,%eax; syscall\n\
             .data\n.globl datum\n.type datum,@object\n.size datum,4\ndatum: .long 123\n\
             .section .note.GNU-stack,\"\",@progbits\n",
        ),
    )
    .unwrap();
    successful(Command::new("cc").arg("-c").arg(source).arg("-o").arg(&object));
    successful(Command::new("ld").arg(format!("-Ttext={address:#x}")).arg(object).arg("-o").arg(&image));
    image
}

fn oracle(body: &str, data: Value) -> Value {
    evaluate(
        &format!(
            r#"
import subprocess
from incremental_elf_oracle import Mismatch, compare_execution, compare_images

def checked(check, *args, **kwargs):
    try:
        check(*args, **kwargs)
    except Mismatch as error:
        return str(error)
    return None
{body}
"#,
        ),
        data,
    )
}

fn compare(actual: &Path, expected: &Path, identical: bool, check_datum: bool) -> Value {
    oracle(
        r#"
result = checked(compare_images, *data["paths"], byte_identity=data["identical"],
                 data_symbols={"datum": 4} if data["datum"] else {})
"#,
        json!({"paths": [actual, expected], "identical": identical, "datum": check_datum}),
    )
}

fn execution(path: &Path) -> Value {
    let result = run(&mut Command::new(path));
    let code = result.status.code().unwrap_or_else(|| -result.status.signal().unwrap());
    json!([code, result.stdout, result.stderr])
}

fn compare_execution(actual: Value, expected: Value) -> Value {
    oracle(
        r#"
def completed(row):
    code, stdout, stderr = row
    return subprocess.CompletedProcess([], code, bytes(stdout), bytes(stderr))
result = checked(compare_execution, *map(completed, data))
"#,
        json!([actual, expected]),
    )
}

fn reports(value: &Value, text: &str) {
    assert!(value.as_str().is_some_and(|message| message.contains(text)), "expected {text:?}, got {value}");
}

#[test]
#[ignore = "requires managed Python, cc, and GNU ld for native x86-64 ELF"]
fn relocated_images_can_preserve_behavior_without_preserving_bytes() {
    if !native_tools_available() {
        return;
    }
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let original = image(root, "original", 0x401000, 7);
    let relocated = image(root, "relocated", 0x501000, 7);
    let changed = image(root, "different-exit", 0x401000, 8);
    assert_eq!(compare(&relocated, &original, false, true), Value::Null);
    assert_eq!(compare_execution(execution(&relocated), execution(&original)), Value::Null);
    reports(&compare(&relocated, &original, true, false), "byte-preserving");
    assert_eq!(compare(&original, &original, true, false), Value::Null);
    assert_eq!(compare(&changed, &original, false, false), Value::Null);
    reports(&compare_execution(execution(&changed), execution(&original)), "execution differs");
}

#[test]
#[ignore = "requires managed Python"]
fn matching_signal_exits_remain_findings() {
    let failure = json!([-11, Vec::<u8>::new(), Vec::<u8>::new()]);
    reports(&compare_execution(failure.clone(), failure), "signal 11");
}

fn data_section(bytes: &[u8]) -> usize {
    let sections = Le::get_at::<u64>(bytes, 40) as usize;
    let entry_size = Le::get_at::<u16>(bytes, 58) as usize;
    let count = Le::get_at::<u16>(bytes, 60) as usize;
    let names = sections + Le::get_at::<u16>(bytes, 62) as usize * entry_size;
    let strings = Le::get_at::<u64>(bytes, names + 24) as usize;
    (0..count)
        .map(|index| sections + entry_size * index)
        .find(|at| bytes[strings + Le::get_at::<u32>(bytes, *at) as usize..].starts_with(b".data\0"))
        .expect(".data section in reference ELF")
}

#[test]
#[ignore = "requires managed Python, cc, and GNU ld for native x86-64 ELF"]
fn layout_equivalence_checks_flags_headers_data_and_global_names() {
    if !native_tools_available() {
        return;
    }
    let temp = tempfile::tempdir().unwrap();
    let original = image(temp.path(), "original", 0x401000, 7);
    let fixture = fs::read(&original).unwrap();
    let copy = temp.path().join("layout-variant");
    let mut permissions = fixture.clone();
    let programs = Le::get_at::<u64>(&permissions, 32) as usize;
    let entry_size = Le::get_at::<u16>(&permissions, 54) as usize;
    let count = Le::get_at::<u16>(&permissions, 56) as usize;
    let stack = (0..count)
        .map(|i| programs + i * entry_size)
        .find(|at| Le::get_at::<u32>(&permissions, *at) == 0x6474_e551)
        .expect("GNU_STACK in reference ELF");
    Le::put_at(&mut permissions, stack + 4, 7u32);
    fs::write(&copy, permissions).unwrap();
    reports(&compare(&copy, &original, false, false), "loader facts differ");

    let section = data_section(&fixture);
    let mut truncated_section = fixture.clone();
    Le::put_at(&mut truncated_section, section + 32, fixture.len() as u64 * 2);
    for invalid in [&truncated_section[..], b"\x7fELF"] {
        fs::write(&copy, invalid).unwrap();
        reports(&compare(&copy, &original, false, false), "invalid ELF");
    }

    let mut changed_data = fixture.clone();
    let at = Le::get_at::<u64>(&fixture, section + 24) as usize;
    changed_data[at] ^= 1;
    fs::write(&copy, changed_data).unwrap();
    reports(&compare(&copy, &original, false, true), "data symbol datum differs");

    let mut renamed = fixture;
    let mut start = 0;
    while let Some(at) = renamed[start..].windows(6).position(|name| name == b"datum\0") {
        let at = start + at;
        renamed[at..at + 6].copy_from_slice(b"other\0");
        start = at + 6;
    }
    fs::write(&copy, renamed).unwrap();
    reports(&compare(&copy, &original, false, false), "global symbols missing");
}

#[test]
#[ignore = "requires managed Python, cc, and GNU ld for native x86-64 ELF"]
fn the_loader_view_sees_permissions_relro_and_relocated_words() {
    if !native_tools_available() {
        return;
    }
    let temp = tempfile::tempdir().unwrap();
    let path = |name: &str| temp.path().join(name);
    fs::write(
        path("lib.s"),
        ".text\n.globl f\nf: ret\n.section .data.rel.ro,\"aw\"\n.globl table\n.type table,@object\n\
         .size table,16\ntable: .quad 0, datum\n.data\n.globl datum\ndatum: .long 123\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    )
    .unwrap();
    successful(Command::new("cc").arg("-c").arg(path("lib.s")).arg("-o").arg(path("lib.o")));
    successful(Command::new("ld").args(["-shared", "-z", "relro"]).arg(path("lib.o")).arg("-o").arg(path("lib.so")));
    let report = oracle(
        r#"
from pathlib import Path
import struct
from elf_facts import Elf
from incremental_elf_oracle import loader_view
image = Path(data).read_bytes()
elf = Elf(image)
def changed(at, fmt, value):
    copy = bytearray(image)
    struct.pack_into(fmt, copy, at, value)
    return sorted(map(repr, loader_view(Elf(bytes(copy))) - loader_view(elf)))
def header(wanted):
    return elf.phoff + elf.phentsize * next(i for i, p in enumerate(elf.segments) if wanted(p))
code = header(lambda p: p["type"] == 1 and p["flags"] == 5)
relro = header(lambda p: p["type"] == 0x6474E552)
rela = next(s for s in elf.sections if s["name"] == ".rela.dyn")["offset"]
result = [changed(code + 4, "<I", 7), changed(rela + 16, "<q", 8), changed(rela, "<Q", elf.u("Q", rela)[0] - 8),
          [("relro", "table") in loader_view(elf), changed(relro + 40, "<Q", 0)]]
"#,
        json!(path("lib.so")),
    );
    assert_eq!(report[0], json!(["('written', '.text', True)"]));
    assert_eq!(report[1], json!(["('relocation', 'names', 1, 'datum', 8, 'table+0x8', 1)"]));
    assert_eq!(report[2], json!(["('relocation', 'names', 1, 'datum', 0, 'table+0x0', 1)"]));
    assert_eq!(
        report[3],
        json!([true, ["('left out of relro', '.data.rel.ro')", "('left out of relro', '.dynamic')"]])
    );
}

#[test]
#[ignore = "requires managed Python"]
fn replacement_route_and_null_history_are_preserved() {
    let temp = tempfile::tempdir().unwrap();
    let routes =
        ["patch", "null", "full", "replace", "patch", "null", "patch", "full", "patch", "null", "replace", "full"];
    let report = oracle(
        r#"
from pathlib import Path
import contextlib, io
from unittest.mock import patch
soak = load_script("soak-incremental.py")
with patch.object(soak, "ROOT", data["root"]):
    target = soak.Target("target", 0)
with patch.object(soak, "run", return_value=subprocess.CompletedProcess([], 0)):
    target.start_link(["bald", "-o", "out"], ["bald", "-o", "scratch.bin"])
image = Path(target.dir, "out")
image.write_bytes(b"original")
history = []
for route in data["routes"]:
    completed = subprocess.CompletedProcess([], 0, "", f"bald: {route}-link:")
    with patch.object(soak, "run", return_value=completed):
        target.relink()
    history.append(target.replaced)
def unexpected_output(*_args):
    image.write_bytes(b"changed")
    return subprocess.CompletedProcess([], 0, "", "bald: null-link:")
failure = None
with patch.object(soak, "run", side_effect=unexpected_output), contextlib.redirect_stdout(io.StringIO()):
    try:
        target.relink()
    except soak.SoakMismatch as error:
        failure = str(error)
result = [history, failure]
"#,
        json!({"root": temp.path(), "routes": routes}),
    );
    assert_eq!(report[0], json!([false, false, false, true, true, true, true, false, false, false, true, false]));
    assert_ne!(report[1], Value::Null, "null link changed the retained image");
}
