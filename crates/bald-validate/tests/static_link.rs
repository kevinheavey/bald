#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

//! Generate independent examples with GNU binutils. Never run an output,
//! and locate the bytes to corrupt without calling the validator's reader.

use bald_validate::{Error, Options, validate};
use std::fs;
use std::path::Path;
use std::process::Command;

const CALLER: &str = r#"
.globl _start
_start:
    call foo
    mov $foo,%rax
    ret
.balign 8
.section .rodata
.Lliteral: .quad 42
.data
.weak optional
.quad foo
.long foo
.long foo-.
.quad foo-.
.quad .Lliteral
.quad optional + 11
.bss
.local counter
counter: .zero 8
"#;
const PROVIDER: &str = "foo: mov $42,%eax\nret\n.balign 8\n";
const ORDER: [&str; 3] = ["caller.o", "weak.o", "strong.o"];

fn run(dir: &Path, command: &mut Command, expected: i32) {
    let result = command.current_dir(dir).output().unwrap();
    assert_eq!(result.status.code(), Some(expected), "{command:?} {result:?}");
}

fn objects(dir: &Path, caller: &str) -> [Vec<u8>; 3] {
    let sources = [caller.to_owned(), format!(".weak foo\n{PROVIDER}"), format!(".globl foo\n{PROVIDER}")];
    std::array::from_fn(|i| {
        fs::write(dir.join("input.s"), &sources[i]).unwrap();
        run(dir, Command::new("as").args(["--64", "-o", ORDER[i], "input.s"]), 0);
        fs::read(dir.join(ORDER[i])).unwrap()
    })
}

fn link(dir: &Path, order: &[&str], base: u64, stripped: bool) -> Vec<u8> {
    let mut ld = Command::new("ld.bfd");
    ld.args(["--build-id=none", "-static", "-z", "separate-code", "-o", "out"])
        .arg(format!("-Ttext-segment={base:#x}"));
    if stripped {
        ld.arg("-s");
    }
    run(dir, ld.args(order), 0);
    fs::read(dir.join("out")).unwrap()
}

fn word(data: &[u8], at: usize) -> usize {
    u64::from_le_bytes(data[at..at + 8].try_into().unwrap()) as usize
}

fn named(data: &[u8], strings: usize, row: usize, name: &[u8]) -> bool {
    let start = strings + u32::from_le_bytes(data[row..row + 4].try_into().unwrap()) as usize;
    data[start..].split(|&byte| byte == 0).next() == Some(name)
}

fn section(data: &[u8], name: &[u8]) -> usize {
    let start = word(data, 40);
    let count = u16::from_le_bytes(data[60..62].try_into().unwrap()) as usize;
    let names = u16::from_le_bytes(data[62..64].try_into().unwrap()) as usize;
    let strings = word(data, start + 64 * names + 24);
    (start..start + count * 64).step_by(64).find(|&row| named(data, strings, row, name)).unwrap()
}

fn offset(data: &[u8], name: &[u8]) -> usize {
    word(data, section(data, name) + 24)
}

fn symbol_value(data: &[u8], name: &[u8]) -> usize {
    let start = offset(data, b".symtab");
    let end = start + word(data, section(data, b".symtab") + 32);
    let strings = offset(data, b".strtab");
    (start..end).step_by(24).find(|&row| named(data, strings, row, name)).unwrap() + 8
}

#[test]
fn all_six_relocation_kinds_require_every_field_at_either_base() {
    let dir = tempfile::tempdir().unwrap();
    let inputs = objects(dir.path(), CALLER);
    let inputs = inputs.each_ref().map(Vec::as_slice);
    for stripped in [false, true] {
        let free = Options { stripped, ..Options::default() };
        let mut previous = None;
        for base in [0x400000, 0x600000] {
            let image = link(dir.path(), &ORDER, base, stripped);
            let report = validate(&free, &inputs, &image).unwrap();
            // Three code contributions (16 + 8 + 8), literal (8), data (40), BSS (8).
            assert_eq!((report.sections, report.fields, report.bytes), (6, 8, 88));
            let text = word(&image, section(&image, b".text") + 16) as u64;
            let data = word(&image, section(&image, b".data") + 16) as u64;
            let fixed = Options { text: Some(text), data: Some(data), ..free };
            validate(&fixed, &inputs, &image).unwrap();
            if let Some(old) = previous {
                assert!(matches!(validate(&old, &inputs, &image), Err(Error::Contradiction(_))));
            }
            previous = Some(fixed);
            let t = offset(&image, b".text");
            let d = offset(&image, b".data");
            // Visit the final byte of each of the eight fields, then entry,
            // untouched code, a byte inside the winner, and the literal.
            for pos in [
                t + 4,
                t + 11,
                d + 7,
                d + 11,
                d + 15,
                d + 23,
                d + 31,
                d + 39,
                24,
                t,
                t + 25,
                offset(&image, b".rodata"),
            ] {
                let mut bad = image.clone();
                bad[pos] ^= 1;
                assert!(matches!(validate(&free, &inputs, &bad), Err(Error::Contradiction(_))), "accepted {pos:#x}");
            }
        }
    }
}

#[test]
fn call_must_choose_the_right_identical_body_even_with_a_matching_output_symbol() {
    let dir = tempfile::tempdir().unwrap();
    let inputs = objects(dir.path(), ".globl _start\n_start: call foo\nret\n.balign 8\n");
    // The only relocation is a call. The winning provider moves by eight
    // bytes when a second weak definition replaces the strong one.
    for (last, displacement) in [(2, 11), (1, 3)] {
        let ordered = [&inputs[0][..], &inputs[1], &inputs[last]];
        for stripped in [true, false] {
            let options = Options { stripped, ..Options::default() };
            let mut image = link(dir.path(), &[ORDER[0], ORDER[1], ORDER[last]], 0x400000, stripped);
            assert_eq!(validate(&options, &ordered, &image).unwrap().fields, 1);
            let t = offset(&image, b".text");
            assert_eq!(&image[t + 8..t + 16], &image[t + 16..t + 24]);
            assert_eq!(image[t + 1], displacement);
            image[t + 1] ^= 8;
            if !stripped {
                let pos = symbol_value(&image, b"foo");
                let target = word(&image, 24) + 5 + usize::from(image[t + 1]);
                image[pos..pos + 8].copy_from_slice(&target.to_le_bytes());
            }
            assert!(matches!(validate(&options, &ordered, &image), Err(Error::Contradiction(_))));
        }
    }
}

#[test]
fn mappings_symbols_and_input_inventory_are_independent_obligations() {
    let dir = tempfile::tempdir().unwrap();
    let inputs = objects(dir.path(), CALLER);
    let inputs = inputs.each_ref().map(Vec::as_slice);
    let image = link(dir.path(), &ORDER, 0x400000, false);
    let check = |bytes: &[u8]| validate(&Options::default(), &inputs, bytes);
    check(&image).unwrap();
    let phdr = word(&image, 32);
    let count = u16::from_le_bytes(image[56..58].try_into().unwrap()) as usize;
    let load = |flags| (phdr..phdr + 56 * count).step_by(56).find(|&i| image[i] == 1 && image[i + 4] == flags).unwrap();
    let writable = load(6);
    let mut bad = image.clone();
    bad[writable + 40..writable + 48].copy_from_slice(&image[writable + 32..writable + 40]);
    assert!(matches!(check(&bad), Err(Error::Contradiction(_))));
    for pos in [load(5) + 4, symbol_value(&image, b"foo"), symbol_value(&image, b"counter")] {
        let mut bad = image.clone();
        bad[pos] ^= 1;
        assert!(matches!(check(&bad), Err(Error::Contradiction(_))));
    }
    assert!(matches!(check(&image[..image.len() - 1]), Err(Error::Contradiction(_))));
    assert!(matches!(check(&link(dir.path(), &ORDER, 0x400000, true)), Err(Error::Contradiction(_))));

    // Ordering within a relocation table is immaterial. Two rows owning
    // the same bytes must still fail after sorting by field offset.
    let mut caller = inputs[0].to_vec();
    let rela = offset(&caller, b".rela.text");
    let inspect = |obj: &[u8]| validate(&Options::default(), &[obj, inputs[1], inputs[2]], &image);
    caller[rela..rela + 48].rotate_left(24);
    assert_eq!(inspect(&caller).unwrap(), check(&image).unwrap());
    caller.copy_within(rela + 24..rela + 48, rela);
    assert!(
        matches!(inspect(&caller), Err(Error::Unsupported(s)) if s.contains("overlapping or out-of-bounds relocation"))
    );
    assert!(matches!(inspect(&caller[..30]), Err(Error::Unsupported(_))));
}

#[test]
fn command_line_distinguishes_verdicts_from_usage_and_io_errors() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let mut inputs = objects(dir, CALLER);
    let image = link(dir, &ORDER, 0x400000, true);
    let text = format!("{:#x}", word(&image, section(&image, b".text") + 16));
    let data = format!("{:#x}", word(&image, section(&image, b".data") + 16));
    let check = |args: &[&str], expected| {
        run(dir, Command::new(env!("CARGO_BIN_EXE_bald-validate")).args(args).args(ORDER), expected)
    };
    check(&["--stripped", "--text", &text, "--data", &data, "out"], 0);
    check(&["out"], 1);
    check(&["--stripped", "--reserved", "out"], 1);
    check(&["--stripped", "missing"], 3);
    run(dir, &mut Command::new(env!("CARGO_BIN_EXE_bald-validate")), 3);
    let info = offset(&inputs[0], b".rela.text") + 8;
    inputs[0][info..info + 4].copy_from_slice(&0xffu32.to_le_bytes());
    fs::write(dir.join(ORDER[0]), &inputs[0]).unwrap();
    check(&["--stripped", "out"], 2);
}

#[test]
fn structured_verdict_distinguishes_evidence_from_output_and_balances_loads() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    objects(dir, CALLER);
    let mut image = link(dir, &ORDER, 0x400000, false);
    let report = |args: &[&str], code, status: &str| {
        let result = Command::new(env!("CARGO_BIN_EXE_bald-validate"))
            .current_dir(dir)
            .arg("--json")
            .args(args)
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(code), "{result:?}");
        assert!(result.stderr.is_empty(), "{result:?}");
        let record: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
        assert_eq!(record["schema"], "bald.validate.v1");
        assert_eq!(record["status"], status, "{record}");
        assert_eq!(record["exit_code"], code);
        assert_eq!(record["counts"].is_object(), code == 0);
        assert_eq!(record["first_failure"].is_null(), code == 0);
        if code != 0 {
            assert!(record["established"].as_array().unwrap().is_empty());
        }
        record
    };
    let args = ["out", ORDER[0], ORDER[1], ORDER[2]];
    let record = report(&args, 0, "verified");
    assert_eq!(record["required"], record["established"]);
    assert_eq!(record["counts"]["relocation_fields"], 8);
    let histogram = record["observed"]["selected_inputs"]["allocated_relocations"].as_object().unwrap();
    assert_eq!(histogram.len(), 6);
    for (kind, count) in histogram {
        assert_eq!(record["counts"]["checked_relocations"][kind]["field"], *count);
    }
    assert_eq!(histogram.values().map(|n| n.as_u64().unwrap()).sum::<u64>(), 8);
    let loads = record["observed"]["loads"].as_array().unwrap();
    assert!(loads.len() >= 3);
    for load in loads {
        let used = ["header_bytes", "section_bytes", "zero_fill_bytes", "file_gap_bytes", "zero_gap_bytes"]
            .map(|key| load[key].as_u64().unwrap());
        assert_eq!(load["memory_bytes"], used.iter().sum::<u64>());
    }
    let pos = offset(&image, b".text") + 1;
    image[pos] ^= 8;
    fs::write(dir.join("out"), image).unwrap();
    let bad = report(&args, 1, "contradiction");
    for part in ["expected target", "found bytes", "(target 0x", "symbol \"foo\"", "definition input 2"] {
        assert!(bad["first_failure"].as_str().unwrap().contains(part), "{bad}");
    }
    assert_eq!(bad["replay_argv"][1], "--json");
    report(&["--invocation", "ld", "--unknown-validation-option"], 2, "unsupported");
    report(&["--stripped"], 3, "usage");
    fs::write(dir.join(ORDER[0]), b"truncated").unwrap();
    assert_eq!(report(&args, 2, "invalid_input")["malformed_input"], 0);
    let pin = "a".repeat(64);
    let missing =
        report(&["--replay-capture", "end", &pin, "--after", "prior", &pin], 3, "missing_or_invalid_evidence");
    assert_eq!(missing["planned_links"], 2);
    assert_eq!(missing["verified_links"], 0);
    assert_eq!(missing["failed_capture"], 1);
}
