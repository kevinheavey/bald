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
        let mut cursor = load["vaddr"].as_u64().unwrap();
        for span in load["regions"].as_array().unwrap() {
            assert_eq!(span["vaddr"], cursor);
            assert_eq!(span["file_offset"].is_null(), span["section"] == ".bss");
            cursor += span["bytes"].as_u64().unwrap();
        }
        assert_eq!(load["memory_bytes"], cursor - load["vaddr"].as_u64().unwrap());
        let counts = load["by_kind"].as_object().unwrap();
        assert_eq!(load["memory_bytes"], counts.values().map(|n| n.as_u64().unwrap()).sum::<u64>());
        assert!(!counts.contains_key("unclassified_gap"));
    }
    // Moving .bss into .data leaves the same aggregate byte count.
    // The interval walk must report the overlap and suppress totals.
    let mut overlap = image.clone();
    let bss = section(&overlap, b".bss") + 16;
    overlap[bss..bss + 8].copy_from_slice(&(word(&image, bss) - 8).to_le_bytes());
    fs::write(dir.join("out"), overlap).unwrap();
    let bad = report(&args, 1, "contradiction");
    assert!(bad["observed"]["loads"].is_null());
    let error = bad["observed"]["load_accounting_error"].as_str().unwrap();
    assert!(error.contains("overlap") && error.contains(".bss"), "{error}");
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

#[test]
fn explicit_addresses_and_script_values_are_independent_obligations() {
    use bald_validate::validate_invocation;
    use bald_validate_invocation::capture;
    use std::ffi::OsString;
    use std::os::unix::process::CommandExt;

    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let bald = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER");
    let bss = if bald.is_some() { ".bss\n.space 16\n" } else { "" };
    let source = format!(
        ".globl _start\n.text\n_start: ret\n.data\n.quad _start\n{bss}.section .note.GNU-stack,\"\",@progbits\n"
    );
    fs::write(dir.join("input.s"), source).unwrap();
    run(dir, Command::new("as").args(["input.s", "-o", "input.o"]), 0);
    let script = r#"
        INPUT(input.o)
        text_start = ADDR(.text);
        text_end = ADDR(.text) + SIZEOF(.text);
        next_data = ALIGN(ADDR(.text) + SIZEOF(.text), 0x1000);
        data_size = SIZEOF(.data);
        ASSERT(ADDR(.data) == ALIGN(ADDR(.text) + SIZEOF(.text), 0x1000), "check pages")
    "#;
    let file = dir.join("layout.ld");
    for driver in ["ld.bfd", "ld.lld"] {
        for base in [0x500000, 0x700000] {
            fs::write(&file, script).unwrap();
            let mut argv =
                [driver, "-static", "--build-id=none", "layout.ld", "-o", "app"].map(OsString::from).to_vec();
            argv.push(format!("-Ttext={:#x}", base + 0x1000).into());
            argv.push(format!("--section-start=.data={:#x}", base + 0x2000).into());
            let mut command = if let Some(path) = &bald {
                argv.push(format!("-Tbss={:#x}", base + 0x3000).into());
                let mut command = Command::new(path);
                command.arg0(driver).args(["--no-fork", "--no-incremental"]);
                command
            } else {
                Command::new(driver)
            };
            run(dir, command.args(&argv[1..]), 0);
            argv.push("--no-incremental".into());
            let image = fs::read(dir.join("app")).unwrap();
            let request = capture(dir, &argv).unwrap();
            validate_invocation(&request, &image).unwrap();

            let reject = |args: &[OsString], bytes: &[u8], why: &str| {
                let result = validate_invocation(&capture(dir, args).unwrap(), bytes);
                assert!(matches!(&result, Err(Error::Contradiction(e)) if e.contains(why)), "{driver}: {result:?}");
            };
            for i in 6..argv.len() - 1 {
                let mut wrong = argv.clone();
                let (option, _) = argv[i].to_str().unwrap().rsplit_once('=').unwrap();
                wrong[i] = format!("{option}=0x901000").into();
                reject(&wrong, &image, "wrong requested section address");
            }
            for symbol in [b"text_end".as_slice(), b"data_size", b"next_data"] {
                let mut wrong = image.clone();
                wrong[symbol_value(&image, symbol)] ^= 1;
                reject(&argv, &wrong, "wrong script symbol");
            }
            // Preserve a legal index and the exact value, changing only whether
            // ALIGN is absolute (GNU) or relative to the text section (LLD).
            let at = symbol_value(&image, b"next_data");
            let mut wrong = image.clone();
            let other: u16 = if driver == "ld.bfd" { 1 } else { 0xfff1 };
            wrong[at - 2..at].copy_from_slice(&other.to_le_bytes());
            reject(&argv, &wrong, "wrong script symbol next_data");
            fs::write(&file, script.replace("ASSERT(ADDR(.data)", "ASSERT(ADDR(.text)")).unwrap();
            reject(&argv, &image, "script assertion failed");
            fs::write(&file, script.replace("text_end = ADDR(.text)", "text_end = ADDR(.data)")).unwrap();
            reject(&argv, &image, "wrong script symbol text_end");
        }
    }
}

#[test]
fn compiler_text_classes_priority_arrays_and_readonly_orphans() {
    use bald_validate::validate_invocation;
    use bald_validate_invocation::capture;
    use std::os::unix::process::CommandExt;
    let Some(bald) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let source = r#"
volatile int observed;
#define ROUTINE(name, section_name, val) __attribute__((section(section_name))) void name(void) { observed=val; }
ROUTINE(hot_fn,".text.hot.work",1)
ROUTINE(exit_fn,".text.exit.work",2)
ROUTINE(rare_fn,".text.unlikely.work",3)
ROUTINE(start_fn,".text.startup.work",4)
ROUTINE(cold_fn,".text.cold.work",5)
__attribute__((constructor(905))) void late_ctor(void) { observed=6; }
__attribute__((constructor(205))) void early_ctor(void) { observed=7; }
__attribute__((destructor(905))) void late_dtor(void) { observed=8; }
__attribute__((destructor(205))) void early_dtor(void) { observed=9; }
__attribute__((section("registry"))) const int reflected[] = {11,22};
void _start(void) { observed=10; }
"#;
    fs::write(dir.join("order.c"), source).unwrap();
    for compiler in ["gcc", "clang"] {
        let mut cc = Command::new(compiler);
        if compiler == "clang" {
            cc.arg("-fno-addrsig");
        }
        run(dir, cc.args(["-Os", "-ffreestanding", "-fno-pic", "-fno-asynchronous-unwind-tables", "-c", "order.c"]), 0);
        for driver in ["ld.bfd", "ld.lld"] {
            let args = [driver, "-static", "--no-fork", "--no-incremental", "--build-id=none", "order.o", "-o", "app"];
            let cmd = capture(dir, &args.map(Into::into)).unwrap();
            run(dir, Command::new(&bald).arg0(driver).args(&args[1..]), 0);
            let image = fs::read(dir.join("app")).unwrap();
            validate_invocation(&cmd, &image).unwrap();
            let address = |name| word(&image, symbol_value(&image, name));
            assert_eq!(address(b"rare_fn") < address(b"hot_fn"), driver == "ld.bfd");
            for (name, first) in [(b".init_array".as_slice(), b"early_ctor"), (b".fini_array", b"early_dtor")] {
                assert_eq!(word(&image, offset(&image, name)), address(first));
            }
            for (name, width) in [(b".init_array".as_slice(), 8), (b".fini_array", 8), (b"registry", 4)] {
                let at = offset(&image, name);
                let mut wrong = image.clone();
                wrong[at..at + 2 * width].rotate_left(width);
                assert!(matches!(validate_invocation(&cmd, &wrong), Err(Error::Contradiction(_))));
            }
            // Exchange the hot and cold bodies while retaining their addresses.
            let pos = |sym| offset(&image, b".text") + address(sym) - word(&image, section(&image, b".text") + 16);
            let hot = pos(b"hot_fn");
            let cold = pos(b"cold_fn");
            let size = |sym| word(&image, symbol_value(&image, sym) + 8);
            assert_eq!(size(b"hot_fn"), size(b"cold_fn"));
            let mut wrong = image.clone();
            for i in 0..size(b"hot_fn") {
                wrong.swap(hot + i, cold + i);
            }
            assert!(matches!(validate_invocation(&cmd, &wrong), Err(Error::Contradiction(_))));
        }
    }
}

#[test]
fn changing_only_the_static_command_changes_the_required_evidence() {
    use bald_validate::validate_invocation;
    use bald_validate_invocation::capture;
    use std::os::unix::process::CommandExt;
    let Some(bald) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("piece.s"),
        ".globl _start\n_start: ret\n.data\n.quad _start\n.section .note.GNU-stack,\"\",@progbits\n",
    )
    .unwrap();
    run(dir, Command::new("as").args(["piece.s", "-o", "piece.o"]), 0);
    for driver in ["ld.bfd", "ld.lld"] {
        let args = [driver, "-static", "--no-fork", "--no-incremental", "--build-id=none", "piece.o", "-o", "app"];
        run(dir, Command::new(&bald).arg0(driver).args(&args[1..]), 0);
        let image = fs::read(dir.join("app")).unwrap();
        let check = |flags: &str| {
            let argv: Vec<_> = args.into_iter().chain(flags.split_whitespace()).map(Into::into).collect();
            validate_invocation(&capture(dir, &argv).unwrap(), &image)
        };
        let expected = check("").unwrap();
        for flags in [
            "-m elf_x86_64 --threads=1 --stats",
            "--no-gc-sections --no-eh-frame-hdr",
            "--gc-sections --no-gc-sections",
            "-z execstack -z noexecstack",
            "--build-id --build-id=none",
            "-z relro -z now -O1",
            "--hash-style=gnu",
            "--hash-style=sysv",
            "--hash-style=both",
        ] {
            assert_eq!(check(flags).unwrap(), expected, "{driver} {flags}");
        }
        for (flags, reason) in [
            ("-s", "strip mode"),
            ("--strip-all", "strip mode"),
            ("--no-gc-sections --gc-sections", "unexplained output section"),
            ("-q", "missing retained relocation"),
            ("--emit-relocs", "missing retained relocation"),
            ("-z noexecstack -z execstack", "PT_GNU_STACK"),
            ("--build-id", "missing .note.gnu.build-id"),
            ("--build-id=sha1", "missing .note.gnu.build-id"),
        ] {
            let result = check(flags);
            assert!(
                matches!(&result, Err(Error::Contradiction(s)) if s.contains(reason)),
                "{driver} {flags}: {result:?}"
            );
        }
    }
}

#[test]
fn malformed_input_has_the_same_operand_number_before_and_after_capture() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    objects(dir, CALLER);
    link(dir, &ORDER, 0x400000, false);
    let report = |args: &[&str], status| {
        let result = Command::new(env!("CARGO_BIN_EXE_bald-validate"))
            .current_dir(dir)
            .arg("--json")
            .args(args)
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(2), "{result:?}");
        let record: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
        assert_eq!(record["status"], status, "{record}");
        record
    };
    let argv = ["-static", "--no-incremental", "-o", "out", ORDER[0], ORDER[1], ORDER[2]];
    // Write both files in a child and wait for it to exit. Otherwise a concurrent
    // test can spawn with a writable descriptor and trigger CLOSE_WRITE after prepare.
    let setup = r#"printf '\177ELFtruncated' > "$1" && printf 'test driver' > ld.bfd"#;
    run(dir, Command::new("sh").args(["-c", setup, "sh", ORDER[1]]), 0);
    let pin = bald_validate_capture::Record {
        argv: argv.map(str::to_owned).to_vec(),
        cwd: dir.to_owned(),
        environment: Default::default(),
    }
    .prepare(&dir.join("ld.bfd"))
    .unwrap()
    .seal(&dir.join("snapshot"))
    .unwrap();
    for args in [
        &["out", ORDER[0], ORDER[1], ORDER[2]][..],
        &[&["--invocation", "ld.bfd"][..], &argv].concat(),
        &["--replay-capture", "snapshot", &pin],
    ] {
        assert_eq!(report(args, "invalid_input")["malformed_input"], 1);
    }
    run(dir, Command::new("ar").args(["crS", "unindexed.a", ORDER[2]]), 0);
    let args = ["--relocatable", "out", ORDER[0], "unindexed.a"];
    assert!(report(&args, "unsupported")["malformed_input"].is_null());
    fs::write(dir.join("unindexed.a"), b"!<arch>\ndamaged").unwrap();
    assert_eq!(report(&args, "invalid_input")["malformed_input"], 1);
}

#[test]
fn failure_report_round_trips_non_utf8_path_arguments() {
    use std::os::unix::ffi::{OsStrExt, OsStringExt};
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    objects(dir, CALLER);
    link(dir, &ORDER, 0x400000, false);
    let filename = std::ffi::OsStr::from_bytes(b"\xff.o");
    fs::rename(dir.join(ORDER[0]), dir.join(filename)).unwrap();
    let run = || {
        Command::new(env!("CARGO_BIN_EXE_bald-validate"))
            .current_dir(dir)
            .args(["--json", "out"])
            .arg(filename)
            .args(&ORDER[1..])
            .output()
            .unwrap()
    };
    assert!(run().status.success());
    fs::write(dir.join(filename), b"broken").unwrap();
    let result = run();
    let report: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(report["status"], "invalid_input");
    assert!(report["replay_argv"].is_null());
    let raw: Vec<Vec<u8>> = serde_json::from_value(report["replay_argv_bytes"].clone()).unwrap();
    assert_eq!(raw[3], filename.as_bytes());
    let mut argv = raw.into_iter().map(std::ffi::OsString::from_vec);
    let again = Command::new(argv.next().unwrap()).current_dir(dir).args(argv).output().unwrap();
    assert_eq!(again.status, result.status);
    assert_eq!(again.stdout, result.stdout);
}

#[test]
fn coordinated_symbol_code_and_pointer_moves_still_obey_input_order() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut inputs = objects(dir, CALLER);
    // Give the two providers different bodies with identical extents.
    let value = offset(&inputs[1], b".text") + 1;
    assert_eq!(inputs[1][value], 42);
    inputs[1][value] = 17;
    fs::write(dir.join(ORDER[1]), &inputs[1]).unwrap();
    let [caller, weak, strong] = inputs.each_ref().map(Vec::as_slice);
    for stripped in [false, true] {
        let opts = Options { stripped, ..Options::default() };
        let first = link(dir, &ORDER, 0x400000, stripped);
        let other = link(dir, &[ORDER[0], ORDER[2], ORDER[1]], 0x400000, stripped);
        // GNU ld changes the call, pointer fields and symbol address together.
        // Neither the symbol table nor a consistency check against the new
        // code and references can distinguish the two ordered commands.
        let mut winners = Vec::new();
        for image in [&first, &other] {
            let t = offset(image, b".text");
            let target = word(image, 24) + 5 + usize::from(image[t + 1]);
            assert_eq!(word(image, offset(image, b".data")), target);
            assert_eq!(image[t + (target - word(image, 24)) + 1], 42);
            if !stripped {
                assert_eq!(word(image, symbol_value(image, b"foo")), target);
            }
            winners.push(target);
        }
        assert_ne!(winners[0], winners[1]);
        for (ordered, correct, wrong) in
            [([caller, weak, strong], &first, &other), ([caller, strong, weak], &other, &first)]
        {
            validate(&opts, &ordered, correct).unwrap();
            assert!(matches!(validate(&opts, &ordered, wrong), Err(Error::Contradiction(_))));
        }
    }
}
