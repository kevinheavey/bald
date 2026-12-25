#![cfg(target_os = "linux")]
use bald_test_support_drivers::{CheckedCommand, bald_link, command_in, write_fixture};
use std::process::Command;

use bald_test_support_base::elf_core::TestDir;

/// Two compiler-generated functions, the second 32-byte aligned, so the
/// linker pads between their input sections (`-ffunction-sections`).
const SOURCE: &str = "int first(void) { return 0; }\n__attribute__((aligned(32))) int second(void) { return 1; }\n";

fn run_ok(command: &mut Command, what: &str) {
    command.checked_as(what);
}

/// Compile `SOURCE` with `compiler` and `flags` into `name`.
fn compile(t: &TestDir, compiler: &str, flags: &[&str], name: &str) -> bool {
    t.write("p.c", SOURCE);
    command_in(compiler, t.path(""))
        .args(flags)
        .args(["-O2", "-ffunction-sections", "-fno-asynchronous-unwind-tables", "-fno-unwind-tables"])
        .args(["-c", "p.c", "-o", name])
        .output()
        .is_ok_and(|o| o.status.success())
}

fn text_of(t: &TestDir, personality: &str, args: &[&str]) -> Vec<u8> {
    let ld = bald_link(t, personality);
    run_ok(Command::new(&ld).env("BALD_CACHE", "0").current_dir(t.path("")).args(args), "bald");
    let out = args.iter().skip_while(|&&a| a != "-o").nth(1).expect("-o");
    run_ok(
        command_in("llvm-objcopy", t.path("")).args(["-O", "binary", "--only-section=.text", out, "text.bin"]),
        "llvm-objcopy",
    );
    std::fs::read(t.path("text.bin")).unwrap()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect::<Vec<_>>().join(" ")
}

/// LLD fills the gaps between input sections of an executable output section
/// with the target's trap instruction (`TargetInfo::trapInstr`): `tw 31,0,0`
/// (`7fe00008`) on ppc64, `d4d4d4d4` on ARM (and `break 0` on LoongArch, `07
/// 07` on s390x). Code that runs into the padding keeps going instead of
/// trapping at once, and the bytes differ from LLD 23's output.
#[test]
fn lld_non_x86_code_padding_is_the_target_trap() {
    let Some(t) = TestDir::requiring(&["clang", "llvm-objcopy"], "clang or llvm-objcopy is missing") else {
        return;
    };
    let mut failures = Vec::new();
    for (target, object, first_len, trap) in [
        ("powerpc64le-linux-gnu", "ppc.o", 8, [0x08, 0x00, 0xe0, 0x7f]),
        ("armv7a-linux-gnueabihf", "arm.o", 8, [0xd4, 0xd4, 0xd4, 0xd4]),
    ] {
        if !compile(&t, "clang", &[&format!("--target={target}")], object) {
            eprintln!("skipping: {target}: clang cannot compile for it");
            continue;
        }
        let out = format!("{object}.elf");
        let text = text_of(&t, "ld.lld", &["-static", "-e", "first", object, "-o", &out]);
        // clang's ppc64 `first` input section ends with a 12-byte zeroed
        // traceback table, so its padding starts at offset 20.
        let (from, expected) = if target.starts_with("powerpc64") {
            (20, trap.repeat(3))
        } else {
            (first_len, trap.repeat((32 - first_len) / 4))
        };
        if hex(&text[from..32]) != hex(&expected) {
            failures.push(format!("{target}: padding {} (LLD: {})", hex(&text[from..32]), hex(&expected)));
        }
    }
    assert!(failures.is_empty(), "LLD pads code with the target trap instruction: {failures:?}");
}

/// LLD fills an input gap before script data overwrites part of it. The
/// surviving trap bytes retain the original gap's phase on reused outputs too.
#[test]
fn lld_code_padding_keeps_phase_under_script_data_and_output_reuse() {
    let Some(t) =
        TestDir::requiring(&["clang", "llvm-objcopy", "llvm-nm"], "clang, llvm-objcopy or llvm-nm is missing")
    else {
        return;
    };
    write_fixture(
        t.path("phase.s"),
        ".section .text.a,\"ax\"\n.globl first\nfirst:\n.byte 0xa1,0xa1,0xa1,0xa1,0xa1\n.section .text.b,\"ax\"\n.p2align 5\n.globl second\nsecond:\n.byte 0xb1\n",
    );
    run_ok(
        Command::new("clang")
            .args(["--target=powerpc-linux-gnu", "-c"])
            .input_output(t.path("phase.s"), t.path("phase.o")),
        "compile real PPC32 gap fixture",
    );
    for (script, overlay) in [
        ("SECTIONS { .text : { *(.text.a) marker = .; BYTE(0x77); . = ALIGN(32); *(.text.b) } }", &[0x77][..]),
        (
            "SECTIONS { .text : { *(.text.a) marker = .; BYTE(0x77); SHORT(0x6655); . = ALIGN(32); *(.text.b) } }",
            &[0x77, 0x66, 0x55][..],
        ),
    ] {
        write_fixture(t.path("phase.ld"), script);
        for incremental in [false, true] {
            for threads in ["--threads=1", "--threads=4"] {
                let mut args = vec![
                    "--no-fork",
                    threads,
                    "-static",
                    "-e",
                    "first",
                    "-T",
                    "phase.ld",
                    "phase.o",
                    "-o",
                    "phase.elf",
                ];
                if incremental {
                    args.push("--incremental");
                }
                for _ in 0..3 {
                    let text = text_of(&t, "ld.lld", &args);
                    let table = Command::new("llvm-nm").arg("--numeric-sort").arg(t.path("phase.elf")).checked_output();
                    let table = String::from_utf8(table.stdout).unwrap();
                    let symbol = |name: &str| {
                        let row = table.lines().find(|row| row.split_whitespace().last() == Some(name)).unwrap();
                        usize::from_str_radix(row.split_whitespace().next().unwrap(), 16).unwrap()
                    };
                    let first = symbol("first");
                    let marker = symbol("marker") - first;
                    let second = symbol("second") - first;
                    // --incremental reserves a 64-byte first input slot.
                    // LLD has no equivalent mode; qualify its geometry and
                    // fresh/reused consistency separately from LLD parity.
                    assert_eq!((marker, second), if incremental { (64, 96) } else { (5, 32) });
                    assert_eq!(&text[..5], &[0xa1; 5]);
                    assert_eq!(&text[marker..marker + overlay.len()], overlay);
                    assert_eq!(text[second], 0xb1);
                    let mut expected = vec![0xa1u8; 5];
                    expected.extend([0x7f, 0xe0, 0x00, 0x08].into_iter().cycle().take(second - 5));
                    expected[marker..marker + overlay.len()].copy_from_slice(overlay);
                    expected.push(0xb1);
                    assert_eq!(
                        &text[..expected.len()],
                        expected,
                        "script={script} incremental={incremental} {threads}"
                    );
                }
            }
        }
    }
}

/// `--incremental` leaves each function room, and its no-ops restart at the room's end. Over an existing output they
/// did not where a GNU script moves the location counter in the section, so one link gave two images and build IDs.
#[test]
fn a_gnu_script_gives_the_same_padding_and_build_id_over_an_existing_output() {
    let Some(t) = TestDir::requiring(&["gcc"], "gcc is missing") else {
        return;
    };
    if !cfg!(target_arch = "x86_64") || !compile(&t, "gcc", &["-fcf-protection=none"], "a.o") {
        return;
    }
    for script in [
        "SECTIONS { .text : { *(.text*) . = . + 0x300; } .note.gnu.build-id : { *(.note.gnu.build-id) } }",
        "SECTIONS { .text : { *(.text.first) BYTE(1); . = ALIGN(512); *(.text*) } .n : { *(.note.gnu.build-id) } }",
    ] {
        write_fixture(t.path("s.ld"), script);
        for option in ["--incremental", "--no-incremental"] {
            let link = |out: &str| {
                let args = ["--no-fork", "--build-id", option, "-e", "first", "-T", "s.ld", "a.o", "-o", out];
                let ld = bald_link(&t, "ld.bfd");
                run_ok(Command::new(&ld).env("BALD_CACHE", "0").current_dir(t.path("")).args(args), "bald");
                std::fs::read(t.path(out)).unwrap()
            };
            let _ = std::fs::remove_file(t.path("fresh"));
            let fresh = link("fresh");
            let mut old = std::fs::metadata(t.path("fresh")).unwrap().permissions();
            write_fixture(t.path("over"), vec![0xff; fresh.len()]);
            std::os::unix::fs::PermissionsExt::set_mode(&mut old, 0o755);
            std::fs::set_permissions(t.path("over"), old).unwrap();
            assert!(link("over") == fresh, "{option} {script}");
        }
    }
}
