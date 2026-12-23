#![cfg(target_os = "linux")]
//! Option values GNU ld 2.44 or ld.lld 23 refuses or warns about, which a
//! link must not take in silence.
use bald_test_support_base::elf_core::TestDir;

const START: &str = ".globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n";

fn start() -> Option<TestDir> {
    let mut t = TestDir::x86_64()?;
    t.add_source("t.s", START);
    Some(t)
}

fn link(t: &TestDir, flavor: &str, options: &[&str]) -> (bool, String) {
    let (_, output) = t.link(&[&["-flavor", flavor], options].concat());
    (output.status.success(), String::from_utf8_lossy(&output.stderr).into_owned())
}

fn fails(t: &TestDir, flavor: &str, options: &[&str], message: &str) {
    let (linked, stderr) = link(t, flavor, options);
    assert!(!linked && stderr.contains(message), "{flavor} {options:?}: {stderr}");
}

fn warns(t: &TestDir, flavor: &str, options: &[&str], message: &str) {
    let (linked, stderr) = link(t, flavor, options);
    assert!(linked && stderr.contains(message), "{flavor} {options:?}: {stderr}");
}

fn quiet(t: &TestDir, flavor: &str, options: &[&str]) {
    let (linked, stderr) = link(t, flavor, options);
    assert!(linked && stderr.is_empty(), "{flavor} {options:?}: {stderr}");
}

#[test]
fn lld_checks_lto_values_without_ir() {
    let Some(t) = start() else { return };
    for (option, message) in [
        ("--plugin-opt=thinlto-object-suffix-replace=a", "expects 'old;new' format, but got a"),
        ("-plugin-opt=opt-remarks-hotness-threshold=x", "invalid argument 'x'"),
        ("--lto-basic-block-sections=missing.txt", "cannot open missing.txt"),
    ] {
        fails(&t, "ld.lld", &[option], message);
    }
    let list = format!("--lto-basic-block-sections={}", t.write("list.txt", "!f\n").display());
    for option in ["--plugin-opt=thinlto-object-suffix-replace=a;b", "--lto-basic-block-sections=all", list.as_str()] {
        quiet(&t, "ld.lld", &[option]);
    }
}

#[test]
fn lld_takes_an_entry_number_past_64_bits_for_a_symbol() {
    let Some(t) = start() else { return };
    for entry in ["99999999999999999999", "0x1ffffffffffffffff"] {
        for kind in [&[][..], &["-shared"], &["-r"]] {
            let options = [&["-e", entry], kind].concat();
            let message = format!("cannot find entry symbol {entry}; not setting start address");
            warns(&t, "ld.lld", &options, &message);
        }
    }
    quiet(&t, "ld.lld", &["-e", "0xffffffffffffffff"]);
    quiet(&t, "ld.bfd", &["-e", "99999999999999999999"]);
}

#[test]
fn lld_refuses_bare_z_keys() {
    let Some(t) = start() else { return };
    fails(&t, "ld.lld", &["-z", "start-stop-visibility"], "unknown -z start-stop-visibility= value: ");
    fails(&t, "ld.lld", &["-z", "memtag-mode"], "unknown -z memtag-mode= value: ");
    fails(&t, "ld.lld", &["-z", "dead-reloc-in-nonalloc"], "expected <section_glob>=<value>");
    warns(&t, "ld.bfd", &["-z", "start-stop-visibility"], "-z start-stop-visibility ignored");
}

#[test]
fn gnu_stub_group_sizes_are_numbers() {
    let Some(t) = start() else { return };
    for options in [&["--stub-group-size=x"][..], &["--stub-group-size=5x"], &["--stub-group-size", "x"]] {
        fails(&t, "ld.bfd", options, "invalid number");
    }
    quiet(&t, "ld.bfd", &["--stub-group-size=-0x1000"]);
}
