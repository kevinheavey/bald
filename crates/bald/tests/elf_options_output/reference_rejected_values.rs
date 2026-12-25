#![cfg(target_os = "linux")]
//! Option values GNU ld 2.44 or ld.lld 23 refuses or warns about, which a
//! link must not take in silence.
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::llvm_mc_relative;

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
fn lld_names_call_graph_symbols_it_cannot_place() {
    let Some(mut t) = start() else { return };
    t.add_source(
        "u.s",
        ".globl absolute\nabsolute = 5\n.weak undefined\n.quad undefined\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let graph = t.write("graph.txt", "_start missing 1\nabsolute _start 1\nundefined _start 1\n_start _start 1\n");
    let file = format!("--call-graph-ordering-file={}", graph.display());
    let (linked, stderr) = link(&t, "ld.lld", &[&file]);
    assert!(linked, "{stderr}");
    for warning in [
        "no such symbol: missing",
        "unable to order absolute symbol: absolute",
        "unable to order undefined symbol: undefined",
    ] {
        assert_eq!(stderr.matches(warning).count(), 1, "{warning}: {stderr}");
    }
    assert_eq!(stderr.lines().count(), 3, "{stderr}");
    quiet(&t, "ld.lld", &[&file, "--no-warn-symbol-ordering"]);
}

#[test]
fn gnu_warns_about_unaligned_built_in_segment_addresses() {
    let Some(t) = start() else { return };
    for (option, segment) in [("-Tldata-segment=3", "ldata"), ("-Trodata-segment=0x1100", "rodata")] {
        let message = format!("address of `{segment}-segment' isn't multiple of maximum page size");
        warns(&t, "ld.bfd", &["-shared", option], &message);
        quiet(&t, "ld.bfd", &["-r", option]);
    }
    quiet(&t, "ld.bfd", &["-shared", "-Tldata-segment=0x800000"]);
    quiet(&t, "ld.bfd", &["-shared", "-z", "noseparate-code", "-Trodata-segment=0x1100"]);
}

#[test]
fn gnu_stub_group_sizes_are_numbers() {
    let Some(t) = start() else { return };
    for options in [&["--stub-group-size=x"][..], &["--stub-group-size=5x"], &["--stub-group-size", "x"]] {
        fails(&t, "ld.bfd", options, "invalid number");
    }
    quiet(&t, "ld.bfd", &["--stub-group-size=-0x1000"]);
}

#[test]
fn gnu_raw_images_take_no_shared_library() {
    let Some(mut t) = start() else { return };
    let library = t.path("libf.so");
    t.link_ok(&["-shared", "-o", library.to_str().unwrap()]);
    t.objects.push(library);
    for format in ["binary", "srec", "ihex"] {
        fails(&t, "ld.bfd", &["--oformat", format], "libf.so: ");
    }
    quiet(&t, "ld.bfd", &[]);
}

#[test]
fn aarch64_options_that_do_not_apply_are_reported() {
    let Some(mut t) = TestDir::with_tools(&["llvm-mc"]) else { return };
    let dir = t.path("x").parent().unwrap().to_owned();
    let object = llvm_mc_relative(&dir, "aarch64-linux-gnu", &[], "a.s", ".globl _start\n_start: ret\n");
    t.objects.push(dir.join(object));
    warns(&t, "ld.bfd", &["-z", "retpolineplt"], "-z retpolineplt ignored");
    let conflict = "--execute-only and --no-rosegment cannot be used together";
    fails(&t, "ld.lld", &["--execute-only", "--no-rosegment"], conflict);
}

#[test]
fn gnu_import_libraries_need_an_entry_function() {
    let Some(mut t) = TestDir::with_tools(&["llvm-mc"]) else { return };
    let dir = t.path("x").parent().unwrap().to_owned();
    let object = llvm_mc_relative(&dir, "thumbv8m.main-none-eabi", &[], "a.s", ".globl _start\n_start: bx lr\n");
    t.objects.push(dir.join(object));
    let library = format!("--out-implib={}", t.path("lib.o").display());
    fails(&t, "ld.bfd", &["--cmse-implib", &library], "no symbol found for import library");
    assert!(link(&t, "ld.lld", &["--cmse-implib", &library]).0);
}

#[test]
fn gnu_explains_missing_static_libraries_and_overridden_strips() {
    let Some(t) = start() else { return };
    let hint = "have you installed the static version of the absent library ?";
    for options in [&["-Bstatic", "-labsent"][..], &["-static", "-labsent"]] {
        fails(&t, "ld.bfd", options, hint);
    }
    let (_, stderr) = link(&t, "ld.bfd", &["-labsent"]);
    assert!(stderr.contains("cannot find -labsent") && !stderr.contains(hint), "{stderr}");

    let list = t.path("keep");
    std::fs::write(&list, "_start\n").unwrap();
    let list = format!("--retain-symbols-file={}", list.display());
    warns(&t, "ld.bfd", &["-s", &list], "--retain-symbols-file' overrides `-s' and `-S'");
    quiet(&t, "ld.bfd", &[&list, "-s"]);
}
