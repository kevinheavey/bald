//! Debug sections that Bald wrote differently from GNU ld 2.44 and LLD 23,
//! found in a seventh CLI audit. These are regression tests for open bugs:
//! each fails until its bug is fixed.
#![cfg(target_os = "linux")]

use bald_test_support_base::bald_as;
use bald_test_support_host_tools::skip_unless;
use std::path::Path;
use std::process::Command;

fn have(tools: &[&str]) -> bool {
    let missing = tools.iter().find(|tool| Command::new(tool).arg("--version").output().is_err());
    if let Some(tool) = missing {
        eprintln!("skipping: {tool} not installed");
    }
    missing.is_none()
}

fn run(dir: &Path, program: impl AsRef<std::ffi::OsStr>, args: &[&str]) {
    let out = Command::new(program.as_ref()).current_dir(dir).env("BALD_INCREMENTAL", "0").args(args).output().unwrap();
    assert!(out.status.success(), "{:?} {args:?}: {}", program.as_ref(), String::from_utf8_lossy(&out.stderr));
}

fn stdout(dir: &Path, program: &str, args: &[&str]) -> String {
    let out = Command::new(program).current_dir(dir).args(args).output().unwrap();
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// `-r` of an object with legacy `.zdebug_*` sections: GNU ld writes the
/// decompressed strings as `.debug_str` (LLD 23 refuses the input). Bald in
/// LLD mode renamed `.zdebug_info` but kept `.zdebug_str` for the merged
/// strings, so `.debug_info` read every name as empty.
#[test]
fn relocatable_link_renames_decompressed_zdebug_strings() {
    skip_unless!(have(&["gcc", "objcopy", "llvm-dwarfdump", "readelf"]));
    let temporary = tempfile::tempdir().unwrap();
    let dir = temporary.path();
    std::fs::write(dir.join("a.c"), "int g = 5;\nint main(void) { return g; }\n").unwrap();
    run(dir, "gcc", &["-g", "-O1", "-c", "a.c", "-o", "a.o"]);
    run(dir, "objcopy", &["--compress-debug-sections=zlib-gnu", "a.o", "az.o"]);
    for flavor in ["ld.bfd", "ld.lld"] {
        run(dir, bald_as(dir, flavor), &["-r", "az.o", "-o", "r.o"]);
        let sections = stdout(dir, "readelf", &["-SW", "r.o"]);
        assert!(!sections.contains(".zdebug_str"), "{flavor}: {sections}");
        let info = stdout(dir, "llvm-dwarfdump", &["--debug-info", "r.o"]);
        assert!(info.contains("DW_AT_name\t(\"a.c\")"), "{flavor}: {info}");
    }
}

/// GNU ld's `--gc-sections` drops the debug sections of an object none of
/// whose sections survive. Under a `-T` script that does not keep
/// `.eh_frame`, that section is not kept either, so `d3.o`'s compile unit
/// goes. Bald counted `.eh_frame` as live and kept `d3.c`'s debug info.
#[test]
fn gnu_gc_drops_debug_of_objects_whose_unwind_the_script_drops() {
    skip_unless!(have(&["gcc", "llvm-dwarfdump"]));
    let temporary = tempfile::tempdir().unwrap();
    let dir = temporary.path();
    std::fs::write(
        dir.join("a.c"),
        "static int helper(int x) { return x + 1; }\nint g = 5;\nint main(void) { return helper(g); }\n",
    )
    .unwrap();
    std::fs::write(dir.join("d3.c"), "int unused_fn(int x) { return x * 9; }\nint unused_var = 4;\n").unwrap();
    run(dir, "gcc", &["-g", "-O1", "-ffunction-sections", "-c", "a.c", "-o", "a.o"]);
    run(dir, "gcc", &["-g", "-O1", "-ffunction-sections", "-fdata-sections", "-c", "d3.c", "-o", "d3.o"]);
    std::fs::write(
        dir.join("fix.lds"),
        "SECTIONS { . = 0x10000; .text : { *(.text .text.*) } .data : { *(.data) } .bss : { *(.bss) } }\n",
    )
    .unwrap();
    run(dir, bald_as(dir, "ld.bfd"), &["a.o", "d3.o", "--entry=main", "--gc-sections", "-T", "fix.lds", "-o", "out"]);
    let info = stdout(dir, "llvm-dwarfdump", &["--debug-info", "out"]);
    assert!(info.contains("(\"a.c\")"), "{info}");
    assert!(!info.contains("(\"d3.c\")"), "{info}");
}
