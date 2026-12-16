//! A debug record of COMDAT data whose kept copy comes from another object
//! describes that copy, as in lld-link, rather than vanishing with the
//! discarded one: an inline function's static, kept from an object built
//! without debug information.

use bald_test_support_pe::pe::{P, bald_msvc, lld_link, run};
use std::process::Command;

fn data_globals(pdb: &std::path::Path) -> Vec<String> {
    let dump = run(Command::new("llvm-pdbutil").args(["dump", "--globals"]).arg(pdb));
    let lines: Vec<&str> = dump.lines().map(str::trim).collect();
    lines
        .windows(2)
        .filter(|pair| pair[0].contains("S_GDATA32"))
        .map(|pair| format!("{} {}", pair[0].split('`').nth(1).unwrap_or(""), pair[1]))
        .collect()
}

#[test]
fn comdat_data_kept_from_another_object_keeps_its_debug_record() {
    let Some(p) = P::requiring(&["llvm-pdbutil"], "llvm-pdbutil unavailable") else { return };
    std::fs::write(p.path("h.h"), "inline int &counter() { static int c = 100; return ++c, c; }\n").unwrap();
    let plain = p.cc_flags(
        "x86_64-windows-msvc",
        "i1.cpp",
        "#include \"h.h\"\nint use1() { return counter(); }\n",
        &["-O2", "-xc++"],
    );
    let debug = p.cc_flags(
        "x86_64-windows-msvc",
        "i2.cpp",
        "#include \"h.h\"\nint use1();\nextern \"C\" int mainCRTStartup() { return counter() + use1(); }\n",
        &["-O0", "-g", "-gcodeview", "-xc++"],
    );
    let mut globals = Vec::new();
    for (name, mut command) in [
        ("bald", bald_msvc("mainCRTStartup", &p.path("bald.exe"))),
        ("lld", lld_link("mainCRTStartup", &p.path("lld.exe"))),
    ] {
        command.args(["/debug", "/incremental:no"]).arg(format!("/pdb:{}", p.path(&format!("{name}.pdb")).display()));
        run(command.arg(&plain).arg(&debug).env("BALD_CACHE", "0"));
        globals.push(data_globals(&p.path(&format!("{name}.pdb"))));
    }
    assert!(globals[0].iter().any(|global| global.starts_with("c ")), "{:?}", globals[0]);
    assert_eq!(globals[0], globals[1]);
}
