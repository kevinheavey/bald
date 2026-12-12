#![cfg(target_os = "linux")]
//! GNU ld keeps a weak default version (`bar@@V1`) read after an earlier
//! file's plain `bar` as its own definition, and hides the plain one when
//! the version script names `bar` in V1.
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;
use std::process::Command;

#[test]
fn a_later_weak_default_keeps_its_own_body() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let plain = t.obj("plain.c", "int bar(void) { return 3; }\n", &["-fPIC"]);
    let versioned = t.obj(
        "ver.c",
        "__attribute__((weak)) int bar_v1(void) { return 2; }\n__asm__(\".symver bar_v1,bar@@V1\");\n",
        &["-fPIC"],
    );
    let map = write_fixture(t.path("v.map"), "V1 { global: bar; };\n");
    let library = t.path("libbar.so");
    Command::new(bald_bfd_executable())
        .env("BALD_CACHE", "0")
        .args(["-flavor", "ld.bfd", "-shared"])
        .arg(format!("--version-script={}", map.display()))
        .args([&plain, &versioned])
        .arg("-o")
        .arg(&library)
        .checked_output();
    let symbols = readelf_stdout(&["--dyn-syms", "-W"], &library);
    let value = |name: &str| {
        symbols
            .lines()
            .find(|line| line.ends_with(&format!(" {name}")))
            .map(|line| line.split_whitespace().nth(1).unwrap().to_owned())
    };
    assert!(value("bar@@V1").is_some(), "{symbols}");
    assert_eq!(value("bar@@V1"), value("bar_v1"), "{symbols}");
    assert!(value("bar").is_none(), "the plain bar is hidden:\n{symbols}");
}
