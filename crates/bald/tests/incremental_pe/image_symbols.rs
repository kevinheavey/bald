use crate::common_providers::{FixtureInputs, TARGETS};
use bald_test_support_base::{bald_executable, elf_core::output_ok};
use bald_test_support_drivers::command_in;
use bald_test_support_pe::pe::{has, tools};
use std::process::Command;

/// An auto-imported variable has a PDB public at its import slot, but only its
/// `__imp_` name is in the image's COFF symbol table. A patch must keep it so.
#[test]
fn a_patch_leaves_names_of_the_pdb_out_of_the_image() {
    bald_test_support_host_tools::skip_unless!(tools() && has("llvm-dlltool") && has("llvm-nm"));
    for target in &TARGETS {
        let inputs = FixtureInputs::new(target);
        let fixture = inputs.fixture();
        let link = |prefix: &str| {
            let output = Command::new(bald_executable())
                .args(bald_test_support_incremental::SERIAL_STATS)
                .args(["--enable-auto-import", "/debug", "/debug:symtab"])
                .args(crate::support::RETAIN_INPUTS)
                .arg(format!("/machine:{}", target.machine))
                .arg(format!("/out:{}", fixture.exe(prefix).display()))
                .arg(format!("/pdb:{}", fixture.path(&format!("{prefix}.pdb")).display()))
                .args(["consumer.obj", "unchanged.obj", "provider.lib"].map(|name| fixture.path(name)))
                .env("BALD_CACHE", fixture.path(&format!("{prefix}.cache")))
                .output()
                .unwrap();
            let log = String::from_utf8_lossy(&output.stderr).into_owned();
            assert!(output.status.success(), "{}: {log}", target.target);
            log
        };
        let names = |prefix: &str| {
            let mut nm = command_in("llvm-nm", fixture.path(""));
            let output = output_ok(nm.args(["--just-symbol-name", &format!("{prefix}.exe")]), "llvm-nm");
            let mut names: Vec<_> =
                std::str::from_utf8(&output.stdout).unwrap().lines().map(|name| name.trim().to_owned()).collect();
            names.sort_unstable();
            names
        };
        fixture.compile_unchanged();
        fixture.compile_consumer(target.base, ".long 1\n");
        link("warm");
        fixture.compile_consumer(target.base, ".long 2\n");
        let log = link("warm");
        assert!(log.contains("patch-link:"), "{}: {log}", target.target);
        link("fresh");
        let warm = names("warm");
        assert!(warm.contains(&format!("__imp_{}", target.base)), "{warm:?}");
        assert_eq!(warm, names("fresh"), "{}", target.target);
    }
}
