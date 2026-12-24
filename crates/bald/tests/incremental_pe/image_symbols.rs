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

/// GNU ld lists a label of the assembler's (storage class 6) as a local, and
/// LLD does not, nor a static function that has an auxiliary record.
#[test]
fn a_patched_object_keeps_the_locals_a_full_link_lists() {
    let gcc = "x86_64-w64-mingw32-gcc";
    bald_test_support_host_tools::skip_unless!(tools() && has(gcc) && has("llvm-nm"));
    let t = bald_test_support_pe::pe::P::new();
    for (flavor, listed) in [("ld.bfd", &["entry", "label", "local"][..]), ("ld.lld", &["entry"])] {
        // The label moves in a function of one size, then of another.
        for (step, (before, after)) in [(1, 900), (2, 899), (900, 1), (1, 40)].into_iter().enumerate() {
            let source = format!(
                ".def local; .scl 3; .type 32; .endef\n.text\nlocal: ret\n.globl entry\nentry: call local\n\
                 .fill {before}, 1, 0x90\nlabel: .fill {after}, 1, 0x90\nret\n"
            );
            std::fs::write(t.path("edited.s"), source).unwrap();
            output_ok(command_in(gcc, t.path("")).args(["-c", "edited.s"]), gcc);
            let [warm, fresh] = [("warm.exe", t.path(flavor)), ("fresh.exe", "0".into())].map(|(image, cache)| {
                let mut link = command_in(bald_executable(), t.path(""));
                link.args(["-flavor", flavor, "--no-fork", "--stats", "--incremental", "-m", "i386pep"])
                    .args(["-e", "entry", "-o", image, "edited.o"])
                    .env("BALD_CACHE", cache);
                let log = String::from_utf8(output_ok(&mut link, flavor).stderr).unwrap();
                assert!(step == 0 || image == "fresh.exe" || log.contains("patch-link"), "{flavor} {step}: {log}");
                let nm = output_ok(command_in("llvm-nm", t.path("")).arg(image), "llvm-nm");
                let symbols = String::from_utf8(nm.stdout).unwrap();
                let rows = symbols.lines().filter_map(|line| line.split_once(' '));
                let row = |name: &str| rows.clone().find(|(_, kind)| kind[2..] == *name);
                let entry = u64::from_str_radix(row("entry").unwrap().0, 16).unwrap();
                let place = |at: &str| i64::try_from(u64::from_str_radix(at, 16).unwrap()).unwrap() - entry as i64;
                ["entry", "label", "local"].map(|name| row(name).map(|(at, _)| (name, place(at))))
            });
            assert_eq!(warm, fresh, "{flavor} {step}");
            let names: Vec<_> = fresh.iter().flatten().map(|row| row.0).collect();
            assert_eq!(names, listed, "{flavor}");
        }
    }
}
