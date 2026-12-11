//! pe-compile.exp

use crate::support::{I386, X64, fixtures, setup};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_pe::pe::{has, pe_section_bytes, run};
use std::fs;
use std::process::Command;

#[test]
fn version_script_output_def() {
    let Some(t) = setup() else { return };
    for target in [I386, X64] {
        let obj = t.path(&format!("version-{}.obj", target.emulation));
        run(Command::new("clang")
            .arg(format!("--target={}", target.triple))
            .args(["-std=gnu17", "-c"])
            .arg(fixtures("vers-script-dll.c"))
            .arg("-o")
            .arg(&obj));
        for case in 1..=4 {
            let output = t.path("version.dll");
            let def = t.path(&format!("version-{}-{case}.def", target.emulation));
            run(target
                .link("0", &output)
                .args(["--shared", "--version-script"])
                .arg(fixtures(&format!("vers-script-{case}.ver")))
                .arg("--output-def")
                .arg(&def)
                .arg(&obj));

            // Preserve ordering, names and ordinals, allowing whitespace and
            // Bald's optional DLL header ahead of the export records.
            let actual = fs::read_to_string(def).unwrap();
            let expected = fs::read_to_string(fixtures(&format!("vers-script-{case}.d"))).unwrap();
            assert_eq!(exports(&actual), exports(&expected), "case {case}, {}", target.triple);
        }
    }
}

fn exports(definition: &str) -> Vec<&str> {
    definition.lines().skip_while(|line| line.trim() != "EXPORTS").skip(1).map(str::trim).collect()
}

#[test]
fn basefile_secrel() {
    let Some(t) = setup() else { return };
    let source = fs::read_to_string(fixtures("basefile1.s")).unwrap();
    for target in [I386, X64] {
        let obj = t.cc_target(target.triple, "basefile.s", &source);
        let image = t.path("basefile.dll");
        let base = t.path("basefile.base");
        run(target.link("start", &image).args(["--dll", "--export-all-symbols", "--base-file"]).arg(&base).arg(obj));
        assert_eq!(Le::get_at::<u32>(&pe_section_bytes(&image, b".data"), 4), 8);
        assert_eq!(fs::metadata(base).unwrap().len(), 0, "{}", target.triple);
    }
}

#[test]
fn aligned_common() {
    let Some(t) = setup() else { return };
    if !has("llvm-nm") {
        eprintln!("skipping: llvm-nm is required");
        return;
    }
    for target in [I386, X64] {
        for case in 1..=4 {
            let obj = t.path("common.obj");
            run(Command::new("clang")
                .arg(format!("--target={}", target.triple))
                .args(["-std=gnu17", "-fcommon", "-c"])
                .arg(fixtures(&format!("aligncomm-{case}.c")))
                .arg("-o")
                .arg(&obj));
            let image = t.path("common.exe");
            run(target.link(&format!("{}main", target.prefix), &image).arg(&obj));
            let symbols = run(Command::new("llvm-nm").arg(&image));
            let expected = format!("{}r", target.prefix);
            let (address, kind, _) = symbols
                .lines()
                .find_map(|line| {
                    let mut fields = line.split_whitespace();
                    let address = fields.next()?;
                    let kind = fields.next()?;
                    let name = fields.next()?;
                    (name == expected).then_some((address, kind, name))
                })
                .unwrap_or_else(|| panic!("missing {expected} in {symbols}"));
            assert_eq!(kind, "B");
            assert_eq!(u64::from_str_radix(address, 16).unwrap() % 16, 0, "case {case}, {}", target.triple);
        }
    }
}
