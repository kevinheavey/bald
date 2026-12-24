#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
//! `-fdebug-types-section` puts each type in a COMDAT group.
use crate::support::gnu_dir;
use bald_test_support_base::bald_as;
use bald_test_support_base::elf_tools::available;
use bald_test_support_host_tools::skip_unless;
use std::path::Path;
use std::process::Command;

fn run(dir: &Path, program: &str, args: &[&str]) -> String {
    let output = Command::new(program)
        .current_dir(dir)
        .env("LC_ALL", "C")
        .env("XDG_CACHE_HOME", dir.join("cache"))
        .args(args)
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{args:?}: {stderr}");
    String::from_utf8_lossy(&output.stdout).into_owned() + &stderr
}

/// Another object keeps its copy of a type that an edited one has too: a
/// patch adds none, before or after an edit of the bytes alone.
#[test]
fn an_edit_adds_no_second_copy_of_a_type() {
    skip_unless!(available("g++") && available("readelf"), "skipping: g++ or readelf not available");
    let temp = gnu_dir();
    let dir = temp.path();
    bald_as(dir, "ld.bfd");
    let types = "struct First { long a; char b[3]; };\nstruct Other { int a; First first; };\n";
    let compile = |name: &str, text: &str| {
        std::fs::write(dir.join(name), format!("{types}{text}")).unwrap();
        run(dir, "g++", &["-gdwarf-5", "-fdebug-types-section", "-O1", "-c", name]);
    };
    compile("main.cc", "long value();\nOther used;\nint main() { return used.first.a + value() - 1; }\n");
    let bin = format!("-B{}", dir.display());
    let link = |out: &str, more: &[&str]| {
        let inputs = [&bin, "-fuse-ld=bfd", "main.o", "value.o", "-o", out];
        let log = run(dir, "g++", &[&inputs[..], more].concat());
        assert!(Command::new(dir.join(out)).status().unwrap().success());
        let units = run(dir, "readelf", &["--debug-dump=info", out]);
        let mut types: Vec<String> =
            units.lines().filter(|line| line.contains("Signature:")).map(|line| line.trim().to_owned()).collect();
        types.sort();
        (log, types)
    };
    let mut patched = 0;
    for (value, more) in [(1, ""), (2, ""), (3, ""), (3, "struct Third { Other o[2]; } third;\n"), (4, "")] {
        let value =
            format!("{more}Other mine;\nlong value() {{ volatile long x = {value}; return x - {value} + 1; }}\n");
        compile("value.cc", &value);
        let (log, types) = link("out", &["-Wl,--incremental,--stats"]);
        patched += usize::from(log.contains("re-place: 1 objects") || log.contains("patched in place"));
        assert!(!types.is_empty());
        assert_eq!(types, link("fresh", &[]).1, "{value}");
    }
    assert!(patched > 0);
}
