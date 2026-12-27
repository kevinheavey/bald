#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
//! Exercise classification without GC, scripts or archives.
use crate::support::Dir;
use bald_test_support_drivers::command_in;

#[test]
fn gnu_marker_lookup() {
    let d = Dir::new("bald-marker-lookup");
    let name = format!("_{}1", "long".repeat(17));
    let near = format!("_{}2", "long".repeat(17));
    d.assemble("first", &format!(".section {name},\"a\"\n.byte 1,2\n"));
    d.assemble("second", &format!(".section {name},\"a\"\n.byte 3\n"));
    for count in [1, 64, 65] {
        let mut refs = String::from(".text\n.globl _start\n_start:\n");
        let mut sections = format!(".section {near},\"a\"\n.byte 4\n");
        for i in 1..count {
            refs.push_str(&format!(".quad __start_item{i}, __stop_item{i}\n"));
            sections.push_str(&format!(".section item{i},\"a\"\n.byte 0\n"));
        }
        refs.push_str(&format!(".quad __start_{name}, __stop_{name}, __start_{name}\n"));
        d.assemble("refs", &refs);
        d.assemble("near", &sections);
        for gnu in [true, false] {
            let link = |args: &[&str]| {
                if gnu { command_in("ld", &d.0).args(args).output().unwrap() } else { d.bald(args) }
            };
            let missing = link(&["refs.o", "near.o", "-o", "missing"]);
            assert!(!missing.status.success());
            let error = String::from_utf8_lossy(&missing.stderr);
            for end in ["start", "stop"] {
                assert!(error.contains(&format!("__{end}_{name}")), "{error}");
            }
            let full = link(&["refs.o", "near.o", "first.o", "second.o", "-o", "full"]);
            assert!(full.status.success(), "{}", String::from_utf8_lossy(&full.stderr));
            let table = d.readelf(&["-sW", "full"]);
            let address = |end: &str| {
                let symbol = format!("__{end}_{name}");
                let mut rows = table.lines().filter(|line| line.split_whitespace().last() == Some(&symbol));
                let row = rows.next().unwrap();
                assert!(rows.next().is_none());
                u64::from_str_radix(row.split_whitespace().nth(1).unwrap(), 16).unwrap()
            };
            assert_eq!(address("stop") - address("start"), 3, "count={count}, gnu={gnu}");
        }
    }
}
