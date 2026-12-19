#![cfg(target_os = "linux")]
//! GNU ld's default script defines `_edata` after the RELRO sections. With
//! no `.data`, `.got.plt` or other file-backed writable data, GNU ld 2.44
//! puts it in `.dynamic`, the last RELRO section, not in the last read-only
//! section before it.

use crate::support::Dir;

#[test]
fn gnu_edata_without_data_lies_in_dynamic() {
    let d = Dir::new("bald-edata-relro");
    d.assemble("lib", ".globl f\n.type f,@function\nf: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    d.link("gnu", &["-shared", "lib.o", "-o", "lib.so"]);
    d.assemble("main", ".globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    for mode in ["-no-pie", "-pie"] {
        d.link("gnu", &[mode, "--export-dynamic", "-z", "relro", "main.o", "lib.so", "-o", "out"]);
        let sections = d.readelf(&["-SW", "out"]);
        let name_of = |index: &str| {
            sections
                .lines()
                .find_map(|line| {
                    let (number, rest) = line.trim_start().strip_prefix('[')?.split_once(']')?;
                    (number.trim() == index).then(|| rest.split_whitespace().next().unwrap_or("").to_owned())
                })
                .unwrap_or_default()
        };
        let owners: Vec<String> = d
            .readelf(&["-sW", "out"])
            .lines()
            .filter_map(|line| {
                let fields: Vec<&str> = line.split_whitespace().collect();
                (fields.get(7) == Some(&"_edata")).then(|| name_of(fields[6]))
            })
            .collect();
        assert_eq!(owners, [".dynamic", ".dynamic"], "{mode}");
    }
}
