#![cfg(target_os = "linux")]
//! In GNU mode a link compared each `-T` script and each file that one INCLUDEs with all the earlier ones, for each
//! script again: 3,000 scripts that each INCLUDE a file took over 20 seconds.
use bald_test_support_base::elf_core::TestDir;
use std::time::{Duration, Instant};

#[test]
fn three_thousand_scripts_with_an_include_each_link_quickly() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("t.s", ".globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    let mut args = vec!["-flavor".to_owned(), "ld.bfd".to_owned()];
    for index in 0..3_000 {
        let included = t.write(&format!("i{index}.ld"), format!("v{index} = {index};\n"));
        let script = t.write(&format!("s{index}.ld"), format!("INCLUDE {}\n", included.display()));
        args.extend(["-T".to_owned(), script.display().to_string()]);
    }
    let start = Instant::now();
    let image = t.link_ok(&args.iter().map(String::as_str).collect::<Vec<_>>());
    assert!(start.elapsed() < Duration::from_secs(15), "{:?}", start.elapsed());
    let symbols = bald_test_support_base::elf_tools::readelf_stdout(&["-sW"], &image);
    for index in [0, 2_999] {
        let line = symbols.lines().find(|line| line.ends_with(&format!(" v{index}"))).unwrap();
        assert_eq!(u64::from_str_radix(line.split_whitespace().nth(1).unwrap(), 16).unwrap(), index);
    }
}
