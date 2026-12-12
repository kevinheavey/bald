#![cfg(target_os = "linux")]
//! LLD's `--cref` lists symbols in the order the objects name them, each
//! with its definer first, and leaves out hidden, internal and undefined
//! names.
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::{CheckedCommand, uncached_in};

#[test]
fn lld_cross_reference_table_follows_input_order() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let a = t.object(
        "a.s",
        ".globl _start, zeta, alpha, hid, intern\n.hidden hid\n.internal intern\n.weak wundef\n.text\n\
         _start: call zeta\n  call bfn\n  ret\nzeta: ret\nalpha: ret\nhid: ret\nintern: ret\n.data\n.quad wundef\n",
    );
    let b = t.object("b.s", ".globl bfn\n.text\nbfn: call alpha\n  ret\n");
    let output = uncached_in(bald_bfd_executable(), t.dir.path())
        .args(["-flavor", "ld.lld", "a.o", "b.o", "--cref", "-o", "out"])
        .checked_output();
    let table = String::from_utf8_lossy(&output.stdout);
    let rows: Vec<String> = table
        .lines()
        .skip_while(|line| !line.starts_with("Symbol"))
        .skip(1)
        .map(|line| line.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect();
    assert_eq!(rows, ["_start a.o", "zeta a.o", "alpha a.o", "b.o", "bfn b.o", "a.o"], "{table}");
    let _ = (a, b);
}
