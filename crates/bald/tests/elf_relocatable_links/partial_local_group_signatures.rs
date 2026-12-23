#![cfg(not(windows))]

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::wait_child;
use bald_test_support_drivers::{CheckedCommand, uncached};
use std::fmt::Write;
use std::time::Duration;

#[test]
fn partial_link_with_many_sections_and_locals() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let mut source = String::new();
    for i in 0..100_000 {
        writeln!(source, ".section .data.part{i},\"aw\",@progbits\nlocal_{i}: .byte 1").unwrap();
    }
    let object = t.add_source("many.s", &source);
    let partial = t.path("partial.o");
    let mut child = uncached(bald_bfd_executable())
        .args(["--no-fork", "--threads=1", "-r"])
        .input_output(object, &partial)
        .spawn()
        .unwrap();
    // A generous ceiling catches the former minute-long quadratic scan.
    let status = wait_child(&mut child, Duration::from_secs(30)).expect("partial link exceeded 30 seconds");
    assert!(status.success());
    let symbols = readelf_stdout(&["-sW"], &partial);
    assert_eq!(symbols.lines().filter(|line| line.contains(" local_")).count(), 100_000);
}

#[test]
fn partial_link_filters_only_discarded_local_group_signatures() {
    let Some(mut t) = TestDir::x86_64() else { return };
    // Both groups use the same local COMDAT signature; only one survives.
    for (file, signature) in [("a.s", "a"), ("b.s", "b")] {
        t.add_source(
            file,
            &format!(
                ".local sig\n\
                 .section .text.member,\"axG\",@progbits,sig,comdat\n\
                 sig: .byte 0\n\
                 .text\n.local ordinary_{signature}\nordinary_{signature}: .byte 1\n"
            ),
        );
    }
    for flags in [vec!["-r"], vec!["-r", "--force-group-allocation"]] {
        let partial = t.link_ok(&flags);
        let symbols = readelf_stdout(&["-sW"], &partial);
        let signatures = symbols.lines().filter(|line| line.contains("LOCAL") && line.ends_with(" sig")).count();
        // It is the member's own symbol too, so GNU ld keeps it without the group.
        assert_eq!(signatures, 1, "{flags:?}: {symbols}");
        for name in ["ordinary_a", "ordinary_b"] {
            assert!(symbols.lines().any(|line| line.ends_with(name)), "{flags:?}: {symbols}");
        }
    }
}
