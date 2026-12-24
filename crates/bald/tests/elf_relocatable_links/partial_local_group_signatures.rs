#![cfg(not(windows))]

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::wait_child;
use bald_test_support_drivers::{CheckedCommand, uncached};
use bald_test_support_host_tools::elf_image::Image;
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

/// `ld.gold -r -X` drops the local signature of a `.debug_macro` group and
/// names the group section after it, with that section's symbol as the
/// signature. Another partial link keeps the name, so that a final link still
/// joins equal groups.
#[test]
fn partial_link_keeps_groups_named_by_their_section() {
    let Some(mut t) = TestDir::x86_64() else { return };
    // The assembler's local signature is a NOTYPE symbol of the group section.
    // Make it an unnamed section symbol, and `.group` the signature.
    let object = t.add_source("a.s", ".section .debug_macro,\"G\",@progbits,wm4,comdat\n.long 1\n");
    let mut bytes = std::fs::read(&object).unwrap();
    let image = Image::read(&object);
    let symtab = image.sections.iter().find(|section| section.kind == 2).unwrap();
    let signature = symtab.offset as usize + 24;
    assert_ne!(bytes[signature], 0, "the signature is the first symbol");
    assert_eq!(bytes[signature + 4], 0, "and a local NOTYPE one");
    bytes[signature..signature + 5].copy_from_slice(&[0, 0, 0, 0, 3]);
    std::fs::write(&object, bytes).unwrap();
    let partial = t.link_ok(&["-r"]);
    let groups = readelf_stdout(&["-gW"], &partial);
    assert!(groups.contains("[.group] contains 1 sections") && groups.contains(".debug_macro"), "{groups}");
    let output = t.path("final");
    uncached(bald_bfd_executable())
        .arg("-shared")
        .args([&partial, &object])
        .output_file(&output)
        .checked_as("final link");
    assert_eq!(Image::read(&output).expect(".debug_macro").size, 4);
}
