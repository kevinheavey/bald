#![cfg(target_os = "linux")]
//! LLD folds identical code only within one output section.
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;

#[test]
fn identical_code_in_different_outputs_stays_apart() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.section .text._start,\"ax\",@progbits\n_start: call f1\ncall f2\ncall f3\nret\n\
         .section .text.f1,\"ax\",@progbits\nf1: mov $1, %eax\nret\n\
         .section .foo,\"ax\",@progbits\nf2: mov $1, %eax\nret\n\
         .section .bar,\"ax\",@progbits\nf3: mov $1, %eax\nret\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    for prefix in [&[][..], &["-z", "keep-text-section-prefix"][..]] {
        let mut args = vec!["-flavor", "ld.lld", "--icf=all", "--print-icf-sections"];
        args.extend_from_slice(prefix);
        let (image, output) = t.link(&args);
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        let report = String::from_utf8_lossy(&output.stdout);
        assert!(!report.contains("removing identical section"), "{prefix:?}: {report}");
        let sections = readelf_stdout(&["-SW"], &image);
        assert!(sections.contains(" .foo ") && sections.contains(" .bar "), "{sections}");
    }
}

/// Links of fewer than 8,192 sections ask the script itself where each
/// section goes, and took all orphans for one output section.
#[test]
fn identical_orphans_of_a_script_fold_only_within_their_own_output() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.section .text._start,\"ax\",@progbits\n_start: call f1\ncall f2\ncall f3\nret\n\
         .section .fast,\"ax\",@progbits\nf1: mov $1, %eax\nret\n\
         .section .slow,\"ax\",@progbits\nf2: mov $1, %eax\nret\n\
         .section .slow,\"ax\",@progbits,unique,1\nf3: mov $1, %eax\nret\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    let script = t.write("text.ld", "SECTIONS { .text : { *(.text .text.*) } }");
    let (image, output) =
        t.link(&["-flavor", "ld.lld", "--icf=all", "--print-icf-sections", "-T", script.to_str().unwrap()]);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let report = String::from_utf8_lossy(&output.stdout);
    assert_eq!(report.matches("removing identical section").count(), 1, "{report}");
    let sections = readelf_stdout(&["-SW"], &image);
    assert!(sections.contains(" .fast ") && sections.contains(" .slow "), "{sections}");
}

/// An orphan can also join the output section a script puts others in.
#[test]
fn an_orphan_folds_with_the_code_an_insert_script_adds_to_its_output() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n.section .text._start,\"ax\",@progbits\n_start: call f1\ncall f2\nret\n\
         .section .text.f1,\"ax\",@progbits\nf1: mov $1, %eax\nret\n\
         .section .extra,\"ax\",@progbits\nf2: mov $1, %eax\nret\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    let script = t.write("insert.ld", "SECTIONS { .text : { *(.extra) } } INSERT AFTER .data;");
    let (_, output) =
        t.link(&["-flavor", "ld.lld", "--icf=all", "--print-icf-sections", "-T", script.to_str().unwrap()]);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let report = String::from_utf8_lossy(&output.stdout);
    assert_eq!(report.matches("removing identical section").count(), 1, "{report}");
}
