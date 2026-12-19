#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use crate::support::{assemble, bald};
use bald_test_support_base::elf_core::TestDir;

/// An x86 feature note (IBT | SHSTK) and `_start` or a data word.
fn object(t: &TestDir, name: &str, note: bool, body: &str) -> String {
    let note = if note {
        ".section .note.gnu.property,\"a\",@note\n.p2align 3\n.long 4, 16, 5\n.asciz \"GNU\"\n\
         .long 0xc0000002, 4, 3\n.p2align 3\n"
    } else {
        ""
    };
    assemble(t.dir.path(), name, &format!("{body}\n{note}")).display().to_string()
}

/// GNU ld 2.44's default script names `.note.gnu-property`, not
/// `.note.gnu.property`, so with no script `--orphan-handling` reports the
/// merged property note, from the first input that has one (the merge drops
/// the others), whenever the output keeps it; a feature the other inputs
/// lack merges to nothing, and nothing is reported. A forced `-z ibt` note
/// with no such input is made in the last input. LLD applies
/// `--orphan-handling` only to a script, so LLD mode reports nothing.
#[test]
fn the_merged_property_note_is_an_orphan_of_gnus_default_script() {
    let t = TestDir::new();
    let start = object(&t, "start", true, ".text\n.globl _start\n_start: ret");
    let data = object(&t, "data", true, ".data\n.long 1");
    let plain = object(&t, "plain", false, ".data\n.long 2");
    let plain_start = object(&t, "plain_start", false, ".text\n.globl _start\n_start: ret");
    let orphans = |args: &[&str]| {
        let out = bald(&t, args);
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        let named: Vec<String> = (stderr.lines())
            .filter(|line| line.contains("orphan section `"))
            .map(|line| line.split_once("orphan section ").unwrap().1.to_owned())
            .collect();
        (out.status.success(), named)
    };
    let from = |file: &str| vec![format!("`.note.gnu.property' from `{}`", t.path(file).display())];
    let warn = ["--orphan-handling=warn", "-o", "out"];
    assert_eq!(orphans(&[&warn[..], &[&start, &data]].concat()), (true, from("start.o")));
    assert_eq!(orphans(&["--orphan-handling=error", "-o", "out", &start, &data]), (false, from("start.o")));
    assert_eq!(orphans(&[&warn[..], &[&start, &plain]].concat()), (true, vec![]));
    assert_eq!(orphans(&[&warn[..], &[&plain_start, &data, "-z", "ibt"]].concat()), (true, from("data.o")));
    assert_eq!(orphans(&[&warn[..], &[&plain_start, &plain, "-z", "ibt"]].concat()), (true, from("plain.o")));
    let lld = ["--flavor", "ld.lld", "--orphan-handling=error", "-o", "out", &start, &data];
    assert_eq!(orphans(&lld), (true, vec![]));
}
