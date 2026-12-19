#![cfg(target_os = "linux")]
//! `--print-gc-sections` with collected commons. GNU ld writes its report
//! to stderr, naming a file's `COMMON` after that file's sections; lld
//! writes to stdout, naming each collected common as `file:(COMMON)`
//! before every section.
use bald_test_support_base::elf_core::TestDir;

fn report(t: &TestDir, personality: &str) -> (String, String) {
    let (_, output) = t.link(&["-flavor", personality, "--gc-sections", "--print-gc-sections", "-e", "main"]);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let strip = |text: &[u8]| {
        String::from_utf8_lossy(text).replace(&format!("{}/", t.path("x").parent().unwrap().display()), "")
    };
    (strip(&output.stdout), strip(&output.stderr))
}

#[test]
fn commons_are_reported_where_each_linker_reports_them() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.add_source("m.s", ".comm c1,4,4\n.globl main\nmain: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    t.add_source(
        "n.s",
        ".comm unused,4,4\n.section .rodata.x,\"a\"\n.long 1\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let (stdout, stderr) = report(&t, "ld.bfd");
    assert_eq!(stdout, "");
    assert_eq!(
        stderr,
        "bald: removing unused section 'COMMON' in file 'm.o'\n\
         bald: removing unused section '.rodata.x' in file 'n.o'\n\
         bald: removing unused section 'COMMON' in file 'n.o'\n"
    );
    let (stdout, _) = report(&t, "ld.lld");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines[..2], ["removing unused section m.o:(COMMON)", "removing unused section n.o:(COMMON)"]);
    assert!(lines[2..].iter().all(|line| !line.contains("COMMON")), "{stdout}");
}

/// GNU ld collects a file's COMMON as one input section of that file, so a
/// file whose only live contents are its COMMON keeps its `.comment` under
/// `--gc-sections`: GNU ld 2.44 keeps the owner's (the largest declaration's)
/// in a shared library, which exports it, and the loser's and an unexported
/// one's in no output. Bald dropped them all.
#[test]
fn a_file_owning_live_common_keeps_its_comment_under_gc() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let comment = |name: &str, size: u32| {
        format!(
            ".comm x,{size},4\n.section .comment,\"MS\",@progbits,1\n.asciz \"{name}\"\n.section .note.GNU-stack,\"\",@progbits\n"
        )
    };
    t.add_source("s.s", ".globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    t.add_source("small.s", &comment("SMALL-COMMON", 4));
    t.add_source("big.s", &comment("BIG-COMMON", 8));
    for (args, kept) in [(&["-shared"][..], &["BIG-COMMON"][..]), (&[][..], &[][..])] {
        let output = t.link_ok(&[&["-flavor", "ld.bfd", "--gc-sections"][..], args].concat());
        let image = std::fs::read(&output).unwrap();
        let found: Vec<&str> = ["SMALL-COMMON", "BIG-COMMON"]
            .into_iter()
            .filter(|name| image.windows(name.len()).any(|window| window == name.as_bytes()))
            .collect();
        assert_eq!(found, kept, "{args:?}");
    }
}
