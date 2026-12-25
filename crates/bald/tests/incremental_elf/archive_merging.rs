#![cfg(not(windows))]
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::{TestDir, run};
use bald_test_support_elf::elf_cache::assert_verdict;
use bald_test_support_elf::elf_harness::link_image;
use bald_test_support_verdict::Verdict;

#[test]
fn retained_archive_closure_preserves_merge_order_and_suffix_folding() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.compile("entry.s", ".text\n.globl _start\n_start: call foo; mov %eax,%edi; mov $60,%eax; syscall\n", &[]);
    let mut source =
        String::from(".text\n.globl foo\nfoo: mov $42,%eax; ret\n.section .rodata.str1.1,\"aMSR\",@progbits,1\n");
    // Enough distinct shard destinations and suffixes to distinguish the
    // small and large merge scans even when all references remain correct.
    for i in 0..256 {
        source.push_str(&format!(".asciz \"prefix-{i}-suffix\"\n.asciz \"{i}-suffix\"\n"));
    }
    let member = t.obj("member.s", &source, &[]);
    // The parse pipeline is selected by lazy input bytes, including members
    // the closure leaves out; avoid a libc/toolchain-dependent large archive.
    let padding = t.obj("padding.s", ".section .padding,\"\"\n.globl padding\npadding: .space 8388608\n", &[]);
    t.archive("lib.a", &[&member, &padding], "rcs");
    let flags = ["--no-fork", "--stats", "--threads=8", "--gc-sections", "--icf=all"];
    let image = t.link_ok(&flags);
    assert_eq!(run(&image).status.code(), Some(42));
    for section in [".text.edit", ".text", ".text.edit"] {
        t.objects.remove(0);
        t.compile("entry.s", &format!(".section {section},\"ax\",@progbits\n.globl _start\n_start: call foo; mov %eax,%edi; mov $60,%eax; syscall\n"), &[]);
        let entry = t.objects.pop().unwrap();
        t.objects.insert(0, entry);
        let (image, output) = t.link(&flags);
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        let log = String::from_utf8_lossy(&output.stderr);
        assert!(log.contains("archive-closure: reused 1 groups"), "{log}");
        assert_eq!(run(&image).status.code(), Some(42));
        assert!(std::fs::read(image).unwrap() == link_image(&t, "scratch", &flags, &[("BALD_CACHE", "0")]), "{log}");
        assert_verdict(&t.link(&flags).1, Verdict::Null);
    }
}

/// A link that takes over the retained closure builds no archive name table,
/// so the order of its symbols must not come from one. Enough definitions
/// for a sharded table, and more references than definitions, are what once
/// made a GNU mode link from scratch order them by that table.
#[test]
fn a_retained_archive_closure_keeps_the_symbol_order() {
    const MEMBERS: usize = 8;
    const NAMES: usize = 2100;
    let Some(mut t) = TestDir::x86_64() else { return };
    let members: Vec<_> = (0..MEMBERS)
        .map(|member| {
            let mut source = String::from(".text\n");
            for i in 0..NAMES {
                source.push_str(&format!(".globl f{member}_{i}\nf{member}_{i}: ret\n"));
                for step in 1..4 {
                    source.push_str(&format!(".long f{}_{i}-.\n", (member + step) % MEMBERS));
                }
            }
            t.obj(&format!("member{member}.s"), &source, &[])
        })
        .collect();
    t.archive("lib.a", &members.iter().map(|path| path.as_path()).collect::<Vec<_>>(), "rcs");
    for (edit, status) in [7, 8, 7].into_iter().enumerate() {
        t.objects.clear();
        let source = format!(".globl _start\n_start: call f0_0; mov ${status},%edi; mov $60,%eax; syscall\n");
        t.compile("entry.s", &source, &[]);
        // With another file in the last output's place, there is nothing to
        // patch. (A deleted output would be restored from a copy.)
        t.write("gnu", b"changed");
        let link = |output: &str, cache: &str| {
            let mut command = std::process::Command::new(bald_bfd_executable());
            command.env("BALD_CACHE", cache).args(["--no-fork", "--stats"]).args(&t.objects);
            command.arg(t.path("lib.a")).arg("-o").arg(t.path(output)).output().unwrap()
        };
        let output = link("gnu", t.path("gnu.cache").to_str().unwrap());
        let log = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{log}");
        assert_eq!(log.contains("archive-closure: reused 1 groups"), edit > 0, "{log}");
        assert_eq!(run(&t.path("gnu")).status.code(), Some(status));
        assert!(link("scratch", "0").status.success());
        assert!(std::fs::read(t.path("gnu")).unwrap() == std::fs::read(t.path("scratch")).unwrap(), "{log}");
    }
}

/// GNU ld takes an archive's members by its symbol index, and refuses an
/// archive without one: a rebuilt archive of the same members is the same
/// input only with the same index.
#[test]
fn an_archive_that_loses_its_index_is_not_the_one_a_relink_knew() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.compile("entry.s", ".text\n.globl _start\n_start: call foo; mov %eax,%edi; mov $60,%eax; syscall\n", &[]);
    let foo = t.obj("foo.s", ".text\n.globl foo\nfoo: mov $42,%eax; ret\n", &[]);
    let spare = t.obj("spare.s", ".text\n.globl spare\nspare: ret\n", &[]);
    for thin in ["", "T"] {
        let name = format!("lib{thin}.a");
        let archive = t.archive(&name, &[&foo, &spare], &format!("rcs{thin}"));
        let indexed = std::fs::read(&archive).unwrap();
        std::fs::remove_file(&archive).unwrap();
        t.objects.pop();
        t.archive(&name, &[&foo, &spare], &format!("rcS{thin}"));
        let mut variants = vec![("no index", std::fs::read(&archive).unwrap())];
        if thin.is_empty() {
            // Its first name's member is elsewhere: after the magic, the
            // header and the count.
            let mut stale = indexed.clone();
            stale[8 + 60 + 4 + 3] ^= 2;
            variants.push(("stale index", stale));
        }
        for incremental in [&["--no-fork", "--stats"][..], &["--no-fork", "--stats", "--incremental"]] {
            for (what, variant) in &variants {
                std::fs::write(&archive, &indexed).unwrap();
                assert_eq!(run(&t.link_ok(incremental)).status.code(), Some(42));
                std::fs::write(&archive, variant).unwrap();
                let output = t.link(incremental).1;
                let log = String::from_utf8_lossy(&output.stderr);
                assert!(!output.status.success(), "{name}, {what}: {log}");
                assert!(*what != "no index" || log.contains("archive has no index"), "{name}, {what}: {log}");
            }
        }
        t.objects.pop();
    }
}

/// GNU ld fetches a name an edit newly uses from the member the archive's
/// index gives it to, though another member defines it (`ar rS` leaves the
/// index as it was).
#[test]
fn a_newly_used_name_comes_from_the_member_its_archive_index_gives() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let function = |name: &str, body: &str| {
        format!(
            ".text\n.globl {name}\n{name}: .cfi_startproc\n{body}\n.cfi_endproc\n\
             .section .note.GNU-stack,\"\",@progbits\n"
        )
    };
    let start = "sub $8,%rsp; call work; mov %eax,%edi; mov $60,%eax; syscall";
    t.compile("entry.s", &function("_start", start), &[]);
    t.compile("work.s", &function("work", "mov $42,%eax; ret"), &[]);
    let foo = t.obj("foo.s", &function("foo", "mov $43,%eax; ret"), &[]);
    let spare = t.obj("spare.s", &function("spare", "ret"), &[]);
    let archive = t.archive("lib.a", &[&foo, &spare], "rcs");
    let indexed = std::fs::read(&archive).unwrap();
    // Two names' members, after the magic, the header and the count.
    let mut stale = indexed.clone();
    stale[8 + 60 + 4..][..8].rotate_left(4);
    let flags = ["--no-fork", "--stats", "--incremental"];
    for (bytes, status) in [(&indexed, Some(43)), (&stale, None)] {
        std::fs::write(&archive, bytes).unwrap();
        for (call, status) in [("mov $42,%eax; ret", Some(42)), ("jmp foo", status)] {
            t.objects.remove(1);
            t.compile("work.s", &function("work", call), &[]);
            t.objects.swap(1, 2);
            let (image, output) = t.link(&flags);
            let log = String::from_utf8_lossy(&output.stderr);
            assert_eq!(output.status.success(), status.is_some(), "{call} {log}");
            match status {
                Some(status) => assert_eq!(run(&image).status.code(), Some(status), "{call} {log}"),
                None => assert!(log.contains("undefined reference to `foo'"), "{log}"),
            }
            if status == Some(43) {
                assert!(log.contains("replace-link:"), "{log}");
            }
        }
    }
}

/// GNU ld loads a member for a name that its archive's index gives. A thin
/// archive's member can be compiled again without another `ar`: the name that
/// it gained is not in the index, and no link may find it there.
#[test]
fn a_name_that_a_thin_member_gains_is_not_in_its_archive_index() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let function = |name: &str, body: &str| {
        format!(
            ".text\n.globl {name}\n{name}: .cfi_startproc\n{body}\n.cfi_endproc\n\
             .section .note.GNU-stack,\"\",@progbits\n"
        )
    };
    let start = |callee: &str| function("_start", &format!("call {callee}; mov %eax,%edi; mov $60,%eax; syscall"));
    let member = |name: &str| function(name, "mov $42,%eax; ret");
    t.compile("entry.s", &start("foo"), &[]);
    let foo = t.obj("member.s", &member("foo"), &[]);
    t.archive("lib.a", &[&foo], "rcsT");
    let flags = ["--no-fork", "--stats", "--incremental"];
    assert_eq!(run(&t.link_ok(&flags)).status.code(), Some(42));

    t.obj("member.s", &member("bar"), &[]);
    t.obj("entry.s", &start("bar"), &[]);
    let (_, output) = t.link(&flags);
    let log = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success() && log.contains("undefined reference to `bar'"), "{log}");

    // LLD asks the members themselves.
    let lld = [&flags[..], &["-flavor", "ld.lld"]].concat();
    for name in ["foo", "bar"] {
        t.obj("member.s", &member(name), &[]);
        t.obj("entry.s", &start(name), &[]);
        assert_eq!(run(&t.link_ok(&lld)).status.code(), Some(42));
    }
}
