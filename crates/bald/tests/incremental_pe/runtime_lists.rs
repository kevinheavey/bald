//! GNU's constructor and destructor lists in relinks as LLD's and GNU ld's
//! MinGW drivers: an edit that leaves a list's shape alone is patched, and
//! the image has the entries of a fresh link after every edit.

use bald_test_support_base::bald_executable;
use bald_test_support_drivers::command_in;
use bald_test_support_pe::pe::{P, pe_section_bytes, read_at_rva, stderr};

struct Target<'a> {
    triple: &'a str,
    emulation: &'a str,
    base: u64,
    width: usize,
    prefix: &'a str,
}

const TARGETS: [Target; 2] = [
    Target { triple: "x86_64-w64-windows-gnu", emulation: "i386pep", base: 0x1_4000_0000, width: 8, prefix: "" },
    Target { triple: "i686-w64-windows-gnu", emulation: "i386pe", base: 0x40_0000, width: 4, prefix: "_" },
];

/// An object with a function for each entry of a list: `.ctors.7 = 5` is an
/// entry of the section `.ctors.7` that names a function returning 5.
fn object(t: &P, target: &Target, name: &str, padding: usize, entries: &[(&str, u32)]) {
    let word = if target.width == 8 { ".quad" } else { ".long" };
    let mut text = String::from(".text\n");
    let mut lists = String::new();
    for (at, (section, value)) in entries.iter().enumerate() {
        text += &format!("f{at}: movl ${value}, %eax\n.fill {padding}, 1, 0x90\nret\n");
        let (section, align) = section.split_once('/').unwrap_or((section, ""));
        let align = if align.is_empty() { target.width.to_string() } else { align.into() };
        lists += &format!(".section {section},\"dw\"\n.balign {align}\n{word} f{at}\n");
    }
    t.assemble(name, target.triple, &(text + &lists));
}

/// What the functions of the two lists return, in the lists' order.
fn lists(t: &P, target: &Target, image: &str) -> [Vec<u32>; 2] {
    let image = t.path(image);
    let word = |bytes: &[u8]| bytes.iter().rev().fold(0u64, |value, &byte| value << 8 | u64::from(byte));
    let data = pe_section_bytes(&image, b".data");
    [0, 1].map(|list| {
        let mut at = word(&data[list * target.width..][..target.width]) - target.base;
        let mut found = Vec::new();
        assert_eq!(read_at_rva(&image, at, target.width), vec![0xff; target.width]);
        loop {
            at += target.width as u64;
            let mut function = word(&read_at_rva(&image, at, target.width));
            if function == 0 {
                return found;
            }
            function -= target.base;
            let mut code = read_at_rva(&image, function, 5);
            if code[0] == 0xe9 {
                let jump = word(&code[1..]) as u32 as i32;
                code = read_at_rva(&image, (function + 5).wrapping_add_signed(jump.into()), 5);
            }
            assert_eq!(code[0], 0xb8, "an entry leads to no function: {code:x?}");
            found.push(word(&code[1..]) as u32);
        }
    })
}

/// Link the program as `driver` through the cache and afresh: whether the
/// first was a patch, and the lists, which must agree.
fn relink(t: &P, target: &Target, driver: &str) -> (bool, [Vec<u32>; 2]) {
    let mut log = String::new();
    for (image, cache) in [("warm.exe", t.path(&format!("cache-{driver}-{}", target.width))), ("fresh.exe", "0".into())]
    {
        let output = command_in(bald_executable(), t.path(""))
            .args(["--flavor", driver, "-m", target.emulation, "--incremental", "--stats", "-S", "-e"])
            .arg(format!("{}start", target.prefix))
            .args(["--image-base", &target.base.to_string(), "-o", image, "start.obj", "edited.obj", "other.obj"])
            .env("BALD_CACHE", cache)
            .output()
            .unwrap();
        assert!(output.status.success(), "{}", stderr(&output));
        if image == "warm.exe" {
            log = stderr(&output);
        }
    }
    let warm = lists(t, target, "warm.exe");
    assert_eq!(warm, lists(t, target, "fresh.exe"), "{log}");
    (log.contains("patch-link: ") || log.contains("replace-link: "), warm)
}

#[test]
fn edits_that_keep_the_runtime_lists_are_patched_and_others_follow_them() {
    let Some(t) = P::with_tools() else { return };
    for target in &TARGETS {
        let word = if target.width == 8 { ".quad" } else { ".long" };
        let p = target.prefix;
        t.assemble(
            "start",
            target.triple,
            &format!(
                ".text\n.globl {p}start\n{p}start: ret\n.data\n{word} {p}__CTOR_LIST__\n{word} {p}__DTOR_LIST__\n"
            ),
        );
        // Priorities that agree in the first eight bytes of the name, and a
        // list of each kind without one.
        object(&t, target, "other", 0, &[(".ctors", 1), (".ctors.65434", 2), (".dtors", 3), (".ctors.65435", 4)]);
        for driver in ["ld.lld", "ld.bfd"] {
            let context = format!("{} {driver}", target.triple);
            let mine = [(".ctors.65434", 10), (".ctors", 11), (".dtors.00005", 12), (".ctors.65433", 13)];
            let edit = |padding, entries: &[(&str, u32)]| {
                object(&t, target, "edited", padding, entries);
                relink(&t, target, driver)
            };
            let (_, first) = edit(0, &mine);
            assert_eq!(first, [vec![11, 1, 13, 10, 2, 4], vec![3, 12]], "{context}");
            let (patched, lists) = edit(0, &mine.map(|(section, value)| (section, value + 10)));
            assert!(patched, "{context}: other constants");
            assert_eq!(lists, [vec![21, 1, 23, 20, 2, 4], vec![3, 22]], "{context}");
            // Every function moves, and the entries with them.
            assert!(edit(3000, &mine).0, "{context}: larger functions");
            // The same sections in the same order for other functions.
            let mut swapped = mine;
            (swapped[0].1, swapped[3].1) = (13, 10);
            let (patched, lists) = edit(3000, &swapped);
            assert!(patched, "{context}: exchanged functions");
            assert_eq!(lists[0], [11, 1, 10, 13, 2, 4], "{context}");
            // Another shape: an entry more, one fewer, another priority, a
            // place in the list by `$`, and a hole that only alignment makes.
            for (what, entries) in [
                ("an entry more", vec![(".ctors", 30), (".ctors", 31), (".dtors", 32)]),
                ("an entry fewer", vec![(".ctors", 30), (".dtors", 32)]),
                ("another priority", vec![(".ctors.00100", 30), (".dtors", 32)]),
                ("a suffix", vec![(".ctors$b", 30), (".dtors", 32)]),
                ("wider alignment", vec![(".ctors.7/64", 30), (".dtors", 32)]),
                ("narrower alignment", vec![(".ctors.7", 30), (".dtors", 32)]),
                ("no entries", vec![]),
            ] {
                assert!(!edit(0, &entries).0, "{context}: patched {what}");
            }
        }
    }
}

/// A member with an entry comes and goes with the reference that needs it.
#[test]
fn archive_members_take_their_entries_with_them() {
    let Some(t) = P::with_tools() else { return };
    for target in &TARGETS {
        let word = if target.width == 8 { ".quad" } else { ".long" };
        let p = target.prefix;
        t.assemble(
            "start",
            target.triple,
            &format!(
                ".text\n.globl {p}start\n{p}start: ret\n.data\n{word} {p}__CTOR_LIST__\n{word} {p}__DTOR_LIST__\n"
            ),
        );
        t.assemble(
            "member",
            target.triple,
            &format!(
                ".text\n.globl {p}member\n{p}member: movl $7, %eax\nret\n.section .ctors.9,\"dw\"\n{word} {p}member\n"
            ),
        );
        let _ = std::fs::remove_file(t.path("other.obj"));
        t.llvm_ar("other.obj", &[&t.path("member.obj")]);
        for driver in ["ld.lld", "ld.bfd"] {
            for (step, needs) in [false, true, true, false, true].into_iter().enumerate() {
                let used = if needs { format!("call {p}member\n") } else { String::new() };
                t.assemble("edited", target.triple, &format!(".text\n.long {step}\n{used}ret\n"));
                let (_, lists) = relink(&t, target, driver);
                assert_eq!(lists, [if needs { vec![7] } else { vec![] }, vec![]], "{} {driver} {step}", target.triple);
            }
        }
    }
}
