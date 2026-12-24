use bald_pe_incr_state::state::State;
use bald_test_support_base::bald_executable;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_pe::pe::{P, pe_section_bytes, tools};
use std::process::Command;

#[test]
fn ordered_owner_blocks_survive_repeated_tls_and_callback_edits() {
    skip_unless!(tools());
    for target in ["x86_64-pc-windows-msvc", "aarch64-pc-windows-msvc"] {
        let t = P::new();
        let fixed = t.cc_target(target, "fixed.s", ".text\n.globl entry\nentry: ret\n.section .tls$A,\"dw\"\n.fill 16,1,0xa1\n.section .tls$Z,\"dw\"\n.fill 512,1,0xc3\n.section .CRT$XLA,\"dr\"\n.quad 0\n.section .CRT$XLZ,\"dr\"\n.quad 0\n");
        let mut seed = None;
        for (generation, (size, callbacks)) in [(16, 3), (4, 1), (8, 2), (12, 1)].into_iter().enumerate() {
            let changed = t.cc_target(target, "changed.s", &format!(".section .tls$M,\"dw\"\n.p2align 2\n.globl tls_values\ntls_values:\n.fill {size},1,0xb2\n.section .CRT$XLM,\"dr\"\n{}", ".quad entry\n".repeat(callbacks)));
            let link = |fresh: bool| {
                let output = crate::support::link_retained(&t, &[&fixed, &changed], fresh);
                let log = String::from_utf8(output.stderr).unwrap();
                assert!(output.status.success(), "{target} generation {generation}: {log}");
                log
            };
            let log = link(false);
            if generation > 0 {
                assert!(log.contains("patch-link"), "{target}: {log}");
            }
            link(true);
            let image = t.path("warm.exe");
            let tls = pe_section_bytes(&image, b".tls");
            let expected = [vec![0xa1; 16], vec![0xb2; size], vec![0xc3; 512]].concat();
            assert_eq!(&tls[..expected.len()], expected);
            let fresh_tls = pe_section_bytes(&t.path("fresh.exe"), b".tls");
            assert_eq!(&tls[..expected.len()], &fresh_tls[..expected.len()]);
            let crt = pe_section_bytes(&image, b".CRT");
            let fresh_crt = pe_section_bytes(&t.path("fresh.exe"), b".CRT");
            let used = (callbacks + 2) * 8;
            assert_eq!(&crt[..used], &fresh_crt[..used]);
            assert_eq!(&crt[..8], &[0; 8]);
            assert_eq!(&crt[used - 8..used], &[0; 8]);
            assert!(crt[8..16].iter().any(|&b| b != 0));
            let bytes = std::fs::read(t.path("warm.cache.pe-incr")).unwrap();
            let state = State::decode(&bytes).unwrap();
            let groups = state.ordered.as_ref().expect("ordered proof was recorded");
            if let Some(seed) = &seed {
                assert_eq!(groups.proof.bytes(), seed);
                assert!(!groups.updates.is_empty(), "owner shape delta was persisted");
                assert!(groups.updates.values().any(|update| update.rows.iter().any(|rows| !rows.is_empty())));
            } else {
                seed = Some(groups.proof.bytes().to_vec());
            }
            assert!(link(false).contains("null-link"), "reopened ordered delta should support a null link");
        }
    }
}

/// A thread-local block that grows past its section's initialized bytes
/// stays in the file: the section's file alignment already holds the room.
#[test]
fn tls_grows_into_its_sections_file_padding() {
    skip_unless!(tools());
    for target in ["x86_64-pc-windows-msvc", "aarch64-pc-windows-msvc"] {
        let t = P::new();
        let fixed = t.cc_target(
            target,
            "fixed.s",
            ".text\n.globl entry\nentry: ret\n.section .tls$A,\"dw\"\n.byte 0xa1\n.section .tls$Z,\"dw\"\n.byte 0xc3\n",
        );
        for (generation, size) in [4, 8, 16, 64].into_iter().enumerate() {
            let changed = t.cc_target(
                target,
                "changed.s",
                &format!(".section .tls$M,\"dw\"\n.p2align 2\n.globl tls_values\ntls_values:\n.fill {size},1,0xb2\n"),
            );
            let link = |fresh: bool| {
                let output = crate::support::link_retained(&t, &[&fixed, &changed], fresh);
                let log = String::from_utf8(output.stderr).unwrap();
                assert!(output.status.success(), "{target} generation {generation}: {log}");
                log
            };
            let log = link(false);
            if generation > 0 {
                assert!(log.contains("patch-link"), "{target} generation {generation}: {log}");
            }
            link(true);
            let expected = [vec![0xa1], vec![0; 3], vec![0xb2; size], vec![0xc3]].concat();
            let tls = pe_section_bytes(&t.path("warm.exe"), b".tls");
            assert_eq!(&tls[..expected.len()], expected, "{target} generation {generation}");
            let fresh_tls = pe_section_bytes(&t.path("fresh.exe"), b".tls");
            assert_eq!(&fresh_tls[..expected.len()], expected, "{target} generation {generation}");
        }
    }
}

#[test]
fn merged_registries_reflow_independently_across_repeated_edits() {
    let Some(t) = P::with_tools() else { return };
    let fixed = t.cc_target("x86_64-pc-windows-msvc", "fixed.s", ".text\n.globl entry\nentry: ret\n.section .rdata,\"dr\"\n.quad 0x123456789abcdef0\n.section alpha$a,\"dr\"\n.long 0xaaaaaaaa\n.section alpha$z,\"dr\"\n.long 0xcccccccc\n.section beta$a,\"dr\"\n.long 0xdddddddd\n.section beta$m,\"dr\"\n.long 0xeeeeeeee\n.section beta$z,\"dr\"\n.long 0xffffffff\n");
    for (generation, count) in [3, 1, 4, 2].into_iter().enumerate() {
        let changed = t.cc_target(
            "x86_64-pc-windows-msvc",
            "changed.s",
            &format!(".section alpha$m,\"dr\"\n{}", ".long 0xbbbbbbbb\n".repeat(count)),
        );
        let log = Command::new(bald_executable())
            .args(bald_test_support_incremental::SERIAL_STATS)
            .args([
                "/incremental",
                "/opt:noref",
                "/nodefaultlib",
                "/entry:entry",
                "/subsystem:console",
                "/merge:alpha=.rdata",
                "/merge:beta=.rdata",
            ])
            .arg(format!("/out:{}", t.path("warm.exe").display()))
            .arg(&fixed)
            .arg(&changed)
            .env("BALD_CACHE", t.path("warm.cache"))
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&log.stderr);
        assert!(log.status.success(), "generation {generation}: {text}");
        if generation > 0 {
            assert!(text.contains("patch-link"), "generation {generation}: {text}");
        }
        let data = pe_section_bytes(&t.path("warm.exe"), b".rdata");
        let alpha = [vec![0xaa; 4], vec![0xbb; count * 4], vec![0xcc; 4]].concat();
        assert!(data.windows(alpha.len()).any(|w| w == alpha), "alpha generation {generation}");
        let beta = [vec![0xdd; 4], vec![0xee; 4], vec![0xff; 4]].concat();
        assert!(data.windows(beta.len()).any(|w| w == beta), "beta generation {generation}");
        assert!(
            data.windows(8).any(|w| w == 0x123456789abcdef0u64.to_le_bytes()),
            "foreign data generation {generation}"
        );
    }
}

/// Links `objects` incrementally into `warm.exe` through `warm.cache`, or
/// from scratch into `fresh.exe`, returning the `--stats` log.
fn link_grouped(t: &P, objects: &[&std::path::Path], fresh: bool) -> String {
    let output = crate::support::link_retained(t, objects, fresh);
    let log = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(output.status.success(), "{log}");
    log
}

/// The offsets of each 8-byte `marker` in `section` of `image`, in marker order.
fn marker_offsets(image: &std::path::Path, section: &[u8], markers: &[u64]) -> Vec<usize> {
    let bytes = pe_section_bytes(image, section);
    markers
        .iter()
        .map(|marker| {
            let needle = marker.to_le_bytes();
            bytes.windows(8).position(|w| w == needle).unwrap_or_else(|| panic!("{marker:#x} missing"))
        })
        .collect()
}

/// Checks that the start marker precedes every entry and the end marker
/// follows them, in both the incremental and the fresh image.
fn assert_bracketed(t: &P, context: &str, section: &[u8], start: u64, entries: &[u64], end: u64) {
    for image in ["fresh.exe", "warm.exe"] {
        let offsets = marker_offsets(&t.path(image), section, &[[start].as_slice(), entries, &[end]].concat());
        let (first, rest) = offsets.split_first().unwrap();
        let (last, middle) = rest.split_last().unwrap();
        assert!(middle.iter().all(|entry| first < entry && entry < last), "{context}: {image}: offsets {offsets:?}");
    }
}

/// Sections whose names share a prefix before `$` are placed in the output
/// section in the order of their suffixes. An edit that adds start and end
/// markers around entries, which the previous link placed under one name or
/// none, gets them placed in suffix order. An existing group can reflow
/// in a patch. A new namespace still needs a full link.
#[test]
fn markers_an_edit_adds_keep_their_suffix_order() {
    skip_unless!(tools());
    const START: u64 = 0x5a5a_0000_0000_00a1;
    const ENTRY_A: u64 = 0x5a5a_0000_0000_00b2;
    const ENTRY_B: u64 = 0x5a5a_0000_0000_00b3;
    const END: u64 = 0x5a5a_0000_0000_00c4;
    let target = "x86_64-pc-windows-msvc";
    // Whether the previous link already held the entries under `.data$rm`.
    for entries_before in [false, true] {
        let t = P::new();
        let entry = |name: &str, value: u64, grouped: bool| {
            let section = if grouped { ".section .data$rm,\"dw\"" } else { ".data" };
            t.cc_target(target, name, &format!(".data\n.quad {}\n{section}\n.quad {value:#x}\n", value + 0x100))
        };
        let start = t.cc_target(target, "start.s", ".text\n.globl entry\nentry: ret\n");
        let a = entry("a.s", ENTRY_A, entries_before);
        let b = entry("b.s", ENTRY_B, entries_before);
        let walker = t.cc_target(target, "w.s", ".data\n.quad 0x5a5a000000000077\n");
        let objects = [start.as_path(), &a, &b, &walker];
        link_grouped(&t, &objects, false);
        entry("a.s", ENTRY_A, true);
        entry("b.s", ENTRY_B, true);
        t.cc_target(
            target,
            "w.s",
            &format!(
                ".data\n.quad 0x5a5a000000000077\n.section .data$ra,\"dw\"\n.quad {START:#x}\n\
                 .section .data$rz,\"dw\"\n.quad {END:#x}\n"
            ),
        );
        let log = link_grouped(&t, &objects, false);
        let expected = if entries_before { "patch-link" } else { "would break its suffix order" };
        assert!(log.contains(expected), "entries before: {entries_before}: {log}");
        link_grouped(&t, &objects, true);
        assert_bracketed(&t, &format!("entries before: {entries_before}"), b".data", START, &[ENTRY_A, ENTRY_B], END);
    }
}

/// A code `$`-group keeps suffix order across patches: a function in
/// `.text$rm` that outgrows its slot stays between the `.text$ra` and
/// `.text$rz` contributions, as in a fresh link: a patch would move it past
/// them, so it declines.
#[test]
fn a_growing_function_stays_inside_its_code_dollar_group() {
    skip_unless!(tools());
    const START: u64 = 0x6b6b_0000_0000_00a1;
    const ENTRY_A: u64 = 0x6b6b_0000_0000_00b2;
    const ENTRY_B: u64 = 0x6b6b_0000_0000_00b3;
    const END: u64 = 0x6b6b_0000_0000_00c4;
    let target = "x86_64-pc-windows-msvc";
    let t = P::new();
    let grouped = |name: &str, suffix: &str, value: u64, pad: usize| {
        t.cc_target(
            target,
            &format!("{name}.s"),
            &format!(".section .text${suffix},\"xr\"\n.p2align 4\n.quad {value:#x}\n.fill {pad},1,0x90\nret\n"),
        )
    };
    let start = t.cc_target(target, "start.s", ".text\n.globl entry\nentry: ret\n");
    let a = grouped("a.s", "rm", ENTRY_A, 0);
    let b = grouped("b.s", "rm", ENTRY_B, 0);
    let walker = t.cc_target(
        target,
        "w.s",
        &format!(".section .text$ra,\"xr\"\n.quad {START:#x}\n.section .text$rz,\"xr\"\n.quad {END:#x}\n"),
    );
    let objects = [a.as_path(), &b, &start, &walker];
    link_grouped(&t, &objects, false);
    grouped("a.s", "rm", ENTRY_A, 400);
    let log = link_grouped(&t, &objects, false);
    assert!(log.contains("would break its suffix order"), "{log}");
    link_grouped(&t, &objects, true);
    assert_bracketed(&t, "grown", b".text", START, &[ENTRY_A, ENTRY_B], END);
}

/// MSVC compiles functions to `.text$mn` and exception funclets, of which its
/// CRT brings some, to `.text$x`. No program can tell their order, so without
/// `/Gy` a function that outgrows its place moves past them in a patch.
#[test]
fn a_growing_function_moves_past_the_funclets_of_the_crt() {
    skip_unless!(tools());
    const FUNCTION: u64 = 0x6d6d_0000_0000_00a1;
    let t = P::new();
    let code = |name: &str, suffix: &str, body: &str| {
        t.cc_target("x86_64-pc-windows-msvc", name, &format!(".section .text${suffix},\"xr\"\n.p2align 4\n{body}ret\n"))
    };
    let function = |padding: usize| {
        code("f.s", "mn", &format!(".globl f\nf: movabsq ${FUNCTION:#x}, %rax\n.fill {padding},1,0x90\n"))
    };
    let start = code("start.s", "mn", ".globl entry\nentry: call f\n");
    let funclet = code("crt.s", "x", "nop\n");
    let objects = [start.as_path(), &function(0), &funclet];
    link_grouped(&t, &objects, false);
    function(9000);
    let log = link_grouped(&t, &objects, false);
    assert!(log.contains("patch-link"), "{log}");
}

/// The nonzero 8-byte words of `section` in `image` strictly between the
/// `start` and `end` markers, in hex. Padding words are zero, and table
/// walkers skip them.
fn words_between(image: &std::path::Path, section: &[u8], start: u64, end: u64) -> Vec<String> {
    let [first, last] = marker_offsets(image, section, &[start, end]).try_into().unwrap();
    assert!(first < last, "{}: start {first:#x} after end {last:#x}", image.display());
    let bytes = pe_section_bytes(image, section);
    bytes[first + 8..last]
        .as_chunks::<8>()
        .0
        .iter()
        .map(|word| u64::from_le_bytes(*word))
        .filter(|&word| word != 0)
        .map(|word| format!("{word:#x}"))
        .collect()
}

/// Section names may hold more than one `$`: the whole name after the
/// output section's is the suffix, and `.CRT$XCU` sorts before
/// `.CRT$XCU$a`, which sorts before `.CRT$XCU$c`. An initializer that grows
/// in `.CRT$XCU`, or moves there from past the `.CRT$XCZ` end marker, sits
/// in the table between `.CRT$XCA` and `.CRT$XCZ` in full-name order with
/// every other entry intact, as in a fresh link.
#[test]
fn initializers_keep_full_name_order_when_suffixes_hold_a_second_dollar() {
    skip_unless!(tools());
    const START: u64 = 0x7c7c_0000_0000_00a0;
    const END: u64 = 0x7c7c_0000_0000_00ff;
    const A: u64 = 0x7c7c_0000_0000_00a1;
    const B: u64 = 0x7c7c_0000_0000_00b1;
    const E: u64 = 0x7c7c_0000_0000_00e1;
    const C: u64 = 0x7c7c_0000_0000_00c1;
    const D: u64 = 0x7c7c_0000_0000_00d1;
    let target = "x86_64-pc-windows-msvc";
    // b's section and entries before and after the edit.
    for (before, after) in [(("XCU", &[B][..]), ("XCU", &[B, E][..])), (("XCV$a", &[B][..]), ("XCU", &[B][..]))] {
        let context = format!("{before:?} -> {after:?}");
        let t = P::new();
        let entry = |name: &str, suffix: &str, values: &[u64]| {
            let words: String = values.iter().map(|value| format!(".quad {value:#x}\n")).collect();
            t.cc_target(
                target,
                &format!("{name}.s"),
                &format!(".text\n.globl f_{name}\nf_{name}: ret\n.section .CRT${suffix},\"dr\"\n{words}"),
            )
        };
        let main = t.cc_target(
            target,
            "main.s",
            &format!(
                ".text\n.globl entry\nentry: ret\n.section .CRT$XCA,\"dr\"\n.quad {START:#x}\n\
                 .section .CRT$XCZ,\"dr\"\n.quad {END:#x}\n"
            ),
        );
        let a = entry("a", "XCT$y", &[A]);
        let b = entry("b", before.0, before.1);
        let c = entry("c", "XCU$c", &[C]);
        let d = entry("d", "XCU$a", &[D]);
        let objects = [a.as_path(), &b, &c, &d, &main];
        link_grouped(&t, &objects, false);
        entry("b", after.0, after.1);
        let log = link_grouped(&t, &objects, false);
        assert!(log.contains("patch-link"), "{context}: {log}");
        link_grouped(&t, &objects, true);
        let expected: Vec<_> = [&[A][..], after.1, &[D, C]].concat().iter().map(|word| format!("{word:#x}")).collect();
        let fresh = words_between(&t.path("fresh.exe"), b".CRT", START, END);
        assert_eq!(fresh, expected, "{context}: fresh");
        let warm = words_between(&t.path("warm.exe"), b".CRT", START, END);
        assert_eq!(warm, fresh, "{context}: patched");
    }
}

/// A suffix with a second `$` sorts by the whole name: `.rdata$b$o1` and
/// `.rdata$b$o2` sit between `.rdata$a` and `.rdata$c`. An entry that
/// outgrows its slot stays between those markers, as in a fresh link.
#[test]
fn a_growing_entry_with_a_nested_dollar_suffix_stays_between_its_markers() {
    skip_unless!(tools());
    const START: u64 = 0x3d3d_0000_0000_00a1;
    const ENTRY_1: u64 = 0x3d3d_0000_0000_00b1;
    const ENTRY_2: u64 = 0x3d3d_0000_0000_00b2;
    const END: u64 = 0x3d3d_0000_0000_00c1;
    let target = "x86_64-pc-windows-msvc";
    let t = P::new();
    let entry = |name: &str, value: u64, pad: usize| {
        t.cc_target(
            target,
            &format!("{name}.s"),
            &format!(
                ".text\n.globl f_{name}\nf_{name}: ret\n.section .rdata$b${name},\"dr\"\n.quad {value:#x}\n\
                 .fill {pad},8,0x3\n"
            ),
        )
    };
    let main = t.cc_target(
        target,
        "m.s",
        &format!(
            ".text\n.globl entry\nentry: ret\n.section .rdata$a,\"dr\"\n.quad {START:#x}\n\
             .section .rdata$c,\"dr\"\n.quad {END:#x}\n"
        ),
    );
    let o1 = entry("o1", ENTRY_1, 0);
    let o2 = entry("o2", ENTRY_2, 0);
    let objects = [main.as_path(), &o1, &o2];
    link_grouped(&t, &objects, false);
    entry("o1", ENTRY_1, 300);
    let log = link_grouped(&t, &objects, false);
    assert!(log.contains("patch-link") || log.contains("incremental patch declined"), "{log}");
    link_grouped(&t, &objects, true);
    assert_bracketed(&t, "grown", b".rdata", START, &[ENTRY_1, ENTRY_2], END);
}

/// Contributions under one section name keep input order: with every entry
/// in `.rdata$R`, a start marker from the first object and an end marker
/// from the last bracket the entries of the objects between them. An entry
/// that outgrows its slot stays between those markers, as in a fresh link.
#[test]
fn a_growing_entry_stays_between_markers_sharing_its_section_name() {
    skip_unless!(tools());
    const START: u64 = 0x4e4e_0000_0000_00a1;
    const ENTRY_1: u64 = 0x4e4e_0000_0000_00b1;
    const ENTRY_2: u64 = 0x4e4e_0000_0000_00b2;
    const END: u64 = 0x4e4e_0000_0000_00c1;
    let target = "x86_64-pc-windows-msvc";
    let t = P::new();
    let entry = |name: &str, value: u64, pad: usize| {
        t.cc_target(
            target,
            &format!("{name}.s"),
            &format!(
                ".text\n.globl f_{name}\nf_{name}: ret\n.section .rdata$R,\"dr\"\n.quad {value:#x}\n.fill {pad},8,0x3\n"
            ),
        )
    };
    let begin = t.cc_target(target, "begin.s", &format!(".section .rdata$R,\"dr\"\n.quad {START:#x}\n"));
    let main = t.cc_target(target, "m.s", ".text\n.globl entry\nentry: ret\n");
    let o1 = entry("o1", ENTRY_1, 0);
    let o2 = entry("o2", ENTRY_2, 0);
    let end = t.cc_target(target, "end.s", &format!(".section .rdata$R,\"dr\"\n.quad {END:#x}\n"));
    let objects = [begin.as_path(), &main, &o1, &o2, &end];
    link_grouped(&t, &objects, false);
    entry("o1", ENTRY_1, 300);
    let log = link_grouped(&t, &objects, false);
    assert!(log.contains("patch-link") || log.contains("incremental patch declined"), "{log}");
    link_grouped(&t, &objects, true);
    assert_bracketed(&t, "grown", b".rdata", START, &[ENTRY_1, ENTRY_2], END);
}
