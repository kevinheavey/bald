use bald_pe_incr_state::state::State;
use bald_test_support_base::bald_executable;
use bald_test_support_pe::pe::{P, pe_section_bytes, tools};
use std::process::Command;

#[test]
fn ordered_owner_blocks_survive_repeated_tls_and_callback_edits() {
    if !tools() {
        return;
    }
    for target in ["x86_64-pc-windows-msvc", "aarch64-pc-windows-msvc"] {
        let t = P::new();
        let fixed = t.cc_target(target, "fixed.s", ".text\n.globl entry\nentry: ret\n.section .tls$A,\"dw\"\n.fill 16,1,0xa1\n.section .tls$Z,\"dw\"\n.fill 512,1,0xc3\n.section .CRT$XLA,\"dr\"\n.quad 0\n.section .CRT$XLZ,\"dr\"\n.quad 0\n");
        let mut seed = None;
        for (generation, (size, callbacks)) in [(16, 3), (4, 1), (8, 2), (12, 1)].into_iter().enumerate() {
            let changed = t.cc_target(target, "changed.s", &format!(".section .tls$M,\"dw\"\n.p2align 2\n.globl tls_values\ntls_values:\n.fill {size},1,0xb2\n.section .CRT$XLM,\"dr\"\n{}", ".quad entry\n".repeat(callbacks)));
            let link = |fresh: bool| {
                let prefix = if fresh { "fresh" } else { "warm" };
                let output = Command::new(bald_executable())
                    .args([
                        "--no-fork",
                        "--threads=1",
                        "--stats",
                        "/incremental",
                        "/opt:noref",
                        "/nodefaultlib",
                        "/entry:entry",
                        "/subsystem:console",
                    ])
                    .arg(format!("/out:{}", t.path(&format!("{prefix}.exe")).display()))
                    .arg(&fixed)
                    .arg(&changed)
                    .env("BALD_CACHE", if fresh { "0".into() } else { t.path("warm.cache").into_os_string() })
                    .output()
                    .unwrap();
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

#[test]
fn merged_registries_reflow_independently_across_repeated_edits() {
    if !tools() {
        return;
    }
    let t = P::new();
    let fixed = t.cc_target("x86_64-pc-windows-msvc", "fixed.s", ".text\n.globl entry\nentry: ret\n.section .rdata,\"dr\"\n.quad 0x123456789abcdef0\n.section alpha$a,\"dr\"\n.long 0xaaaaaaaa\n.section alpha$z,\"dr\"\n.long 0xcccccccc\n.section beta$a,\"dr\"\n.long 0xdddddddd\n.section beta$m,\"dr\"\n.long 0xeeeeeeee\n.section beta$z,\"dr\"\n.long 0xffffffff\n");
    for (generation, count) in [3, 1, 4, 2].into_iter().enumerate() {
        let changed = t.cc_target(
            "x86_64-pc-windows-msvc",
            "changed.s",
            &format!(".section alpha$m,\"dr\"\n{}", ".long 0xbbbbbbbb\n".repeat(count)),
        );
        let log = Command::new(bald_executable())
            .args([
                "--no-fork",
                "--threads=1",
                "--stats",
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
    let prefix = if fresh { "fresh" } else { "warm" };
    let output = Command::new(bald_executable())
        .args(["--no-fork", "--threads=1", "--stats", "/incremental", "/opt:noref", "/nodefaultlib"])
        .args(["/entry:entry", "/subsystem:console"])
        .arg(format!("/out:{}", t.path(&format!("{prefix}.exe")).display()))
        .args(objects)
        .env("BALD_CACHE", if fresh { "0".into() } else { t.path("warm.cache").into_os_string() })
        .output()
        .unwrap();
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
/// none, gets them placed in suffix order: a patch cannot keep that order
/// for a namespace it does not reflow, so it declines and the link is full.
#[test]
fn markers_an_edit_adds_keep_their_suffix_order() {
    if !tools() {
        return;
    }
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
        assert!(log.contains("would break its suffix order"), "entries before: {entries_before}: {log}");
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
    if !tools() {
        return;
    }
    const START: u64 = 0x6b6b_0000_0000_00a1;
    const ENTRY_A: u64 = 0x6b6b_0000_0000_00b2;
    const ENTRY_B: u64 = 0x6b6b_0000_0000_00b3;
    const END: u64 = 0x6b6b_0000_0000_00c4;
    let target = "x86_64-pc-windows-msvc";
    let t = P::new();
    let grouped = |name: &str, suffix: &str, value: u64, pad: usize| {
        t.cc_target(
            target,
            name,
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
