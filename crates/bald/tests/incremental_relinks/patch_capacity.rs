//! Capacity refusals must precede expensive proofs without losing reuse of
//! large pinned contributions that need no room in the patch segments.
use bald_test_support_incremental::{checked, linked_output, x86_64_asm};
use std::path::Path;
use std::process::Command;

fn link(dir: &Path, cold: bool, inputs: &[&str]) -> String {
    checked(
        crate::support::relink_command(dir, cold)
            .args([
                "--no-fork",
                "--threads=1",
                "--incremental",
                "--stats",
                "--build-id=none",
                "--eh-frame-hdr",
                "-e",
                "entry",
                "-o",
                if cold { "fresh" } else { "out" },
            ])
            .args(inputs),
    )
}

fn broad_local_data(unwind: bool) {
    let dir = &bald_test_support_drivers::scratch_dir();
    x86_64_asm(
        dir,
        "entry",
        &format!(
            ".text\n.globl entry\nentry: {}\n.section .note.GNU-stack,\"\",@progbits\n",
            if unwind { ".cfi_startproc\nret\n.cfi_endproc" } else { "ret" }
        ),
    );
    for (name, value) in [("base", 1), ("body", 2), ("next", 3)] {
        x86_64_asm(
            dir,
            name,
            &format!(
                ".data\n.local payload\npayload: .quad entry\n.fill 256,1,{value}\n.section .note.GNU-stack,\"\",@progbits\n"
            ),
        );
    }
    let limit = bald_performance_policy::fast_relink::PRODUCTION.patch_count_limit();
    let inputs: Vec<_> = (0..limit + 1).map(|i| format!("input-{i}.o")).collect();
    std::fs::write(dir.join("inputs.rsp"), inputs.join("\n")).unwrap();
    for variant in ["base", "body"] {
        for path in &inputs {
            std::fs::copy(dir.join(format!("{variant}.o")), dir.join(path)).unwrap();
        }
        let log = link(dir, false, &["entry.o", "@inputs.rsp"]);
        if variant == "body" {
            // More objects than a patch lays out sooner than a link, which
            // is told before the room they would need is measured: as soon
            // as they are found to have changed.
            let reason =
                if unwind { "InspectionFilePolicy { candidates: " } else { "no unwind tables for re-placement" };
            assert!(log.contains(reason), "{log}");
            assert!(!log.contains("replace-prove:"), "{log}");
            assert!(!log.contains("replace-inputs:") && !log.contains("replace-scan:"), "{log}");
        }
    }
    link(dir, true, &["entry.o", "@inputs.rsp"]);
    assert_eq!(linked_output(dir), std::fs::read(dir.join("fresh")).unwrap());
    assert!(link(dir, false, &["entry.o", "@inputs.rsp"]).contains("null-link"));
    std::fs::copy(dir.join("next.o"), dir.join(&inputs[0])).unwrap();
    let log = link(dir, false, &["entry.o", "@inputs.rsp"]);
    assert!(log.contains("patch-link"), "{log}");
    link(dir, true, &["entry.o", "@inputs.rsp"]);
    assert_eq!(linked_output(dir), std::fs::read(dir.join("fresh")).unwrap());
}

#[test]
#[cfg(target_os = "linux")]
fn broad_local_data_declines_before_old_placements_and_binding_scans() {
    broad_local_data(true);
}

#[test]
fn unsupported_output_declines_before_foreign_input_proof() {
    broad_local_data(false);
}

fn localized_resize_without_unwind_tables(unwind: bool) {
    let dir = &bald_test_support_drivers::scratch_dir();
    x86_64_asm(
        dir,
        "entry",
        &format!(
            ".text\n.globl entry\nentry: {}\n.section .note.GNU-stack,\"\",@progbits\n",
            if unwind { ".cfi_startproc\nret\n.cfi_endproc" } else { "ret" }
        ),
    );
    let inputs = ["entry.o", "input.o", if unwind { "--no-eh-frame-hdr" } else { "--eh-frame-hdr" }];
    for (size, value) in [(4096, 1), (4112, 2), (4112, 3)] {
        x86_64_asm(
            dir,
            "input",
            &format!(
                ".data\n.local payload\npayload: .quad entry\n.fill {size},1,{value}\n.section .note.GNU-stack,\"\",@progbits\n"
            ),
        );
        let log = link(dir, false, &inputs);
        if value == 2 {
            assert!(log.contains("no unwind tables for re-placement"), "{log}");
            for phase in ["replace-scan:", "replace-plan:"] {
                assert!(!log.contains(phase), "{log}");
            }
        } else if value == 3 {
            assert!(log.contains("patch-link"), "{log}");
        }
        link(dir, true, &inputs);
        assert_eq!(linked_output(dir), std::fs::read(dir.join("fresh")).unwrap());
        assert!(link(dir, false, &inputs).contains("null-link"));
    }
}

#[test]
fn localized_resize_without_eh_frame_declines_before_binding_scan() {
    localized_resize_without_unwind_tables(false);
}

#[test]
fn localized_resize_without_eh_frame_header_declines_before_binding_scan() {
    localized_resize_without_unwind_tables(true);
}

#[test]
#[cfg(target_os = "linux")]
fn localized_resize_without_unwind_declines_before_binding_scan() {
    let dir = &bald_test_support_drivers::scratch_dir();
    x86_64_asm(
        dir,
        "entry",
        ".text\n.globl entry\nentry: movzbl payload(%rip),%edi\nmov $60,%eax\nsyscall\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    for (name, size, value) in [("base", 4096, 1), ("resize", 4112, 2)] {
        x86_64_asm(
            dir,
            name,
            &format!(
                ".data\n.globl payload\npayload: .fill {size},1,{value}\n.section .note.GNU-stack,\"\",@progbits\n"
            ),
        );
    }
    std::fs::copy(dir.join("base.o"), dir.join("input.o")).unwrap();
    link(dir, false, &["entry.o", "input.o"]);
    std::fs::copy(dir.join("resize.o"), dir.join("input.o")).unwrap();
    let log = link(dir, false, &["entry.o", "input.o"]);
    assert!(log.contains("no unwind tables for re-placement"), "{log}");
    assert!(!log.contains("replace-inputs:"), "{log}");
    assert!(!log.contains("replace-scan:"), "{log}");
    assert!(!log.contains("replace-plan:"), "{log}");
    link(dir, true, &["entry.o", "input.o"]);
    assert_eq!(linked_output(dir), std::fs::read(dir.join("fresh")).unwrap());
    assert_eq!(Command::new(dir.join("out")).status().unwrap().code(), Some(2));
}

#[test]
#[cfg(target_os = "linux")]
fn an_unselected_rlib_definition_can_change_without_unwind_tables() {
    let dir = &bald_test_support_drivers::scratch_dir();
    x86_64_asm(
        dir,
        "entry",
        ".text\n.globl entry\nentry: call f\nmov %eax,%edi\nmov $60,%eax\nsyscall\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    x86_64_asm(dir, "f", ".text\n.globl f\nf: mov $7,%eax\nret\n.section .note.GNU-stack,\"\",@progbits\n");
    std::fs::write(dir.join("lib.rmeta"), b"metadata").unwrap();
    for extra in ["", ".globl extra\nextra: ret\n"] {
        x86_64_asm(
            dir,
            "unused",
            &format!(".text\n.globl unused\nunused: ret\n{extra}.section .note.GNU-stack,\"\",@progbits\n"),
        );
        checked(Command::new("llvm-ar").current_dir(dir).args(["rcs", "input.rlib", "f.o", "unused.o", "lib.rmeta"]));
        let log = link(dir, false, &["entry.o", "input.rlib"]);
        if !extra.is_empty() {
            assert!(log.contains("null-link"), "{log}");
        }
    }
    link(dir, true, &["entry.o", "input.rlib"]);
    assert_eq!(linked_output(dir), std::fs::read(dir.join("fresh")).unwrap());
    for output in ["out", "fresh"] {
        assert_eq!(Command::new(dir.join(output)).status().unwrap().code(), Some(7));
    }
}

#[test]
#[cfg(target_os = "linux")]
fn pinned_data_larger_than_patch_capacity_still_replaces_in_place() {
    let dir = &bald_test_support_drivers::scratch_dir();
    x86_64_asm(
        dir,
        "entry",
        ".text\n.globl entry\nentry: .cfi_startproc\nmovzbl payload(%rip),%edi\nmov $60,%eax\nsyscall\n.cfi_endproc\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    for (name, value, alias) in [("base", 1, ""), ("body", 2, ".globl alias\n.set alias,payload\n")] {
        x86_64_asm(
            dir,
            name,
            &format!(
                ".data\n.globl payload\npayload: .fill 524288,1,{value}\n{alias}.section .note.GNU-stack,\"\",@progbits\n"
            ),
        );
    }
    std::fs::copy(dir.join("base.o"), dir.join("input.o")).unwrap();
    link(dir, false, &["entry.o", "input.o"]);
    std::fs::copy(dir.join("body.o"), dir.join("input.o")).unwrap();
    let log = link(dir, false, &["entry.o", "input.o"]);
    assert!(log.contains("replace-link"), "{log}");
    link(dir, true, &["entry.o", "input.o"]);
    for output in ["out", "fresh"] {
        assert_eq!(Command::new(dir.join(output)).status().unwrap().code(), Some(2));
    }
}

/// A build that archives its objects is told that an edit rebuilds more
/// than a patch places sooner than a link from the archive's headers: a
/// member of another size than it was has changed. The archive is not read
/// to find that out, nor its members proved.
#[test]
fn a_resized_archive_member_past_the_limit_declines_before_the_archive_is_read() {
    let dir = &bald_test_support_drivers::scratch_dir();
    let entry = ".text\n.globl entry\nentry: .cfi_startproc\nlea big(%rip), %rax\nret\n.cfi_endproc\n";
    x86_64_asm(dir, "entry", &format!("{entry}.section .note.GNU-stack,\"\",@progbits\n"));
    let member = |bytes: usize| {
        let asm = format!(".data\n.globl big\nbig: .fill {bytes},1,7\n.section .note.GNU-stack,\"\",@progbits\n");
        x86_64_asm(dir, "big", &asm);
        let _ = std::fs::remove_file(dir.join("libbig.a"));
        checked(Command::new("ar").current_dir(dir).args(["rcs", "libbig.a", "big.o"]));
    };
    member(5 << 20);
    link(dir, false, &["entry.o", "libbig.a"]);
    member((5 << 20) + 64);
    let log = link(dir, false, &["entry.o", "libbig.a"]);
    assert!(log.contains("re-place not tried: its changed inputs: InspectionBytePolicy"), "{log}");
    assert!(!log.contains("replace-inputs:") && !log.contains("replace-declined:"), "{log}");
}

/// Cargo rebuilds each library that depends on the crate edited, and few of their members changed. Whether those are more
/// than a patch places is told by what the full link noted of each as the libraries are read, before any is proved. An
/// edit of one small member among as many rebuilt bytes is patched.
#[test]
#[cfg(target_os = "linux")]
fn members_that_keep_their_size_decline_past_the_limit_and_not_by_the_size_of_their_archives() {
    let stack = ".section .note.GNU-stack,\"\",@progbits\n";
    for (edited, patched) in [(&["big0", "big1", "big2"][..], false), (&["small"], true)] {
        let dir = &bald_test_support_drivers::scratch_dir();
        let calls = "mov big0(%rip), %edi\nadd big1(%rip), %edi\nadd big2(%rip), %edi\nadd small(%rip), %edi\n";
        let entry =
            format!(".text\n.globl entry\nentry: .cfi_startproc\n{calls}mov $60, %eax\nsyscall\n.cfi_endproc\n");
        x86_64_asm(dir, "entry", &format!("{entry}{stack}"));
        // Every library is written again by a build, whatever changed in it.
        let build = |edit: bool| {
            for (name, bytes) in [("big0", 3 << 20), ("big1", 3 << 20), ("big2", 3 << 20), ("small", 4)] {
                let value = 1 + u8::from(edit && edited.contains(&name));
                // (Bytes that go from one section to another leave no patch in place.)
                let (more, rest) = (bytes + 64 * usize::from(value), 256 - 64 * usize::from(value));
                let data = format!(".data\n.globl {name}\n{name}: .long {value}\n.fill {more},1,{value}\n");
                let data = format!("{data}.section .rodata\n.fill {rest},1,{value}\n");
                x86_64_asm(dir, name, &format!("{data}{stack}"));
                let library = format!("lib{name}.a");
                let _ = std::fs::remove_file(dir.join(&library));
                checked(Command::new("ar").current_dir(dir).args(["rcs", &library, &format!("{name}.o")]));
            }
        };
        let inputs = ["entry.o", "libbig0.a", "libbig1.a", "libbig2.a", "libsmall.a"];
        build(false);
        link(dir, false, &inputs);
        build(true);
        let log = link(dir, false, &inputs);
        assert_eq!(log.contains("replace-link"), patched, "{log}");
        if !patched {
            assert!(log.contains("re-place not tried: its changed inputs: InspectionBytePolicy"), "{log}");
            assert!(!log.contains("replace-declined:"), "{log}");
        }
        let status = Command::new(dir.join("out")).status().unwrap().code();
        assert_eq!(status, Some(4 + edited.len() as i32), "{log}");
    }
}

/// Debug information costs a patch little for its size: an edit of objects
/// that are mostly that is patched where one of as much data is not.
#[test]
#[cfg(target_os = "linux")]
fn debug_information_counts_little_toward_the_limit() {
    let (debug, data) = (".section .debug_ranges,\"\",@progbits", ".section .rodata");
    // (A small program is linked in full too soon for that.)
    for (section, program, patched) in [(debug, 8, true), (data, 8, false), (debug, 0, false)] {
        let dir = &bald_test_support_drivers::scratch_dir();
        let entry = ".text\n.globl entry\nentry: .cfi_startproc\ncall body\nud2\n.cfi_endproc\n";
        let stack = ".section .note.GNU-stack,\"\",@progbits\n";
        x86_64_asm(dir, "entry", &format!("{entry}{stack}"));
        x86_64_asm(dir, "rest", &format!(".data\n.fill {},1,7\n{stack}", program << 20));
        for (name, status, room) in [("base", 1, 0), ("body", 2, 64)] {
            let code = format!(".fill {room},1,0x90\nmov $60, %eax\nmov ${status}, %edi\nsyscall\nud2\n");
            let text = format!(".text\n.globl body\nbody: .cfi_startproc\n{code}.cfi_endproc\n{section}\n");
            let asm = format!("{text}.fill {},1,7\n.section .rodata\n.fill {},1,7\n{stack}", 2 << 20, 512 << 10);
            x86_64_asm(dir, name, &asm);
        }
        std::fs::copy(dir.join("base.o"), dir.join("input.o")).unwrap();
        link(dir, false, &["entry.o", "rest.o", "input.o"]);
        std::fs::copy(dir.join("body.o"), dir.join("input.o")).unwrap();
        let log = link(dir, false, &["entry.o", "rest.o", "input.o"]);
        assert_eq!(log.contains("replace-link"), patched, "{log}");
        assert_eq!(log.contains("not tried: its changed inputs: InspectionBytePolicy"), !patched, "{log}");
        assert_eq!(Command::new(dir.join("out")).status().unwrap().code(), Some(2));
    }
}

/// A build can make a file part of the program anew each time: the first patch leaves room for more constants than the
/// program would get for its size, and the edits after it are patched too.
#[test]
#[cfg(target_os = "linux")]
fn the_first_patch_has_room_for_an_edit_with_more_constants_than_the_program() {
    let dir = &bald_test_support_drivers::scratch_dir();
    let stack = ".section .note.GNU-stack,\"\",@progbits\n";
    let entry = "entry: .cfi_startproc\nmovzbl page+7(%rip), %edi\nmov $60, %eax\nsyscall\nud2\n.cfi_endproc\n";
    x86_64_asm(dir, "entry", &format!(".text\n.globl entry\n{entry}{stack}"));
    let build = |value: u8| {
        // (Each is longer than the last, so that none is patched in place.)
        let page =
            format!(".section .rodata\n.globl page\npage: .fill {},1,{value}\n", (600 << 10) + 64 * u32::from(value));
        x86_64_asm(dir, "page", &format!("{page}{stack}"));
    };
    x86_64_asm(dir, "page", &format!(".section .rodata\n.globl page\npage: .fill 64,1,1\n{stack}"));
    link(dir, false, &["entry.o", "page.o"]);
    for value in 2..7 {
        build(value);
        let log = link(dir, false, &["entry.o", "page.o"]);
        assert!(log.contains("replace-link"), "{value}: {log}");
        assert_eq!(Command::new(dir.join("out")).status().unwrap().code(), Some(value.into()), "{log}");
    }
}

/// Each patch leaves the debug information it replaces in the file. A full
/// link makes the file small again before that is many times the program.
#[test]
#[cfg(target_os = "linux")]
fn patches_do_not_grow_debug_information_without_end() {
    let dir = &bald_test_support_drivers::scratch_dir();
    let entry = ".text\n.globl entry\nentry: .cfi_startproc\ncall body\nud2\n.cfi_endproc\n";
    x86_64_asm(dir, "entry", &format!("{entry}.section .note.GNU-stack,\"\",@progbits\n"));
    let debug = 2 << 20;
    for (name, status, room) in [("base", 1, 0), ("body", 2, 64)] {
        let code = format!(".fill {room},1,0x90\nmov $60, %eax\nmov ${status}, %edi\nsyscall\nud2\n");
        let text = format!(".text\n.globl body\nbody: .cfi_startproc\n{code}.cfi_endproc\n");
        let info = format!(".section .debug_ranges,\"\",@progbits\n.fill {debug},1,7\n");
        x86_64_asm(dir, name, &format!("{text}{info}.section .note.GNU-stack,\"\",@progbits\n"));
    }
    let (mut patched, mut compacted) = (0, 0);
    for edit in 0..16 {
        let (name, status) = [("base", 1), ("body", 2)][edit % 2];
        std::fs::copy(dir.join(format!("{name}.o")), dir.join("input.o")).unwrap();
        let log = link(dir, false, &["entry.o", "input.o"]);
        patched += usize::from(log.contains("replace-link"));
        compacted += usize::from(log.contains(".debug_ranges has grown to what a full link makes small again"));
        let size = std::fs::metadata(dir.join("out")).unwrap().len();
        assert!(size < 32 * debug, "{size} bytes after {edit} edits: {log}");
        assert_eq!(Command::new(dir.join("out")).status().unwrap().code(), Some(status));
    }
    assert!(patched >= 10 && compacted >= 1, "{patched} patched, {compacted} compacted");
}
