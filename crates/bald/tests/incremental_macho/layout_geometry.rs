use bald_test_support_incremental::{cache, checked};
use std::path::Path;
use std::process::Command;
fn link(dir: &Path, arm: bool, fresh: bool) -> String {
    checked(
        bald_test_support_macho::macho::link_command()
            .current_dir(dir)
            .args([
                "--no-fork",
                "--threads=1",
                "--stats",
                "-static",
                "-order_file",
                "order",
                "-arch",
                if arm { "arm64" } else { "x86_64" },
                "-e",
                "_entry",
                "-no_uuid",
                "-no_adhoc_codesign",
                "input.o",
                "-o",
                if fresh { "scratch/out" } else { "out" },
            ])
            .env("BALD_CACHE", cache(dir, fresh)),
    )
}
fn run(arm: bool) {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    std::fs::create_dir(dir.join("scratch")).unwrap();
    std::fs::write(dir.join("order"), "_entry\n").unwrap();
    for (step, split) in [false, true, false].into_iter().enumerate() {
        std::fs::write(
            dir.join("input.s"),
            format!(
                ".text\n.globl _entry\n_entry: ret\n{}ret\n.subsections_via_symbols\n",
                if split { ".globl _marker\n_marker:\n" } else { "" }
            ),
        )
        .unwrap();
        checked(Command::new("clang").current_dir(dir).args([
            "-target",
            if arm { "arm64-apple-macos11" } else { "x86_64-apple-macos11" },
            "-c",
            "input.s",
            "-o",
            "input.o",
        ]));
        if step > 0 {
            std::fs::remove_file(dir.join("out")).unwrap();
        }
        let log = link(dir, arm, false);
        if step > 0 {
            assert!(log.contains("incremental layout: reused 1 groups, rebuilt 0 groups"), "arm={arm}: {log}");
        }
        link(dir, arm, true);
        assert_eq!(
            bald_test_support_incremental::read_output(dir.join("out")).unwrap(),
            bald_test_support_incremental::read_output(dir.join("scratch/out")).unwrap()
        );
    }
}
#[test]
fn x86_atom_split_preserves_layout_plan() {
    run(false);
}
#[test]
fn arm_atom_split_preserves_layout_plan() {
    run(true);
}

/// A section's header size is the size of the contents placed in it. An
/// incremental link reports the same size for a custom data section as a
/// fresh link, both initially and after an edit adds an entry, so code that
/// walks the section sees only the entries the inputs define.
#[test]
fn incremental_custom_data_sections_report_their_content_size() {
    custom_section_reports_its_content_size(|i| format!(".section __DATA,__regs\n.quad _r{i}\n.quad {i}\n"));
}

/// A read-only section of the `__TEXT` segment is no different: its header
/// size is that of the contents placed in it, in an incremental link as in
/// a fresh one, initially and after an edit adds an entry.
#[test]
fn incremental_custom_text_sections_report_their_content_size() {
    custom_section_reports_its_content_size(|i| format!(".section __TEXT,__regs\n.quad {i}\n.quad {}\n", i + 10));
}

/// Link one and then two entries of 16 bytes each, as `entry` writes entry
/// `i` into section `__regs`, incrementally and fresh, for arm64 and x86_64:
/// the section's size is the same in both outputs.
fn custom_section_reports_its_content_size(entry: impl Fn(u64) -> String) {
    bald_test_support_host_tools::skip_unless!(bald_test_support_macho::macho::have_tools());
    for arm in [true, false] {
        let t = bald_test_support_macho::macho::Md::new();
        let link = |fresh: bool| {
            let output = t.path(if fresh { "fresh.dylib" } else { "out.dylib" });
            let result = Command::new(env!("CARGO_BIN_EXE_bald"))
                .args([
                    "--no-fork",
                    "--threads=1",
                    "--incremental",
                    "--stats",
                    "-arch",
                    if arm { "arm64" } else { "x86_64" },
                    "-dylib",
                    "-platform_version",
                    "macos",
                    "11",
                    "11",
                    "-install_name",
                    "/test/regs.dylib",
                ])
                .arg(t.path("regs.o"))
                .arg("-o")
                .arg(&output)
                .env("BALD_CACHE", if fresh { "0".into() } else { t.path("cache").into_os_string() })
                .output()
                .unwrap();
            bald_test_support_macho::macho::assert_success(&result, "custom section link");
            (output, String::from_utf8_lossy(&result.stderr).into_owned())
        };
        for entries in [1, 2] {
            let ret = if arm { "ret" } else { "retq" };
            let source =
                (0..entries).map(|i| format!(".text\n.globl _r{i}\n_r{i}: {ret}\n{}", entry(i))).collect::<String>();
            t.cc_for(
                if arm { "arm64-apple-macos11" } else { "x86_64-apple-macos11" },
                "regs.s",
                &format!("{source}.subsections_via_symbols\n"),
            );
            let (cached, log) = link(false);
            let (fresh, _) = link(true);
            // Mach-O patches are Unix-only (bald-macho-patch-proof); elsewhere the
            // edit links in full, and the sizes still match.
            if entries > 1 && cfg!(unix) {
                assert!(log.contains("patch-link:"), "arm={arm}: {log}");
            }
            let size = |image| bald_test_support_macho::image::section_size(image, "__regs");
            assert_eq!(size(&fresh), 16 * entries);
            assert_eq!(size(&cached), size(&fresh), "arm={arm} entries={entries}: {log}");
        }
    }
}
