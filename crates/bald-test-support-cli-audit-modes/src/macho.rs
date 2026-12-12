//! Mach-O output kinds: the file type and dyld flag of each mode, and both
//! sides of each output-kind restriction. Apple's ld64 implements all these
//! kinds; the pinned ld64.lld ignores `-r` and `-static`, so the ld64 mode
//! rules are the oracle.

use std::path::Path;

use bald_test_support_cli_audit_oracle::drivers::binary;
use bald_test_support_cli_audit_oracle::images::{MachoKind, macho_kind};
use bald_test_support_cli_audit_oracle::repr::{Repr, py_tuple};
use bald_test_support_cli_audit_oracle::text::contains;
use bald_test_support_cli_audit_runner::{Args, SENTINEL, Task, read_bytes, transport, write};

use crate::permutations;

/// Whether `run` does anything for the driver.
pub fn applies(driver: &str) -> bool {
    driver == "macho"
}

const KINDS: [(&str, u32); 5] = [("-r", 1), ("-execute", 2), ("-dylib", 6), ("-bundle", 8), ("-static", 2)];

fn kind(mode: &str) -> u32 {
    KINDS.iter().find(|(name, _)| *name == mode).map_or(0, |(_, kind)| *kind)
}

struct Case {
    flags: Vec<&'static str>,
    kind: u32,
    dynamic: bool,
    conflict: Option<&'static str>,
}

fn case(flags: &[&'static str], kind: u32, dynamic: bool, conflict: Option<&'static str>) -> Case {
    Case { flags: flags.to_vec(), kind, dynamic, conflict }
}

fn cases() -> Vec<Case> {
    let mut cases = Vec::new();
    let orders = [permutations(KINDS.len(), 1), permutations(KINDS.len(), 2)].concat();
    for order in orders {
        let flags: Vec<&str> = order.iter().map(|&index| KINDS[index].0).collect();
        let mode = if flags == ["-r", "-static"] || flags == ["-static", "-execute"] {
            flags[0]
        } else {
            flags[flags.len() - 1]
        };
        cases.push(case(&flags, kind(mode), mode == "-execute", None));
    }
    cases.extend([
        case(&["-r", "-no_pie"], 1, false, None),
        case(&["-r", "-pie", "-dylib"], 6, false, None),
        case(&["-pie", "-no_pie"], 0, false, Some("-pie and -no_pie")),
        case(&["-no_pie", "-pie"], 0, false, Some("-pie and -no_pie")),
        case(&["-r", "-pie"], 0, false, Some("-r and -pie")),
        case(&["-pie", "-r"], 0, false, Some("-r and -pie")),
    ]);
    // Check both sides of each output-kind restriction.
    let finals: &[&str] = &["-execute", "-static", "-bundle", "-dylib"];
    let all: Vec<&str> = KINDS.iter().map(|(name, _)| *name).collect();
    let restrictions: [(&[&'static str], &[&str]); 8] = [
        (&["-stack_size", "0x100000"], &["-execute", "-static"]),
        (&["-pagezero_size", "0x4000"], &["-execute", "-static"]),
        (&["-pagezero_size", "0"], &all),
        (&["-rpath", "@loader_path"], &["-execute", "-bundle", "-dylib"]),
        (&["-dyld_env", "A=B"], &["-execute"]),
        (&["-dead_strip"], finals),
        (&["-client_name", "client"], finals),
        (&["-init", "_entry"], &["-dylib"]),
    ];
    for (extra, supported) in restrictions {
        for (mode, kind) in KINDS {
            let conflict = (!supported.contains(&mode)).then_some(extra[0]);
            let flags = [&[mode][..], extra].concat();
            cases.push(case(&flags, kind, mode == "-execute", conflict));
        }
    }
    cases.extend([
        case(&["-r", "-fixup_chains"], 0, false, Some("-fixup_chains")),
        case(&["-r", "-map", "partial.map"], 0, false, Some("-map is not supported")),
    ]);
    cases
}

pub fn run(task: &mut Task<'_>, root: &Path, obj: &Path) -> Result<(), String> {
    let driver = task.driver;
    let out = root.join("macho-output");
    let stub = root.join("libSystem.tbd");
    write(
        &stub,
        b"--- !tapi-tbd-v3\narchs: [ x86_64 ]\nplatform: macosx\n\
          install-name: /usr/lib/libSystem.B.dylib\nexports:\n\
          \x20 - archs: [ x86_64 ]\n    symbols: [ dyld_stub_binder ]\n...\n",
    );
    // Place output switches before -arch on the autodetected CLI.
    let architecture: Vec<&str> = driver.flags.iter().copied().filter(|&flag| flag != "-dylib").collect();
    for Case { flags, kind, dynamic, conflict } in cases() {
        for frontend in ["universal", "standalone", "autodetect"] {
            for response in [false, true] {
                let launcher = if frontend == "autodetect" {
                    Args::default().arg(binary(&task.audit.directory, "bald")).args(["--no-fork", "--no-incremental"])
                } else {
                    task.bald(frontend, false)
                };
                let mut inputs = vec![obj];
                if dynamic || conflict == Some("-pie and -no_pie") {
                    inputs.push(&stub);
                }
                let args =
                    launcher.args(&flags).args(&architecture).args(["-e", "_entry"]).args(inputs).arg("-o").arg(&out);
                write(&out, SENTINEL);
                let result = task.invoke(args, root, response);
                let case = format!("{}/{frontend}/{}", py_tuple(&flags), transport(response));
                task.health(&case, &result);
                let image = read_bytes(&out);
                if let Some(conflict) = conflict {
                    task.check(
                        result.failed()
                            && contains(&result.stderr, conflict.as_bytes())
                            && image.as_deref() == Some(SENTINEL),
                        "macho-output-conflict",
                        &case,
                        &result,
                        &format!("expected {conflict} diagnostic and preserved output"),
                    );
                } else {
                    let actual = macho_kind(image.as_deref());
                    let expected = MachoKind { filetype: kind, dynamic: dynamic || matches!(kind, 6 | 8) };
                    task.check(
                        result.ok() && actual == Some(expected),
                        "macho-output-kind",
                        &case,
                        &result,
                        &format!("expected {}, received {}", expected.repr(), actual.repr()),
                    );
                }
            }
        }
    }
    Ok(())
}
