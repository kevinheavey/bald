//! What Windows asks of a patched output: no writer after the link, and a
//! copy that comes back after the build deleted the output.
#![cfg(windows)]

use bald_test_support_drivers::CheckedCommand;
use bald_test_support_macho::macho::{Md, have_tools, link_command};
use std::path::Path;

/// A build may open the output as soon as the link returns, letting nobody
/// write to it, as CMake's `file(INSTALL)` does. rustc deletes it first.
#[test]
fn patched_outputs_have_no_writer_when_the_link_returns() {
    use std::os::windows::fs::OpenOptionsExt as _;
    bald_test_support_host_tools::skip_unless!(have_tools());
    for (sign, deleted) in [("-adhoc_codesign", false), ("-no_adhoc_codesign", false), ("-adhoc_codesign", true)] {
        let t = Md::new();
        let object = |value: u32| {
            // Large enough that its pages are written by more than one thread.
            let source = format!("char large[24 << 20] = {{1}};\nint f(int x) {{ return x + {value}; }}\n");
            t.cc_for("arm64-apple-macos11", "input.c", &source)
        };
        let link = |out: &Path, cache: &std::ffi::OsStr| {
            let mut command = link_command();
            command.args(["-dylib", "-install_name", "/x", "-platform_version", "macos", "11", "11"]);
            command.args([sign, "--incremental", "--stats", "--fork"]).env("BALD_CACHE", cache);
            command.arg("-o").arg(out).arg(t.path("input.o")).checked_output().stderr
        };
        let (out, cache) = (t.path("out.dylib"), t.path("cache"));
        std::fs::create_dir(t.path("fresh")).unwrap();
        let fresh = t.path("fresh").join("out.dylib");
        let mut patches = 0;
        for value in 1..7 {
            assert_eq!(object(value), t.path("input.o"));
            if deleted && value > 1 {
                std::fs::remove_file(&out).unwrap();
            }
            let log = link(&out, cache.as_os_str());
            let opened = std::fs::File::options().read(true).share_mode(1).open(&out);
            assert!(opened.is_ok(), "{sign} {deleted} {value}: {opened:?}");
            drop(opened);
            patches += usize::from(String::from_utf8_lossy(&log).contains("patch-link:"));
            link(&fresh, "0".as_ref());
            assert!(std::fs::read(&out).unwrap() == std::fs::read(&fresh).unwrap(), "{sign} {deleted} {value}");
        }
        assert!(patches >= 4, "{sign} {deleted}: {patches} patches");
    }
}

/// A patch writes the last page whole, then cuts the file to its length.
/// Windows refuses that while the file is mapped, which made each such link full.
#[test]
fn unsigned_outputs_that_grow_are_patched() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let t = Md::new();
    let large = t.cc_for("arm64-apple-macos11", "large.c", "char large[2 << 20] = {1};\n");
    let (out, mut length) = (t.path("out.dylib"), 0);
    for edit in 1..5 {
        let name = "n".repeat(edit * 40);
        let source = format!("int f(void) {{ return {edit}; }}\nint {name}(void) {{ return 1; }}\n");
        let input = t.cc_for("arm64-apple-macos11", "input.c", &source);
        let mut command = link_command();
        command.args(["-dylib", "-install_name", "/x", "-platform_version", "macos", "11", "11"]);
        command.args(["-no_adhoc_codesign", "--incremental", "--stats"]).env("BALD_CACHE", t.path("cache"));
        let log = command.arg("-o").arg(&out).args([&input, &large]).checked_output().stderr;
        let log = String::from_utf8_lossy(&log);
        assert!(edit == 1 || log.contains("patch-link:"), "{edit}: {log}");
        let old = std::mem::replace(&mut length, std::fs::metadata(&out).unwrap().len());
        assert!(length > old, "{edit}: {length} after {old}");
    }
}
