#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::{bald_as, elf_tools::available};
use bald_test_support_drivers::{CheckedCommand, uncached};
use bald_test_support_host_tools::skip_unless;
use std::process::{Command, Stdio};

/// A build step that rewrites an object in place truncates it first. A link
/// that has the object mapped must fail with an error, not dump core, and
/// leave neither an output nor a working file.
#[test]
fn an_input_shortened_during_the_link_is_an_error() {
    skip_unless!(available("mkfifo"), "skipping: mkfifo unavailable");
    let Some(mut t) = TestDir::x86_64() else { return };
    let note = ".section .note.GNU-stack,\"\",@progbits\n";
    let large = format!(".globl large\nlarge: ret\n.section .rodata\n.zero 50000000\n{note}");
    let large = t.obj("large.s", &large, &[]);
    let start = t.obj("start.s", &format!(".globl _start\n_start: call large\n{note}"), &[]);
    let start = std::fs::read(start).unwrap();
    let pipe = t.path("start.pipe");
    Command::new("mkfifo").arg(&pipe).checked_as("mkfifo");
    let directory = pipe.parent().unwrap();
    let output = directory.join("shortened.out");
    let complete = std::fs::read(&large).unwrap();
    for fork in ["--fork", "--no-fork"] {
        std::fs::write(&large, &complete).unwrap();
        let link = uncached(bald_as(directory, "ld.lld"))
            .args([fork, "-o"])
            .arg(&output)
            .arg(&large)
            .arg(&pipe)
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        // Opening the pipe waits for the linker, which has the first input
        // mapped once it reads the next one.
        let mut writer = std::fs::OpenOptions::new().write(true).open(&pipe).unwrap();
        std::fs::File::create(&large).unwrap();
        // The linker can notice, and end, before it has read the pipe.
        if let Err(error) = std::io::Write::write_all(&mut writer, &start) {
            assert_eq!(error.kind(), std::io::ErrorKind::BrokenPipe);
        }
        drop(writer);
        let result = link.wait_with_output().unwrap();
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.code(), Some(1), "{fork}: {:?} {stderr}", result.status);
        assert!(stderr.contains("cut the file short"), "{fork}: {stderr}");
        assert!(!output.exists(), "{fork}: {stderr}");
        let left = std::fs::read_dir(directory).unwrap().map(|entry| entry.unwrap().file_name());
        let left: Vec<_> = left.filter(|name| name.to_string_lossy().contains("shortened.out")).collect();
        assert!(left.is_empty(), "{fork}: {left:?}");
    }
}
