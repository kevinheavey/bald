//! A real compiler-driven AArch64 leaf edit, dependency change and retry.
#![cfg(all(target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate_aarch64::{validate, validate_reserved};
use bald_validate_elf::{ReadError, parse_aarch64};
use std::fs;
use std::os::unix::process::CommandExt;
use std::process::Command;

#[test]
#[ignore = "requires executable tmpfs, Clang AArch64, qemu-aarch64 and BALD_INTERNAL_TEST_GC_LINKER"]
fn leaf_edit_and_new_dependency() {
    let linker = fs::canonicalize(std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").unwrap()).unwrap();
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("entry.S"),
        r#"
.text
.global _start
.type _start,%function
_start:
 bl leaf
 mov x8,#93
 svc #0
.size _start,.-_start
.section .note.GNU-stack,"",%progbits
"#,
    )
    .unwrap();
    fs::write(dir.join("other.c"), "int other(void){return 9;} int alias(void){return 13;}").unwrap();
    let mut prior = Vec::new();
    let names = ["entry.o", "leaf.o", "other.o"];
    for (stage, (value, status, route)) in [
        ("1", 1, "startup"),
        ("4", 4, "patch-link"),
        ("4", 4, "null-link"),
        ("other()", 9, "startup"),
        ("alias()", 13, "startup"),
        ("2", 2, "startup"),
        ("3", 3, "patch-link"),
    ]
    .into_iter()
    .enumerate()
    {
        let code = format!("int other(void); int alias(void); int leaf(void){{return {value};}}");
        fs::write(dir.join("leaf.c"), code).unwrap();
        let mut cc = Command::new("clang");
        cc.current_dir(dir).args([
            "--target=aarch64-linux-gnu",
            "-O2",
            "-ffreestanding",
            "-fno-unwind-tables",
            "-fno-asynchronous-unwind-tables",
            "-fno-pic",
            "-fno-stack-protector",
            "-c",
            "leaf.c",
        ]);
        if stage == 0 {
            cc.args(["entry.S", "other.c"]);
        }
        assert!(cc.status().unwrap().success());
        let data = names.map(|n| fs::read(dir.join(n)).unwrap());
        let inputs = data.each_ref().map(Vec::as_slice);
        let link = Command::new(&linker)
            .arg0("ld.lld")
            .current_dir(dir)
            .env("BALD_CACHE", dir.join("cache"))
            .env("BALD_INTERNAL_REPLACE_SPACING", "0")
            .args([
                "--no-fork",
                "--incremental",
                "--stats",
                "--threads=1",
                "--build-id=none",
                "-m",
                "aarch64linux",
                "-static",
                "-e",
                "_start",
                "-o",
                "out",
            ])
            .args(names)
            .output()
            .unwrap();
        assert!(link.status.success(), "{link:?}");
        let stderr = String::from_utf8_lossy(&link.stderr);
        let routes: Vec<_> = stderr
            .lines()
            .filter_map(|s| s.strip_prefix("bald:")?.trim().split_once(':').map(|x| x.0))
            .filter(|s| matches!(*s, "startup" | "null-link" | "patch-link" | "replace-link"))
            .collect();
        assert_eq!(routes, [route], "{stderr}");
        let out = dir.join("out");
        let image = fs::read(&out).unwrap();
        let report = validate_reserved(&inputs, &image).unwrap();
        assert_eq!((report.sections, report.fields), (3, 1 + usize::from(value.ends_with("()"))));
        let code = Command::new("qemu-aarch64").arg(out).status().unwrap().code();
        assert_eq!(code, Some(status));
        if stage == 0 {
            assert!(validate(&inputs, &image).is_err());
            let elf = parse_aarch64(&image).unwrap();
            let text = elf.sections.iter().find(|s| s.name == b".text").unwrap();
            let header = elf.phoff as usize + (elf.segments.len() - 1) * 56;
            for (at, reason) in [
                (header + 24, "reserved program headers"),
                (text.offset as usize + 12, "padding"),
                ((text.offset + text.size - 1) as usize, "final text reservation"),
            ] {
                let mut bad = image.clone();
                bad[at] ^= 1;
                assert!(matches!(validate_reserved(&inputs, &bad), Err(ReadError::Malformed(s)) if s.contains(reason)));
            }
        } else if route == "null-link" {
            assert_eq!(image, prior);
        } else {
            let result = validate_reserved(&inputs, &prior);
            assert!(matches!(&result, Err(ReadError::Malformed(_))), "{result:?}");
            if value == "alias()" {
                assert!(matches!(result, Err(ReadError::Malformed(s)) if s.contains("branch")));
            }
        }
        prior = image;
    }
}
