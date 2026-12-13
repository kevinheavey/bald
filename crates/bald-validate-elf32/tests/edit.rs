//! Exercise reserved text slots through a same-size data edit and a
//! changed call target (i386) or changed instruction set (ARM bridge).
#![cfg(all(target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]
use bald_validate_elf::ReadError;
use bald_validate_elf32::{validate_arm_reserved, validate_i386_reserved};
use object::read::elf::{FileHeader, SectionHeader};
use object::{LittleEndian as Le, elf};
use std::fs;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

fn compile(dir: &Path, source: &str, arm: bool, thumb: bool) {
    let mut cc = Command::new("clang");
    if arm {
        cc.args(["--target=armv7-linux-gnueabi", if thumb { "-mthumb" } else { "-marm" }]);
    } else {
        cc.args(["--target=i386-linux-gnu", "-fcf-protection=none"]);
    }
    let result = cc
        .current_dir(dir)
        .args([
            "-O2",
            "-ffreestanding",
            "-fno-pic",
            "-fno-stack-protector",
            "-fno-unwind-tables",
            "-fno-asynchronous-unwind-tables",
            "-c",
            source,
        ])
        .output()
        .unwrap();
    assert!(result.status.success(), "{cc:?} {result:?}");
}

#[test]
#[ignore = "requires executable tmpfs, Clang, qemu-arm, qemu-i386 and BALD_INTERNAL_TEST_GC_LINKER"]
fn real_edit_streams() {
    exercise(false);
    exercise(true);
}

fn exercise(arm: bool) {
    let linker = fs::canonicalize(std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").unwrap()).unwrap();
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures").join(if arm { "arm" } else { "" });
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let validate = if arm { validate_arm_reserved } else { validate_i386_reserved };
    let (source, values, names, qemu) = if arm {
        ("bridge.S", "compute.c", ["start.o", "bridge.o", "compute.o"], "qemu-arm")
    } else {
        ("work.c", "values.c", ["start.o", "work.o", "values.o"], "qemu-i386")
    };
    fs::copy(fixtures.join("start.S"), dir.join("start.S")).unwrap();
    compile(dir, "start.S", arm, false);
    let src = fs::read_to_string(fixtures.join(source)).unwrap();
    let init = fs::read_to_string(fixtures.join(values)).unwrap();
    let mut previous = Vec::new();
    let data_route = if arm { "startup" } else { "patch-link" };
    for (delta, switch, route) in [
        (7, false, "startup"),
        (11, false, data_route),
        (11, false, "null-link"),
        (11, true, "startup"),
        (13, true, data_route),
        (13, false, "startup"),
    ] {
        fs::write(dir.join(source), src.replace("calc", if switch { "other" } else { "calc" })).unwrap();
        fs::write(dir.join(values), init.replace("delta = 7", &format!("delta = {delta}"))).unwrap();
        compile(dir, source, arm, !switch);
        compile(dir, values, arm, false);
        let data = names.map(|name| fs::read(dir.join(name)).unwrap());
        let inputs = data.each_ref().map(Vec::as_slice);
        let result = Command::new(&linker)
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
                if arm { "armelf_linux_eabi" } else { "elf_i386" },
                "-static",
                "-e",
                "_start",
                "-o",
                "out",
            ])
            .args(names)
            .output()
            .unwrap();
        assert!(result.status.success(), "{result:?}");
        let stderr = String::from_utf8_lossy(&result.stderr);
        let routes: Vec<_> = stderr
            .lines()
            .filter_map(|s| s.strip_prefix("bald:")?.trim().split_once(':').map(|x| x.0))
            .filter(|s| matches!(*s, "startup" | "null-link" | "patch-link" | "replace-link"))
            .collect();
        assert_eq!(routes, [route], "{stderr}");
        let out = dir.join("out");
        let image = fs::read(&out).unwrap();
        let report = validate(&inputs, &image).unwrap();
        assert_eq!((report.sections, report.fields), (6, if arm { 9 } else { 11 }));
        let status = 35 + delta + i32::from(!arm && switch);
        assert_eq!(Command::new(qemu).arg(&out).status().unwrap().code(), Some(status));
        if previous.is_empty() {
            let h = elf::FileHeader32::<Le>::parse(image.as_slice()).unwrap();
            let text = h.sections(Le, image.as_slice()).unwrap().section_by_name(Le, b".text").unwrap().1;
            let at = text.sh_offset(Le) as usize;
            for (where_, reason) in [
                (at + if arm { 12 } else { 14 }, "alignment padding"),
                (at + text.sh_size(Le) as usize - 1, "final text reservation"),
                (52 + 32 * (h.e_phnum(Le) as usize - 1) + 12, "reserved ELF32 headers"),
            ] {
                let mut bad = image.clone();
                bad[where_] ^= 1;
                let result = validate(&inputs, &bad);
                assert!(matches!(&result,Err(ReadError::Malformed(msg))if msg.contains(reason)), "{reason} {result:?}");
            }
        } else if route == "null-link" {
            assert_eq!(previous, image);
        } else {
            let stale = validate(&inputs, &previous);
            assert!(matches!(&stale, Err(ReadError::Malformed(_))), "{stale:?}");
        }
        previous = image;
    }
}
