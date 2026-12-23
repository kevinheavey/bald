use std::ffi::OsStr;
use std::fs;
use std::path::Path;
use std::process::Command;

use super::{assert_checked, available, linker, llvm_tool, macho_sources::SOURCES, sources, stdout, verify};

fn check_macho(arch: &str) {
    let objdump = llvm_tool("LLVM_OBJDUMP", "llvm-objdump");
    if !available(OsStr::new("clang")) || !available(&objdump) {
        eprintln!("skipping: Mach-O relocation verification: requires clang and llvm-objdump");
        return;
    }
    let bald = linker();
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    sources(root, SOURCES);
    let triple = format!("--target={arch}-apple-macos11");
    for level in ["-O0", "-O2"] {
        let mut objects = Vec::new();
        for (name, _) in SOURCES {
            let source = root.join(name);
            let object = source.with_extension("o");
            let mut clang = Command::new("clang");
            clang.args([triple.as_str(), "-c", level, "-g", "-w"]);
            if *name == "common.c" {
                clang.arg("-fcommon");
            }
            if name.ends_with(".cpp") {
                clang.arg("-fexceptions");
            }
            stdout(clang.arg(source).arg("-o").arg(&object));
            objects.push(object);
        }
        for version in ["11.0", "13.0"] {
            for (label, flags) in
                [("default", &[][..]), ("dead-strip", &["-dead_strip"]), ("icf", &["--icf=all"]), ("opt", &["-O1"])]
            {
                let tag = format!("{arch}{level}-{version}-{label}");
                let image = root.join(format!("{tag}.dylib"));
                let map = root.join(format!("{tag}.map"));
                stdout(
                    Command::new(&bald)
                        .env_clear()
                        .envs([
                            ("BALD_CACHE", "0"),
                            ("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL", "0"),
                            ("PATH", "/usr/bin:/bin"),
                        ])
                        .args([
                            "--no-fork",
                            "-arch",
                            arch,
                            "-platform_version",
                            "macos",
                            version,
                            version,
                            "-dylib",
                            "-undefined",
                            "dynamic_lookup",
                        ])
                        .args(flags)
                        .arg("-map")
                        .arg(&map)
                        .arg("-o")
                        .arg(&image)
                        .args(&objects),
                );
                let result = verify("macho", &image, &map, &objdump, None);
                assert_checked(&result, &tag, 20);
                if (arch, level, version, label) == ("arm64", "-O0", "13.0", "default") {
                    reject_wrong_branch(root, &image, &map, &objdump);
                }
            }
        }
    }
}

fn reject_wrong_branch(root: &Path, image: &Path, map: &Path, objdump: &OsStr) {
    let disassembly = stdout(Command::new(objdump).args(["--macho", "-d", "--no-show-raw-insn"]).arg(image));
    let branch = disassembly.lines().find(|line| line.contains("\tbl\t")).unwrap();
    let branch = u64::from_str_radix(branch.split(':').next().unwrap().trim(), 16).unwrap();
    let sections = stdout(Command::new(objdump).args(["--macho", "--section-headers"]).arg(image));
    let text = sections.lines().find(|line| line.contains(" __text ")).unwrap();
    let address = u64::from_str_radix(text.split_whitespace().nth(3).unwrap(), 16).unwrap();
    let headers = stdout(Command::new(objdump).args(["--macho", "--private-headers"]).arg(image));
    let section = headers.split_once("sectname __text").unwrap().1;
    let offset: u64 = section.split_once("offset ").unwrap().1.split_whitespace().next().unwrap().parse().unwrap();
    let at = usize::try_from(offset + branch - address).unwrap();
    let mut data = fs::read(image).unwrap();
    let branch = u32::from_le_bytes(data[at..at + 4].try_into().unwrap());
    data[at..at + 4].copy_from_slice(&branch.wrapping_add(1).to_le_bytes());
    let changed = root.join("wrong-branch.dylib");
    fs::write(&changed, data).unwrap();
    let result = verify("macho", &changed, map, objdump, None);
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(!result.status.success() && stdout.contains("BRANCH26 WRONG"), "{stdout}");
}

#[test]
#[ignore = "requires Bald, Clang, LLVM binutils, and managed Python"]
fn arm64_relocations_match() {
    check_macho("arm64");
}

#[test]
#[ignore = "requires Bald, Clang, LLVM binutils, and managed Python"]
fn x86_64_relocations_match() {
    check_macho("x86_64");
}
