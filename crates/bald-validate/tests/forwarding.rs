#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate::{Error, Options, RawHistory};
use bald_validate_invocation::Driver;
use std::fs;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

fn assemble(dir: &Path, file: &str, source: &str) -> Vec<u8> {
    fs::write(dir.join("code.s"), format!("{source}\n.section .note.GNU-stack,\"\",@progbits\n")).unwrap();
    let result = Command::new("as").current_dir(dir).args(["code.s", "-o", file]).output().unwrap();
    assert!(result.status.success(), "{result:?}");
    fs::read(dir.join(file)).unwrap()
}

fn pair(dir: &Path, name: &str, value: u8, growth: u32) -> Vec<u8> {
    let alias = if name == "two" { ".globl twin; .set twin,two" } else { "" };
    assemble(
        dir,
        &format!("{name}.o"),
        &format!(
            r#"
    .section .text.{name},"ax"
    .globl {name}
    .type {name},@function
{name}:
    .cfi_startproc
    call local_fn
    .rept {growth}
    nop
    .endr
    ret
    .cfi_endproc
    .size {name},.-{name}
    {alias}
    .section .text.local_fn,"ax"
    .local local_fn
    .type local_fn,@function
local_fn:
    .cfi_startproc
    mov ${value},%eax
    .rept {growth}
    nop
    .endr
    ret
    .cfi_endproc
    .size local_fn,.-local_fn
"#
        ),
    )
}

#[test]
#[ignore = "requires Bald and a filesystem that supports in-place updates"]
fn moved_aliases_and_repeated_local_names_keep_their_callers() {
    let linker = fs::canonicalize(std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").unwrap()).unwrap();
    for (name, driver) in [("ld.bfd", Driver::Gnu), ("ld.lld", Driver::Lld)] {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        let entry = assemble(
            dir,
            "entry.o",
            r#"
    .section .text.entry,"ax"
    .globl _start
    .type _start,@function
_start:
    .cfi_startproc
    call one
    call two
    call twin
    ret
    .cfi_endproc
    .size _start,.-_start
"#,
        );
        let mut history =
            RawHistory::new(Options { replaced: true, gc_sections: true, driver: Some(driver), ..Options::default() });
        let mut previous = None;
        for growth in [0, 90, 180] {
            let one = pair(dir, "one", 11, growth);
            let two = pair(dir, "two", 12, growth);
            let inputs = [entry.as_slice(), &one, &two];
            let result = Command::new(&linker)
                .arg0(name)
                .current_dir(dir)
                .args([
                    "--no-fork",
                    "--incremental",
                    "--gc-sections",
                    "--eh-frame-hdr",
                    "-static",
                    "entry.o",
                    "one.o",
                    "two.o",
                    "-o",
                    "out",
                ])
                .output()
                .unwrap();
            assert!(result.status.success(), "{result:?}");
            let image = fs::read(dir.join("out")).unwrap();
            if growth > 0 {
                let elf = bald_validate_elf::parse(&image).unwrap();
                let section = |n: &[u8]| elf.sections.iter().find(|s| s.name == n).unwrap();
                let text = section(b".text");
                let ext = section(b".bald.text");
                let symbol = |n: &[u8]| elf.symbols.iter().find(|s| s.name == n).unwrap().value;
                assert_eq!(symbol(b"two"), symbol(b"twin"));
                assert_eq!((text.data[16], text.data[28]), (0xe9, 0xe9));
                let fail = |history: &mut RawHistory<'_>, bad: Vec<u8>| {
                    let result = history.validate(&inputs, bad);
                    assert!(matches!(&result, Err(Error::Contradiction(_))), "{result:?}");
                };
                let mut check_jump = |site: u64, target: u64| {
                    let mut bad = image.clone();
                    let start = (text.offset + site) as usize;
                    let disp = i32::try_from(i128::from(target) - i128::from(text.addr + site + 5)).unwrap();
                    bad[start] = 0xe9;
                    bad[start + 1..start + 5].copy_from_slice(&disp.to_le_bytes());
                    fail(&mut history, bad);
                };
                check_jump(16, symbol(b"two"));
                check_jump(28, text.addr + 28);
                check_jump(28, text.addr + 16);
                // Each old local entry is a trap. Try forwarding to the
                // other file's equally sized and identically named function.
                if growth == 90 {
                    check_jump(22, symbol(b"two") + u64::from(growth) + 6);
                    check_jump(34, symbol(b"one") + u64::from(growth) + 6);
                }
                if let Some(old) = previous {
                    check_jump(28, old);
                }
                previous = Some(symbol(b"two"));
                let twin = elf.symbols.iter().position(|s| s.name == b"twin").unwrap();
                let alias = section(b".symtab").offset as usize + twin * 24 + 8;
                let mut offsets = vec![alias, alias + 8];
                offsets.extend([1, 6, 11].map(|i| text.offset as usize + i));
                offsets.extend([b"one", b"two"].map(|n| (ext.offset + symbol(n) - ext.addr + 1) as usize));
                if growth == 180 {
                    assert_eq!(ext.data[0], 0xcc);
                    offsets.push(ext.offset as usize);
                }
                for at in offsets {
                    let mut bad = image.clone();
                    bad[at] ^= 1;
                    fail(&mut history, bad);
                }
            }
            let report = history.validate(&inputs, image).unwrap();
            assert_eq!((report.fields, report.frames), (5, 5));
        }
    }
}
