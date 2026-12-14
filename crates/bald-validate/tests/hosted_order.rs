#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu", not(kani)))]
#![forbid(unsafe_code)]
mod hosted;
use bald_validate::{Error, validate_invocation};
use bald_validate_elf::parse_pie;

#[test]
#[ignore = "requires GCC, glibc, Bald and link_snapshot"]
fn priorities_and_text_classes_are_independent() {
    // Deliberately reverse priority order within both arrays. GCC places
    // startup and exit code separately from the pointers used at runtime.
    let saved = hosted::link(
        "gcc",
        "bfd",
        r#"
#include <stdio.h>
__attribute__((constructor(301))) void begin_b(void){puts("b");}
__attribute__((constructor(205))) void begin_a(void){puts("a");}
__attribute__((destructor(205))) void end_b(void){puts("B");}
__attribute__((destructor(301))) void end_a(void){puts("A");}
__attribute__((noinline,hot)) void fast(void){puts("hot");}
__attribute__((noinline,cold)) void rare(void){puts("cold");}
int main(void){rare();fast();}
"#,
        &["-fPIE", "-ffunction-sections", "-pie", "-Wl,--build-id=0x1234abcd"],
        b"a\nb\ncold\nhot\nA\nB\n",
    );
    validate_invocation(&saved.invocation, &saved.image).unwrap();
    let elf = parse_pie(&saved.image).unwrap();
    let addr = |name: &[u8]| elf.symbols.iter().find(|s| s.name == name).unwrap().value;
    let section = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap();
    let classes = [b"rare".as_slice(), b"end_a", b"begin_b", b"fast"].map(addr);
    assert!(classes.windows(2).all(|pair| pair[0] < pair[1]), "{classes:x?}");
    let table = section(b".rela.dyn");
    for (name, first, second) in
        [(b".init_array", b"begin_a".as_slice(), b"begin_b".as_slice()), (b".fini_array", b"end_b", b"end_a")]
    {
        let array = section(name);
        let mut wrong = saved.image.clone();
        for (slot, old, new) in [(0usize, addr(first), addr(second)), (1, addr(second), addr(first))] {
            let field = array.offset as usize + slot * 8;
            let va = array.addr + slot as u64 * 8;
            let row = table.data.as_chunks::<24>().0.iter().position(|r| r[..8] == va.to_le_bytes()).unwrap();
            let addend = table.offset as usize + row * 24 + 16;
            for at in [field, addend] {
                assert_eq!(saved.image[at..at + 8], old.to_le_bytes());
                wrong[at..at + 8].copy_from_slice(&new.to_le_bytes());
            }
        }
        let err = validate_invocation(&saved.invocation, &wrong).unwrap_err();
        assert!(matches!(&err,Error::Contradiction(s) if s.contains("expected target")), "{err}");
    }
}

#[test]
#[ignore = "requires GCC, GNU ld, glibc, Bald and link_snapshot"]
fn split_plt_binds_both_entries_and_their_unwind_records() {
    use std::process::Command;
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let crt = dir.join("crt");
    std::fs::create_dir(&crt).unwrap();
    // Distribution startup files differ. Supply the same feature notes
    // as a CET-enabled glibc without changing the final link's options.
    for name in ["Scrt1.o", "crti.o", "crtn.o"] {
        let source = Command::new("gcc").arg(format!("-print-file-name={name}")).output().unwrap();
        assert!(source.status.success());
        let result = Command::new("ld.bfd")
            .args(["-r", "-z", "ibt", "-z", "shstk", "-o"])
            .arg(crt.join(name))
            .arg(std::str::from_utf8(&source.stdout).unwrap().trim())
            .output()
            .unwrap();
        assert!(result.status.success(), "{result:?}");
    }
    let saved = hosted::capture(
        dir,
        "gcc",
        "bfd",
        "#include <stdio.h>\nint main(void){puts(\"split\");}\n",
        &["-Bcrt/", "-fcf-protection=full", "-fPIE", "-pie", "-Wl,--build-id=0x1234abcd"],
    );
    let run = Command::new(dir.join("app")).output().unwrap();
    assert!(run.status.success());
    assert_eq!(run.stdout, b"split\n");
    validate_invocation(&saved.invocation, &saved.image).unwrap();
    let elf = parse_pie(&saved.image).unwrap();
    let section = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap();
    let primary = section(b".plt");
    let secondary = section(b".plt.sec");
    let words = section(b".got.plt");
    let frames = section(b".eh_frame");
    let mut fde = 0;
    let mut ranges = Vec::new();
    while let Some(len) = frames.data.get(fde..fde + 4) {
        let len = u32::from_le_bytes(len.try_into().unwrap()) as usize;
        if len == 0 {
            break;
        }
        if frames.data[fde + 4..fde + 8] != [0; 4] {
            let delta = i32::from_le_bytes(frames.data[fde + 8..fde + 12].try_into().unwrap());
            let base = (frames.addr + fde as u64 + 8).checked_add_signed(i64::from(delta)).unwrap();
            if [primary.addr, secondary.addr].contains(&base) {
                ranges.push(frames.offset + fde as u64 + 12);
            }
        }
        fde += len + 4;
    }
    assert_eq!(ranges.len(), 2);
    for at in [
        primary.offset + 16,
        primary.offset + 21,
        primary.offset + 26,
        secondary.offset,
        secondary.offset + 6,
        words.offset + 24,
        ranges[0],
        ranges[1],
    ] {
        let mut image = saved.image.clone();
        image[at as usize] ^= 1;
        let result = validate_invocation(&saved.invocation, &image);
        assert!(matches!(result, Err(Error::Contradiction(_))), "{at:#x}: {result:?}");
    }
}
