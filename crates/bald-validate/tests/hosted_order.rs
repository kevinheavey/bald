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
