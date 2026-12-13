//! The driver's export list and the frozen DSO inputs determine the
//! roots independently from the executable's own dynamic symbol table.
#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]
#![forbid(unsafe_code)]
mod hosted;

use bald_validate::{Error, validate_invocation};

#[test]
#[ignore = "requires Clang, glibc, Bald and the link_snapshot example"]
fn exact_names_and_provider_collisions_root_the_winning_functions() {
    let source = r#"
#include <stdio.h>
int callback(int n){return n+1;}
__attribute__((weak)) int optional(int n){return n+3;}
int sched_yield(void){return 0;}
int dead(int n){return n-1;}
int main(void){puts("ok");}
"#;
    let flags = [
        "-fPIE",
        "-pie",
        "-ffunction-sections",
        "-Wl,--build-id=0x1234abcd,--gc-sections,--export-dynamic-symbol=callback,--export-dynamic-symbol=optional,--export-dynamic-symbol=absent",
    ];
    for driver in ["bfd", "lld"] {
        let saved = hosted::link("clang", driver, source, &flags, b"ok\n");
        validate_invocation(&saved.invocation, &saved.image).unwrap();
        let image = bald_validate_elf::parse_pie(&saved.image).unwrap();
        let sec = |name: &[u8]| image.sections.iter().find(|s| s.name == name).unwrap();
        let symbols = sec(b".dynsym");
        let strings = sec(b".dynstr").data;
        let row = |name: &[u8]| {
            symbols.data.as_chunks::<24>().0.iter().position(|r| {
                let at = u32::from_le_bytes(r[..4].try_into().unwrap()) as usize;
                strings[at..].split(|&b| b == 0).next() == Some(name)
            })
        };
        assert!(row(b"dead").is_none() && row(b"absent").is_none());
        let reject = |bad: &[u8], why: &str| {
            let err = validate_invocation(&saved.invocation, bad).unwrap_err();
            assert!(matches!(&err,Error::Contradiction(s) if s.contains(why)), "{driver} {why}: {err}");
        };
        let index = row(b"callback").unwrap();
        for (i, field) in [(index, 8), (index, 16), (row(b"optional").unwrap(), 4), (row(b"sched_yield").unwrap(), 6)] {
            let mut bad = saved.image.clone();
            bad[symbols.offset as usize + 24 * i + field] ^= 1;
            reject(&bad, "wrong executable export");
        }
        let mut bad = saved.image.clone();
        let hash = sec(b".gnu.hash");
        bad[(hash.offset + hash.size - 1) as usize] ^= 1;
        reject(&bad, "hash");
        let mut cmd = saved.invocation;
        cmd.unchecked.retain(|f| f != "--export-dynamic-symbol=callback");
        assert!(matches!(validate_invocation(&cmd, &saved.image), Err(Error::Contradiction(_))));
    }
}
