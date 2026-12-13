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

#[test]
#[ignore = "requires Clang, GNU ar, glibc, Bald and the link_snapshot example"]
fn pulled_weak_function_precedes_a_strong_shared_definition() {
    // The executable asks for from_archive, which only the static member
    // provides. Its weak function is now regular input. The later libc
    // definition cannot cause the checker to bind that function as an import.
    for driver in ["bfd", "lld"] {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        std::fs::write(
            dir.join("member.c"),
            "__attribute__((weak,noinline)) int sched_yield(void){return 37;}\nint from_archive(void){return sched_yield();}\n",
        )
        .unwrap();
        let run = |program: &str, args: &[&str]| {
            assert!(std::process::Command::new(program).args(args).current_dir(dir).status().unwrap().success());
        };
        run("clang", &["-fPIC", "-O2", "-c", "member.c"]);
        run("ar", &["crs", "libmember.a", "member.o"]);
        let saved = hosted::capture(
            dir,
            "clang",
            driver,
            "extern int from_archive(void); int main(void){return from_archive();}",
            &["-pie", "-Wl,--build-id=0x1234abcd", "libmember.a"],
        );
        let exe = std::process::Command::new(dir.join("app")).status().unwrap();
        assert_eq!(exe.code(), Some(37));
        validate_invocation(&saved.invocation, &saved.image).unwrap();
        let elf = bald_validate_elf::parse_pie(&saved.image).unwrap();
        let section = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap();
        let dynsym = section(b".dynsym");
        let strings = section(b".dynstr").data;
        let (index, row) = dynsym
            .data
            .as_chunks::<24>()
            .0
            .iter()
            .enumerate()
            .find(|(_, r)| {
                let at = u32::from_le_bytes(r[..4].try_into().unwrap()) as usize;
                strings[at..].starts_with(b"sched_yield\0")
            })
            .unwrap();
        assert_eq!(row[4], 0x22);
        assert_ne!(&row[6..8], &[0, 0]);
        for offset in [4, 8] {
            let mut bad = saved.image.clone();
            bad[dynsym.offset as usize + index * 24 + offset] ^= if offset == 4 { 0x30 } else { 1 };
            assert!(matches!(validate_invocation(&saved.invocation, &bad),
                Err(Error::Contradiction(s)) if s.contains("wrong executable export")));
        }
    }
}
