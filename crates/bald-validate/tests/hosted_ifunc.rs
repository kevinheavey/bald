//! Exercise resolver identity independently of imported libc IFUNCs.
//! Both real resolvers return known constants in this fixture alone.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu", not(kani)))]
#![forbid(unsafe_code)]
mod hosted;

use bald_validate::{Error, validate_invocation};
use bald_validate_capture::Replay;
use bald_validate_invocation::Driver;
use std::{fs, process::Command};

const SOURCE: &str = r#"
#include <stdio.h>
typedef int (*fn)(void);
static int impl_a(void){return 11;}
static int impl_b(void){return 23;}
// Keep both resolver choices opaque. Clang 22 can otherwise fold the
// calls at -O2, leaving no IPLT for the mutation tests to exercise.
static fn resolver_a(void){fn volatile selected=impl_a; return selected;}
static fn resolver_b(void){fn volatile selected=impl_b; return selected;}
int a(void) __attribute__((ifunc("resolver_a")));
int b(void) __attribute__((ifunc("resolver_b")));
#ifdef LIBRARY
__attribute__((constructor)) static void init(void){puts("init");}
volatile int counter=5;
int both(void){return 100*a()+b()+counter;}
#else
#ifdef POINTERS
fn volatile fp_a=a;
fn volatile fp_b=b;
#endif
int main(void){
 int n=100*a()+b();
#ifdef POINTERS
 n+=10000*fp_a()+fp_b();
#endif
 printf("%d\n",n);
}
#endif
"#;

#[test]
#[ignore = "requires Clang, glibc, Bald and the link_snapshot example"]
fn imported_ifunc_pointer_and_call_use_the_same_versioned_symbol() {
    let source = r#"
#include <string.h>
void *(*volatile fill)(void *, int, size_t) = memset;
int main(void) {
    char buf[2];
    memset(buf, 1, sizeof buf);
    fill(buf, 2, 1);
    return buf[0] != 2 || buf[1] != 1;
}
"#;
    for driver in ["bfd", "lld"] {
        let saved = hosted::link("clang", driver, source, &["-fPIE", "-pie", "-fno-builtin-memset"], b"");
        validate_invocation(&saved.invocation, &saved.image).unwrap();
        let image = bald_validate_elf::parse_pie(&saved.image).unwrap();
        let section = |name: &[u8]| image.sections.iter().find(|s| s.name == name).unwrap();
        let rela = section(b".rela.dyn");
        let (index, pointer) = rela.data.as_chunks::<24>().0.iter().enumerate().find(|(_, r)| r[8] == 1).unwrap();
        assert!(section(b".rela.plt").data.as_chunks::<24>().0.iter().any(|r| r[12..16] == pointer[12..16]));
        // Corrupt the target, relocation type, symbol index and addend independently.
        for offset in [0, 8, 12, 16] {
            let mut bad = saved.image.clone();
            bad[rela.offset as usize + index * 24 + offset] ^= 1;
            let result = validate_invocation(&saved.invocation, &bad);
            assert!(matches!(result, Err(Error::Contradiction(_))), "{result:?}");
        }
    }
}

#[test]
#[ignore = "requires GCC, Clang, glibc, Bald and the link_snapshot example"]
fn hosted_calls_and_pointers_choose_the_right_resolvers() {
    for (cc, driver) in [("gcc", "bfd"), ("clang", "lld")] {
        for flags in [
            &["-fPIE", "-pie"][..],
            &["-fPIE", "-pie", "-DPOINTERS", "-Wl,-z,now"],
            &["-fPIE", "-pie", "-DPOINTERS", "-fno-plt"],
            &["-fno-pie", "-no-pie", "-DPOINTERS"],
        ] {
            let pointers = flags.contains(&"-DPOINTERS");
            let mut args = flags.to_vec();
            args.push("-Wl,--build-id=0x1234abcd");
            let saved = hosted::link(cc, driver, SOURCE, &args, if pointers { b"111146\n" } else { b"1123\n" });
            let coverage = validate_invocation(&saved.invocation, &saved.image).unwrap();
            assert!(coverage.dynamic_fields >= 3 && coverage.fields >= 2 && coverage.frames >= 2);
            mutations(&saved, pointers);
        }
    }
}

fn mutations(saved: &Replay, pointers: bool) {
    let pie = saved.invocation.pie;
    let lld = saved.invocation.driver == Driver::Lld;
    let elf = if pie {
        bald_validate_elf::parse_pie(&saved.image)
    } else {
        bald_validate_elf::parse_dynamic_exec(&saved.image)
    }
    .unwrap();
    let section = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap();
    let stub = section(b".iplt");
    let got = section(b".igot");
    assert_eq!((stub.size, got.size), (32, 16));
    let dyn_rela = section(b".rela.dyn");
    let rows = if lld { dyn_rela } else { section(b".rela.plt") };
    let first = (rows.offset + rows.size - 48) as usize;
    let reject = |image: &[u8], reason: &str| {
        let err = validate_invocation(&saved.invocation, image).unwrap_err();
        assert!(matches!(&err, Error::Contradiction(s) if s.contains(reason)), "expected {reason:?}, got {err}");
    };
    let change = |at: usize, reason: &str| {
        let mut bad = saved.image.clone();
        bad[at] ^= 1;
        reject(&bad, reason);
    };
    for delta in [0, 2, 6, 31] {
        change(stub.offset as usize + delta, "invalid IPLT instruction");
    }
    for delta in [0, 8, 12, 16, 24, 40] {
        change(first + delta, "invalid IRELATIVE record");
    }
    // Move one complete resolver row before ordinary JUMP_SLOT or
    // GLOB_DAT writes without changing the sites or their addends.
    let mut bad = saved.image.clone();
    bad[first - 24..first + 24].rotate_right(24);
    reject(&bad, "invalid IRELATIVE record");

    // Swap each resolver together with its initial IGOT value. The
    // duplicate encodings agree, but a() would now select b's body.
    let mut bad = saved.image.clone();
    let start = got.offset as usize;
    bad[start..start + 16].rotate_right(8);
    for i in 0..8 {
        bad.swap(first + 16 + i, first + 40 + i);
    }
    reject(&bad, if lld && pointers { "wrong canonical IFUNC definition" } else { "expected target" });

    if !lld && pie && pointers {
        let start = (dyn_rela.offset + dyn_rela.size - 48) as usize;
        for delta in [0, 8, 16, 24, 40] {
            change(start + delta, "IFUNC pointer resolver");
        }
        let mut bad = saved.image.clone();
        bad[start..start + 48].rotate_right(24);
        reject(&bad, "reordered IFUNC pointer");
    }
    if lld && pointers {
        let row = elf.symbols.iter().position(|s| s.name == b"a").unwrap();
        change(section(b".symtab").offset as usize + row * 24 + 16, "wrong canonical IFUNC definition");
    }
}

const CLIENT: &str = r#"
#include <stdio.h>
extern int a(void), b(void), both(void);
#if defined(OVERRIDE) || defined(COPY)
int a(void){return 13;}
#endif
int main(void){
#ifdef COPY
 extern volatile int counter;
 counter+=2;
#endif
 printf("%d %d\n",100*a()+b(),both());
}
"#;

#[test]
#[ignore = "requires GCC, Clang, glibc, Bald and the link_snapshot example"]
fn preemptible_shared_resolvers_and_an_executable_override() {
    for (cc, driver) in [("gcc", "bfd"), ("clang", "lld")] {
        for mode in ["-fplt", "-fno-plt", "-Wl,-z,now"] {
            let tmp = tempfile::tempdir().unwrap();
            let library = hosted::capture(
                tmp.path(),
                cc,
                driver,
                SOURCE,
                &[
                    "-fPIC",
                    "-fsemantic-interposition",
                    "-shared",
                    "-DLIBRARY",
                    "-Wl,-soname,libdemo.so,--build-id=0x1234abcd",
                    mode,
                ],
            );
            validate_invocation(&library.invocation, &library.image).unwrap();
            shared_mutations(&library, mode);
            for (flags, expected) in [
                (["-fPIE", "-pie", "-UOVERRIDE"], "1123 1128"),
                (["-fPIE", "-pie", "-DOVERRIDE"], "1323 1328"),
                (["-fno-pie", "-no-pie", "-DCOPY"], "1323 1330"),
            ] {
                let tmp = tempfile::tempdir().unwrap();
                let dir = tmp.path();
                fs::write(dir.join("libdemo.so"), &library.image).unwrap();
                let app =
                    hosted::capture(dir, cc, driver, CLIENT, &[flags[0], flags[1], flags[2], mode, "./libdemo.so"]);
                let selected = bald_validate_invocation::select_dynamic(&app.invocation).unwrap();
                assert!(selected.dsos.iter().any(|d| d.bytes.as_ref() == library.image.as_slice()));
                validate_invocation(&app.invocation, &app.image).unwrap();
                if flags[2] == "-DCOPY" {
                    let image = bald_validate_elf::parse_dynamic_exec(&app.image).unwrap();
                    let rela = image.sections.iter().find(|s| s.name == b".rela.dyn").unwrap();
                    let copy =
                        rela.data.as_chunks::<24>().0.iter().position(|r| r[8..12] == 5u32.to_le_bytes()).unwrap();
                    let mut bad = app.image.clone();
                    bad[rela.offset as usize + 24 * copy] ^= 4;
                    let err = validate_invocation(&app.invocation, &bad).unwrap_err();
                    assert!(matches!(err, Error::Contradiction(_)), "{err}");
                }
                let result = Command::new(dir.join("app")).env_clear().env("LD_LIBRARY_PATH", dir).output().unwrap();
                assert!(result.status.success(), "{result:?}");
                assert_eq!(result.stdout, format!("init\n{expected}\n").as_bytes());
            }
        }
    }
}

fn shared_mutations(saved: &Replay, mode: &str) {
    let elf = bald_validate_elf::parse_pie(&saved.image).unwrap();
    let section = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap();
    let dynsym = section(b".dynsym");
    let names = section(b".dynstr").data;
    let resolver = |name: &[u8]| {
        dynsym
            .data
            .as_chunks::<24>()
            .0
            .iter()
            .position(|row| {
                let start = u32::from_le_bytes(row[..4].try_into().unwrap()) as usize;
                row[4] & 15 == 10 && names[start..].starts_with(name)
            })
            .unwrap()
    };
    let a = resolver(b"a\0");
    let b = resolver(b"b\0");
    let reject = |image: &[u8], reason: &str| {
        let err = validate_invocation(&saved.invocation, image).unwrap_err();
        assert!(matches!(&err,Error::Contradiction(s) if s.contains(reason)), "expected {reason:?}, got {err}");
    };
    let swap = |image: &mut [u8], one: usize, two: usize, n: usize| {
        for i in 0..n {
            image.swap(one + i, two + i);
        }
    };
    // Two valid global resolvers, both returning different functions.
    // The string, hash, and symbol metadata all still agree.
    let mut bad = saved.image.clone();
    let at = dynsym.offset as usize;
    swap(&mut bad, at + 24 * a + 8, at + 24 * b + 8, 8);
    reject(&bad, "wrong shared export");
    let mut bad = saved.image.clone();
    bad[at + 24 * a + 4] = 0x12; // STT_FUNC would bypass resolution.
    reject(&bad, "wrong shared export");
    let mut bad = saved.image.clone();
    let by_got = mode == "-fno-plt";
    let rows = section(if by_got { b".rela.dyn" } else { b".rela.plt" });
    let find = |index: usize| {
        rows.data.as_chunks::<24>().0.iter().position(|r| r[12..16] == (index as u32).to_le_bytes()).unwrap()
    };
    let (a, b) = (find(a), find(b));
    let at = rows.offset as usize;
    swap(&mut bad, at + 24 * a + 12, at + 24 * b + 12, 4);
    if by_got {
        // Preserve the permitted GNU prefill at each switched word.
        let got = section(b".got");
        let word = |index: usize| {
            let slot = u64::from_le_bytes(rows.data[24 * index..24 * index + 8].try_into().unwrap());
            (got.offset + slot - got.addr) as usize
        };
        swap(&mut bad, word(a), word(b), 8);
        let mut bad = saved.image.clone();
        bad[word(a)] ^= 1;
        reject(&bad, "wrong GLOB_DAT");
    }
    reject(&bad, "expected target");
    if mode == "-Wl,-z,now" {
        let dynamic = section(b".dynamic");
        let index = dynamic.data.as_chunks::<16>().0.iter().position(|r| r[..8] == 30u64.to_le_bytes()).unwrap();
        let mut bad = saved.image.clone();
        bad[dynamic.offset as usize + 16 * index + 8] ^= 8;
        reject(&bad, "dynamic tag");
    }
}
