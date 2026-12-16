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

#[test]
#[ignore = "requires Clang, GNU ar, glibc, Bald and the link_snapshot example"]
fn pulled_object_has_the_same_address_in_the_executable_and_versioned_provider() {
    // The call to from_archive pulls token. Neither the undemanded member
    // nor token@@EX_1 from the later DSO should replace its storage or
    // version the executable export.
    for (driver, export_all, strong_provider) in
        [("bfd", false, false), ("lld", false, false), ("lld", true, false), ("bfd", false, true), ("lld", false, true)]
    {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        let source = |file: &str, text: &str| std::fs::write(dir.join(file), text).unwrap();
        // With -E, also check a regular strong object against the weak DSO export.
        let attr = if export_all || strong_provider { "" } else { "__attribute__((weak))" };
        source("member.c", &format!("{attr} const int token=37; const int *from_archive(void){{return &token;}}"));
        source("other.c", "const int token=99;");
        let attr = if strong_provider { "" } else { "__attribute__((weak))" };
        source("provider.c", &format!("{attr} const int token=68; const int *provider(void){{return &token;}}"));
        source("exports", "EX_1 { global: token; provider; local: *; };");
        let run = |program: &str, args: &[&str]| {
            assert!(std::process::Command::new(program).args(args).current_dir(dir).status().unwrap().success());
        };
        run(
            "clang",
            &[
                "-fPIC",
                "-O2",
                "-nostdlib",
                "-shared",
                "provider.c",
                "-o",
                "libprovider.so",
                "-Wl,-soname,libprovider.so,--version-script=exports",
            ],
        );
        run("clang", &["-fPIC", "-O2", "-c", "member.c", "other.c"]);
        run("ar", &["crs", "libmember.a", "member.o", "other.o"]);
        let mut flags = vec!["-pie", "-Wl,--build-id=0x1234abcd", "libmember.a", "./libprovider.so"];
        if export_all {
            flags.push("-Wl,-export-dynamic");
        }
        let saved = hosted::capture(
            dir,
            "clang",
            driver,
            "extern const int *from_archive(void), *provider(void);
             const int *(*volatile table)(void) = provider;
             int main(void){ const int *p = from_archive(); return (*p==37 && p==provider() && p==table()) ? 0:1; }",
            &flags,
        );
        let exe = std::process::Command::new(dir.join("app")).env("LD_LIBRARY_PATH", dir).status().unwrap();
        assert!(exe.success());
        validate_invocation(&saved.invocation, &saved.image).unwrap();
        let elf = bald_validate_elf::parse_pie(&saved.image).unwrap();
        let section = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap();
        let dynsym = section(b".dynsym");
        let strings = section(b".dynstr").data;
        let row = |name: &[u8]| {
            dynsym
                .data
                .as_chunks::<24>()
                .0
                .iter()
                .position(|r| {
                    let at = u32::from_le_bytes(r[..4].try_into().unwrap()) as usize;
                    strings[at..].starts_with(name)
                })
                .unwrap()
        };
        let token = row(b"token\0");
        let at = dynsym.offset as usize + 24 * token;
        let ver = section(b".gnu.version").offset as usize;
        assert_eq!(saved.image[at + 4], if export_all || strong_provider { 0x11 } else { 0x21 });
        assert_eq!(&saved.image[ver + 2 * token..][..2], &[1, 0]);
        let version = saved.image[ver + 2 * row(b"provider\0")];
        assert!(version > 1);
        let reject = |offset: usize, change: u8, expected: &str| {
            let mut bad = saved.image.clone();
            bad[offset] ^= change;
            let result = validate_invocation(&saved.invocation, &bad);
            assert!(matches!(&result, Err(Error::Contradiction(s)) if s.contains(expected)), "{result:?}");
        };
        for offset in [4, 6, 8, 16] {
            reject(at + offset, if offset == 4 { 0x30 } else { 1 }, "wrong executable export");
        }
        reject(ver + 2 * token, 1 ^ version, "wrong executable export");
        // A function imported through both an ordinary call and a writable
        // pointer receives the same runtime binding, but the preloader word
        // is the PLT address only in GNU mode.
        let ptr = elf.symbols.iter().find(|s| s.name == b"table").unwrap();
        let data = &elf.sections[ptr.section];
        let at = (data.offset + ptr.value - data.addr) as usize;
        assert_eq!(saved.image[at..at + 8] == [0; 8], driver == "lld");
        reject(at, 1, "relocation type 1 at");
    }
}

#[test]
#[ignore = "requires Clang, glibc, Bald and the link_snapshot example"]
fn export_dynamic_roots_visible_winners_and_checks_their_storage() {
    let source = r#"
#include <stdio.h>
int callback(int n){return n+1;}
__attribute__((weak)) int optional(int n){return n+3;}
__attribute__((visibility("hidden"))) int hidden(int n){return n+5;}
int initialized=43, uninitialized;
__thread int thread_value=4;
__asm__(".pushsection .data.singleton,\"awG\",@progbits,singleton,comdat\n"
        ".globl singleton\n.type singleton,@gnu_unique_object\n"
        "singleton: .long 37\n.size singleton,4\n.popsection");
int main(void){puts("ok");}
"#;
    for driver in ["bfd", "lld"] {
        let saved = hosted::link(
            "clang",
            driver,
            source,
            &[
                "-fPIE",
                "-pie",
                "-ffunction-sections",
                "-fdata-sections",
                "-Wl,--build-id=0x1234abcd,--gc-sections,--export-dynamic",
            ],
            b"ok\n",
        );
        let cmd = &saved.invocation;
        assert!(cmd.export_dynamic());
        validate_invocation(cmd, &saved.image).unwrap();
        let image = bald_validate_elf::parse_pie(&saved.image).unwrap();
        let section = |name: &[u8]| image.sections.iter().find(|s| s.name == name).unwrap();
        let symbols = section(b".dynsym");
        let strings = section(b".dynstr").data;
        let row = |name: &[u8]| {
            symbols.data.as_chunks::<24>().0.iter().position(|r| {
                let at = u32::from_le_bytes(r[..4].try_into().unwrap()) as usize;
                strings[at..].split(|&b| b == 0).next() == Some(name)
            })
        };
        assert!(row(b"hidden").is_none());
        assert!(!image.symbols.iter().any(|s| s.name == b"hidden"));
        let reject = |name: &[u8], field: usize, reason: &str| {
            let mut bad = saved.image.clone();
            bad[symbols.offset as usize + 24 * row(name).unwrap() + field] ^= 1;
            let result = validate_invocation(cmd, &bad);
            assert!(
                matches!(&result, Err(Error::Contradiction(s)) if s.contains(reason)),
                "{driver} {name:?} {result:?}"
            );
        };
        for name in [
            b"callback".as_slice(),
            b"optional",
            b"initialized",
            b"uninitialized",
            b"thread_value",
            b"singleton",
            b"__data_start",
            b"_IO_stdin_used",
        ] {
            reject(name, 8, "wrong executable export");
        }
        reject(b"optional", 4, "wrong executable export");
        let unique = symbols.offset as usize + 24 * row(b"singleton").unwrap() + 4;
        assert_eq!(saved.image[unique], 0xa1);
        let mut global = saved.image.clone();
        global[unique] = 0x11;
        assert!(
            matches!(validate_invocation(cmd, &global), Err(Error::Contradiction(s)) if s.contains("wrong executable export"))
        );
        reject(b"__data_start", 6, "wrong executable export");
        for name in [b"_edata".as_slice(), b"__bss_start", b"_end"] {
            if driver == "bfd" {
                reject(name, 8, "wrong GNU data limit export");
            } else {
                assert!(row(name).is_none());
            }
        }
        // Keep the image intact, but remove its justification for retaining the exports.
        let mut disabled = cmd.clone();
        disabled.unchecked.push("--no-export-dynamic".into());
        assert!(matches!(validate_invocation(&disabled, &saved.image), Err(Error::Contradiction(_))));
    }
}

#[test]
#[ignore = "requires Clang, glibc, Bald and the link_snapshot example"]
fn missing_exports_fail_even_when_the_image_and_hash_table_agree() {
    let mut saved = hosted::link(
        "clang",
        "lld",
        "int callback(void){return 37;} int main(void){return 0;}",
        &["-fPIE", "-pie", "-Wl,-E,--no-export-dynamic"],
        b"",
    );
    assert!(!saved.invocation.export_dynamic());
    validate_invocation(&saved.invocation, &saved.image).unwrap();
    saved.invocation.unchecked.push("-E".into());
    let result = validate_invocation(&saved.invocation, &saved.image);
    assert!(matches!(&result, Err(Error::Contradiction(s)) if s.contains("missing executable export")), "{result:?}");
}

#[test]
#[ignore = "requires Clang, glibc, Bald and link_snapshot"]
fn lld_anonymous_script_filters_export_roots() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let script = "{ global: callback; missing; public_*; local: *; };";
    std::fs::write(dir.join("exports.map"), script).unwrap();
    let mut saved = hosted::capture(
        dir,
        "clang",
        "lld",
        r#"
extern int puts(const char *);
int callback(void) { return 1; }
int public_two(void) { return 2; }
int private_three(void) { return 3; }
__attribute__((noinline)) int helper(int n) { return n+5; }
int main(int argc, char **argv) { puts(argv[0]); return helper(argc); }
"#,
        &[
            "-fPIE",
            "-pie",
            "-ffunction-sections",
            "-Wl,--build-id=fast,--gc-sections,-export-dynamic,--version-script=exports.map",
            "-Wl,--undefined-version,--fatal-warnings,--color-diagnostics,--no-call-graph-profile-sort",
        ],
    );
    validate_invocation(&saved.invocation, &saved.image).unwrap();
    let elf = bald_validate_elf::parse_pie(&saved.image).unwrap();
    assert!(elf.symbols.iter().any(|s| s.name == b"helper" && s.bind == 0));
    assert!(!elf.symbols.iter().any(|s| s.name == b"private_three"));
    for changed in [script.replace("callback;", ""), script.replace("public_*;", "private_*;")] {
        saved.invocation.version_script.as_mut().unwrap().1 = changed.as_bytes().into();
        let result = validate_invocation(&saved.invocation, &saved.image);
        assert!(matches!(result, Err(Error::Contradiction(_))), "{result:?}");
    }
}
