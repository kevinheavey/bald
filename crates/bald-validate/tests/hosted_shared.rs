//! Validate every link and check that each consumer used the exact
//! provider image that passed its own link check.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu", not(kani)))]
#![forbid(unsafe_code)]
mod hosted;

use bald_validate::{Error, validate_invocation};
use bald_validate_capture::Replay;
use std::fs;
use std::process::Command;

const PROVIDER: &str = r#"
#include <stdio.h>
volatile int counter=7;
__attribute__((noinline)) int plus(int n){return n+1;}
__attribute__((constructor))
static void open_library(void){ puts("init"); }
__attribute__((destructor))
static void close_library(void){ puts("fini"); }
int answer(int value){ return plus(value)+counter; }
"#;
const CLIENT: &str = r#"
#include <stdio.h>
extern int answer(int);
#ifdef OVERRIDE
extern volatile int counter;
int plus(int n){return n+5;}
int main(void){ counter=9; printf("%d\n",answer(1)); }
#else
int main(void){ printf("%d\n",answer(34)); }
#endif
"#;

#[test]
#[ignore = "requires GCC, Clang, glibc, Bald and the link_snapshot example"]
fn hosted_dso_with_two_checked_clients() {
    for (cc, driver) in [("gcc", "bfd"), ("clang", "lld")] {
        let tmp = tempfile::tempdir().unwrap();
        let library = hosted::capture(
            tmp.path(),
            cc,
            driver,
            PROVIDER,
            &["-fPIC", "-fsemantic-interposition", "-shared", "-Wl,-soname,libdemo.so,--build-id=0x1234abcd"],
        );
        assert!(library.invocation.shared);
        let proof = validate_invocation(&library.invocation, &library.image).unwrap();
        assert!(proof.fields > 0 && proof.dynamic_fields > 0 && proof.frames > 0);
        mutations(&library);
        for (cc, driver, flags, value) in [
            ("gcc", "bfd", ["-fPIE", "-pie", "-UOVERRIDE"], 42),
            ("clang", "lld", ["-fno-pie", "-no-pie", "-DOVERRIDE"], 15),
        ] {
            let client = tempfile::tempdir().unwrap();
            let dir = client.path();
            fs::write(dir.join("libdemo.so"), &library.image).unwrap();
            let app = hosted::capture(dir, cc, driver, CLIENT, &[flags[0], flags[1], flags[2], "./libdemo.so"]);
            let selected = bald_validate_invocation::select_dynamic(&app.invocation).unwrap();
            assert!(selected.dsos.iter().any(|input| input.bytes.as_ref() == library.image.as_slice()));
            if value == 15 {
                // In the fixed executable a direct data reference needs
                // a COPY, and the replacement function must be visible.
                let elf = bald_validate_elf::parse_dynamic_exec(&app.image).unwrap();
                let section = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap();
                let rows = section(b".dynsym").data.as_chunks::<24>().0;
                let strings = section(b".dynstr").data;
                let exported = |name: &[u8]| {
                    rows.iter()
                        .position(|r| {
                            let at = u32::from_le_bytes(r[..4].try_into().unwrap()) as usize;
                            r[6..8] != [0; 2] && strings[at..].starts_with(name)
                        })
                        .unwrap()
                };
                assert_ne!(exported(b"plus\0"), 0);
                let copy = ((exported(b"counter\0") as u64) << 32) | 5;
                assert!(section(b".rela.dyn").data.as_chunks::<24>().0.iter().any(|r| r[8..16] == copy.to_le_bytes()));
            }
            let report = validate_invocation(&app.invocation, &app.image).unwrap();
            assert!(report.fields > 0 && report.dynamic_fields > 0 && report.frames > 0);
            let result = Command::new(dir.join("app")).env_clear().env("LD_LIBRARY_PATH", dir).output().unwrap();
            assert!(result.status.success(), "{result:?}");
            assert_eq!(result.stdout, format!("init\n{value}\nfini\n").as_bytes());
        }
    }
}

fn mutations(saved: &Replay) {
    let elf = bald_validate_elf::parse_pie(&saved.image).unwrap();
    let section = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap();
    let dynamic = section(b".dynamic");
    let tag = |kind: u64| {
        dynamic.offset
            + 16 * dynamic.data.as_chunks::<16>().0.iter().position(|row| row[..8] == kind.to_le_bytes()).unwrap()
                as u64
            + 8
    };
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
    let exported = row(b"answer\0");
    // All symbols and loader writes remain correct, but the call
    // bypasses interposition by going directly to the local body.
    let symbol = |name: &[u8]| elf.symbols.iter().find(|s| s.name == name).unwrap();
    let answer = symbol(b"answer");
    let text = section(b".text");
    let start = (text.offset + answer.value - text.addr) as usize;
    let code = &saved.image[start..start + answer.size as usize];
    let call = code.iter().position(|&b| b == 0xe8).unwrap();
    let direct =
        i32::try_from(i128::from(symbol(b"plus").value) - i128::from(answer.value) - call as i128 - 5).unwrap();
    let mut bypass = saved.image.clone();
    bypass[start + call + 1..start + call + 5].copy_from_slice(&direct.to_le_bytes());
    let err = validate_invocation(&saved.invocation, &bypass).unwrap_err();
    assert!(matches!(&err, Error::Contradiction(s) if s.contains("expected target")), "{err}");
    // Another valid definition cannot stand in for the one used by
    // either preemptible field, even when the PLT or GOT is intact.
    for (name, table) in [(b"plus\0".as_slice(), b".rela.plt".as_slice()), (b"counter\0", b".rela.dyn")] {
        let relas = section(table);
        let source = (row(name) as u32).to_le_bytes();
        let i = relas.data.as_chunks::<24>().0.iter().position(|r| r[12..16] == source).unwrap();
        let at = relas.offset as usize + 24 * i + 12;
        let mut bad = saved.image.clone();
        bad[at..at + 4].copy_from_slice(&(exported as u32).to_le_bytes());
        if table == b".rela.dyn" {
            // Clear Bald GNU's optional in-place data address so even
            // the initial value is valid for the wrong row.
            let got = section(b".got");
            let slot = u64::from_le_bytes(relas.data[i * 24..i * 24 + 8].try_into().unwrap());
            let start = (got.offset + slot - got.addr) as usize;
            bad[start..start + 8].fill(0);
        }
        let err = validate_invocation(&saved.invocation, &bad).unwrap_err();
        assert!(matches!(&err, Error::Contradiction(s) if s.contains("wrong PLT or GOT")), "{err}");
    }
    for (site, reason) in [
        (24, "no interpreter or entry"),
        (tag(14), "SONAME"),
        (tag(1), "DT_NEEDED"),
        (tag(25), "dynamic startup tags"),
        (tag(26), "dynamic startup tags"),
        (dynsym.offset + 24 * exported as u64 + 8, "wrong shared export"),
        (section(b".rela.plt").offset + 12, "invalid JUMP_SLOT record"),
        (section(b".init_array").offset, "unexpected RELA site or addend"),
        (section(b".fini_array").offset, "unexpected RELA site or addend"),
        (section(b".text").offset, "unrelocated byte"),
    ] {
        let mut bad = saved.image.clone();
        bad[site as usize] ^= 1;
        let err = validate_invocation(&saved.invocation, &bad).unwrap_err();
        assert!(
            matches!(&err, Error::Contradiction(s) if s.contains(reason)),
            "{site:#x} expected {reason:?}, got {err}"
        );
    }
}

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn incremental_provider_keeps_a_verified_entry_for_an_existing_client() {
    // GCC 14 emits a body that overlaps answer if placed at the old
    // entry in the first case, and runs beyond .text in the second.
    for additions in [4, 10] {
        incremental_provider(additions);
    }
}

fn publisher<'a>(dir: &'a std::path::Path, flags: &'a [&str]) -> impl FnMut(&str, Option<&str>) -> Replay + 'a {
    let mut link = hosted::compiler(dir, "gcc", "bfd");
    link.args([
        "-B",
        "shim/",
        "-fno-use-linker-plugin",
        "-fuse-ld=bfd",
        "-shared",
        "-Wl,-soname,libdemo.so,--incremental,--no-fork,--stats,--eh-frame-hdr,--build-id=0x1234abcd",
        "-o",
        "libdemo.so",
        "provider.o",
    ]);
    move |route, source| {
        if let Some(source) = source {
            fs::write(dir.join("provider.c"), source).unwrap();
            assert!(
                Command::new("gcc")
                    .current_dir(dir)
                    .args(flags)
                    .args(["-O2", "-ffunction-sections", "-fPIC", "-fsemantic-interposition", "-c", "provider.c"])
                    .status()
                    .unwrap()
                    .success()
            );
        }
        let result = link.output().unwrap();
        let log = String::from_utf8_lossy(&result.stderr);
        assert!(result.status.success() && log.contains(&format!("{route}:")), "{log}");
        let pin = fs::read_to_string(dir.join("pin")).unwrap();
        let bundle = dir.join("frozen");
        let saved = bald_validate_capture::replay(&bundle, pin.trim()).unwrap();
        fs::remove_dir_all(bundle).unwrap();
        assert_eq!(saved.image, fs::read(dir.join("libdemo.so")).unwrap());
        saved
    }
}

fn incremental_provider(additions: usize) {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut link = publisher(dir, &[]);
    let mut publish = |route: &str, count: u8, grow: bool| {
        if route != "null-link" {
            let extra = "n+=counter;".repeat(if grow { additions } else { 0 });
            let source = PROVIDER
                .replace("counter=7", &format!("counter={count}"))
                .replace("return n+1;", &format!("{extra}return n+1+counter;"));
            link(route, Some(&source))
        } else {
            link(route, None)
        }
    };
    let cold = publish("startup", 7, false);
    let mut history = bald_validate::HostedHistory::start(&cold).unwrap();
    mutations(&cold);
    let client = tempfile::tempdir().unwrap();
    fs::write(client.path().join("libdemo.so"), &cold.image).unwrap();
    let app = hosted::capture(client.path(), "gcc", "bfd", CLIENT, &["-fPIE", "-pie", "./libdemo.so"]);
    validate_invocation(&app.invocation, &app.image).unwrap();
    let run = |value: u32| {
        let result = Command::new(client.path().join("app")).env_clear().env("LD_LIBRARY_PATH", dir).output().unwrap();
        assert!(result.status.success(), "{result:?}");
        assert_eq!(result.stdout, format!("init\n{value}\nfini\n").as_bytes());
    };
    run(49);
    let noop = publish("null-link", 7, false);
    assert_eq!(cold.image, noop.image);
    history.validate(&noop).unwrap();
    let mut patch = publish("patch-link", 9, false);
    assert!(matches!(validate_invocation(&patch.invocation, &cold.image), Err(Error::Contradiction(_))));
    patch.invocation.soname = Some("libother.so".into());
    assert!(matches!(history.validate(&patch), Err(Error::Unsupported(_))));
    patch.invocation.soname = Some("libdemo.so".into());
    history.validate(&patch).unwrap();
    run(53);

    let mut moved = publish("replace-link", 9, true);
    let elf = bald_validate_elf::parse_pie(&moved.image).unwrap();
    let section = |name: &[u8]| *elf.sections.iter().find(|s| s.name == name).unwrap();
    let plus = elf.symbols.iter().find(|s| s.name == b"plus").unwrap();
    assert_eq!(elf.sections[plus.section].name, b".bald.text");
    let rows = section(b".dynsym");
    let names = section(b".dynstr").data;
    let (i, row) = rows
        .data
        .as_chunks::<24>()
        .0
        .iter()
        .enumerate()
        .find(|(_, r)| names[u32::from_le_bytes(r[..4].try_into().unwrap()) as usize..].starts_with(b"plus\0"))
        .unwrap();
    let entry = u64::from_le_bytes(row[8..16].try_into().unwrap());
    let text = section(b".text");
    let jump = text.offset + (entry - text.addr);
    assert_eq!(moved.image[jump as usize], 0xe9);
    assert_eq!(row[16..], 5u64.to_le_bytes());
    assert!(plus.size > 5);
    let body_size = plus.size.to_le_bytes();
    let size_at = rows.offset as usize + i * 24 + 16;
    let frame = section(b".eh_frame");
    let body = section(b".bald.text").offset;
    for (at, reason) in [
        (jump + 1, "invalid forwarding jump"),
        (jump + 5, "unexplained released code"),
        (rows.offset + i as u64 * 24 + 8, "wrong shared export"),
        (rows.offset + i as u64 * 24 + 16, "wrong shared export"),
        (frame.offset + frame.size, "invalid incremental spare"),
        (body, "unrelocated byte"),
    ] {
        moved.image[at as usize] ^= 1;
        let err = history.validate(&moved).unwrap_err();
        assert!(matches!(&err, Error::Contradiction(s) if s.contains(reason)), "expected {reason}, got {err}");
        moved.image[at as usize] ^= 1;
    }
    // Restore the old writer's error exactly. No code or address changes.
    moved.image[size_at..size_at + 8].copy_from_slice(&body_size);
    let err = history.validate(&moved).unwrap_err();
    assert!(matches!(&err, Error::Contradiction(s) if s.contains("wrong shared export")), "{err}");
    moved.image[size_at..size_at + 8].copy_from_slice(&5u64.to_le_bytes());
    history.validate(&moved).unwrap();
    run(53 + 9 * additions as u32);
}

fn section<'a>(image: &'a [u8], name: &[u8]) -> bald_validate_elf::Section<'a> {
    *bald_validate_elf::parse_pie(image).unwrap().sections.iter().find(|s| s.name == name).unwrap()
}

fn slot(image: &[u8], name: &[u8]) -> (u64, u64) {
    let elf = bald_validate_elf::parse_pie(image).unwrap();
    let symbol = elf.symbols.iter().find(|s| s.name == name).unwrap();
    (symbol.value, symbol.size)
}

fn damage(history: &mut bald_validate::HostedHistory, link: &mut Replay, offset: u64, bytes: &[u8], reason: &str) {
    let range = offset as usize..offset as usize + bytes.len();
    let old = link.image[range.clone()].to_vec();
    assert_ne!(old, bytes);
    link.image[range.clone()].copy_from_slice(bytes);
    let err = history.validate(link).unwrap_err();
    assert!(matches!(&err, Error::Contradiction(s) if s.contains(reason)), "expected {reason}, got {err}");
    link.image[range].copy_from_slice(&old);
}

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn two_exports_move_again_before_a_third_is_removed_and_restored() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    // Keep constructors in the ordinary text class for the section-count edit.
    let mut publish = publisher(dir, &["-fno-reorder-functions"]);
    let source = |n: usize, spare: bool| {
        let add = "n+=counter;".repeat(n);
        let spare = if spare { "int spare(int n){return n+3;}" } else { "" };
        format!(
            r#"
#include <stdio.h>
volatile int counter=9;
__attribute__((noinline)) int plus(int n){{{add}return n+1+counter;}}
__attribute__((noinline)) int second(int n){{{add}return n+3+counter;}}
__attribute__((constructor)) static void open_library(void){{ puts("init"); }}
__attribute__((destructor)) static void close_library(void){{ puts("fini"); }}
int answer(int value){{ return plus(value)+second(value)+counter; }}
{spare}
"#
        )
    };
    let cold = publish("startup", Some(&source(0, true)));
    let mut history = bald_validate::HostedHistory::start(&cold).unwrap();
    let client = tempfile::tempdir().unwrap();
    fs::write(client.path().join("libdemo.so"), &cold.image).unwrap();
    let main = r#"
#include <dlfcn.h>
#include <stdio.h>
extern int answer(int);
int main(void) {
    int (*optional)(int) = dlsym(RTLD_DEFAULT, "spare");
    printf("%d %d\n", answer(34), optional ? optional(6) : -1);
}
"#;
    let app = hosted::capture(client.path(), "gcc", "bfd", main, &["-fPIE", "-pie", "./libdemo.so"]);
    validate_invocation(&app.invocation, &app.image).unwrap();
    let run = |n: usize, spare: bool| {
        let result = Command::new(client.path().join("app")).env_clear().env("LD_LIBRARY_PATH", dir).output().unwrap();
        assert!(result.status.success(), "{result:?}");
        let expected = format!("init\n{} {}\nfini\n", 99 + 18 * n, if spare { 9 } else { -1 });
        assert_eq!(result.stdout, expected.as_bytes());
    };
    run(0, true);
    let entry = slot(&cold.image, b"plus").0;
    let text = section(&cold.image, b".text");
    let jump = text.offset + entry - text.addr;
    let mut previous = cold.image.clone();
    for n in [4, 12, 25, 1] {
        let mut edit = publish("replace-link", Some(&source(n, true)));
        let (new, size) = slot(&edit.image, b"plus");
        let (other, _) = slot(&edit.image, b"second");
        let (old, _) = slot(&previous, b"plus");
        let ext = section(&edit.image, b".bald.text");
        let (start, offset, tail) = (ext.addr, ext.offset, ext.offset + ext.size - 1);
        assert!(new >= start && other >= start && new != other);
        if n == 12 {
            // Trap fill alone cannot justify a missing generation.
            let mut skipped = bald_validate::HostedHistory::start(&cold).unwrap();
            let err = skipped.validate(&edit).unwrap_err();
            assert!(
                matches!(&err, Error::Contradiction(s) if s.contains("invalid replacement text extension")),
                "{err}"
            );
        }
        if n == 12 || n == 25 {
            assert_ne!(old, new);
            assert_ne!(slot(&previous, b"second").0, other);
            for wrong in [old, other] {
                let rel = i32::try_from(wrong - (entry + 5)).unwrap();
                damage(&mut history, &mut edit, jump + 1, &rel.to_le_bytes(), "invalid forwarding jump");
            }
            let retired = offset + old - start;
            assert_eq!(edit.image[retired as usize], 0xcc);
            damage(&mut history, &mut edit, retired, &[previous[retired as usize]], "retired shared code");
        }
        if n == 1 {
            assert!(size < slot(&previous, b"plus").1);
            damage(&mut history, &mut edit, tail, &[0x90], "retired shared code");
        }
        history.validate(&edit).unwrap();
        run(n, true);
        previous = edit.image;
    }
    let old_symbols = section(&previous, b".dynsym");
    let old_header = section(&previous, b".eh_frame_hdr");
    let mut removed = publish("replace-link", Some(&source(1, false)));
    let strings = section(&removed.image, b".dynstr");
    let unused = strings.offset + strings.data.windows(6).position(|s| s == b"spare\0").unwrap() as u64;
    let symbols = section(&removed.image, b".dynsym").offset;
    assert_ne!(symbols, old_symbols.offset);
    let header = section(&removed.image, b".eh_frame_hdr");
    assert_eq!(header.size + 8, old_header.size);
    let retired_row = header.offset + header.size;
    for (site, why) in [
        (old_symbols.offset, "retired dynamic tables"),
        (unused, "unexplained client dynamic string"),
        (retired_row, "retired frame search rows"),
    ] {
        let bad = removed.image[site as usize] ^ 1;
        damage(&mut history, &mut removed, site, &[bad], why);
    }
    history.validate(&removed).unwrap();
    run(1, false);
    let mut restored = publish("replace-link", Some(&source(1, true)));
    let table = section(&restored.image, b".dynsym");
    assert_eq!(table.offset, symbols);
    let spare = table.offset + table.size;
    damage(&mut history, &mut restored, spare, &[1], "unexplained bytes in loader table reserve");
    history.validate(&restored).unwrap();
    run(1, true);
    let restart = publish("null-link", None);
    assert_eq!(restored.image, restart.image);
    history.validate(&restart).unwrap();
    run(1, true);
}
