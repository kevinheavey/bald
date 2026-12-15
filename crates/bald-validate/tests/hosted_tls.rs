//! Two compiler-built libraries with distinct and interposing TLS exports.
//! Verify all links before asking glibc to create a fresh thread's templates.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu", not(kani)))]
#![forbid(unsafe_code)]
mod hosted;

use bald_validate::{Error, HostedHistory, validate_invocation};
use bald_validate_capture::Replay;
use bald_validate_elf::{Elf, Section, parse_pie};
use std::fs;
use std::process::Command;

const PROVIDER: &str = r#"
#include <stdio.h>
#ifdef LEFT
__thread int left_token=11, common_token=101;
__thread int left_zero;
__attribute__((constructor)) static void init(void){puts("left");}
static __thread int local __attribute__((tls_model("local-dynamic")));
int left(void){return left_token+common_token+left_zero+local++;}
#else
__thread int right_token=23, common_token=202;
__thread int right_zero;
__attribute__((constructor)) static void init(void){puts("right");}
int right(void){return right_token+common_token+right_zero;}
#endif
"#;
const CLIENT: &str = r#"
#include <pthread.h>
#include <stdio.h>
extern __thread int left_token, right_token, common_token;
extern int left(void), right(void);
static __thread volatile int own __attribute__((aligned(64),tls_model("local-exec"))) = 37;
static void *task(void *p){
 printf("%d %d %d %d %d %d\n",left_token,right_token,common_token,left(),right(),own);
 return p;
}
int main(void){
 pthread_t thread;
 left_token=33;
 right_token=44;
 common_token+=5;
 own+=6;
 task(NULL);
 if (pthread_create(&thread,NULL,task,NULL)) return 1;
 return pthread_join(thread,NULL);
}
"#;

#[test]
#[ignore = "requires GCC, Clang, glibc, Bald and the link_snapshot example"]
fn hosted_tls_module_identity_and_interposition() {
    for (cc, driver, right_mode) in [("gcc", "bfd", "-mtls-dialect=gnu2"), ("clang", "lld", "-ftls-model=initial-exec")]
    {
        let library = |soname: &str, which: &str, mode: &str| {
            let tmp = tempfile::tempdir().unwrap();
            let saved = hosted::capture(
                tmp.path(),
                cc,
                driver,
                PROVIDER,
                &["-fPIC", "-shared", which, mode, &format!("-Wl,-soname,{soname},--build-id=0x456789ab")],
            );
            let proof = validate_invocation(&saved.invocation, &saved.image).unwrap();
            assert!(proof.dynamic_fields >= 9 && proof.fields >= 12);
            mutations(&saved);
            saved
        };
        let left =
            library("libleft.so", "-DLEFT", if cc == "gcc" { "-ftls-model=global-dynamic" } else { "-Wl,-z,now" });
        let right = library("libright.so", "-ULEFT", right_mode);
        let offset = |saved: &Replay, name: &[u8]| {
            let elf = parse_pie(&saved.image).unwrap();
            elf.symbols.iter().find(|s| s.name == name).unwrap().value
        };
        // Same offsets, different modules. No arithmetic check alone
        // can tell a left_token slot from a right_token slot.
        assert_eq!(offset(&left, b"left_token"), offset(&right, b"right_token"));
        for (one, two, initial, order) in
            [("libleft.so", "libright.so", 101, "right\nleft"), ("libright.so", "libleft.so", 202, "left\nright")]
        {
            let tmp = tempfile::tempdir().unwrap();
            let dir = tmp.path();
            fs::write(dir.join("libleft.so"), &left.image).unwrap();
            fs::write(dir.join("libright.so"), &right.image).unwrap();
            let app = hosted::capture(
                dir,
                cc,
                driver,
                CLIENT,
                &["-fPIE", "-pie", "-Wl,--build-id=0x456789ab", &format!("./{one}"), &format!("./{two}")],
            );
            let selected = bald_validate_invocation::select_dynamic(&app.invocation).unwrap();
            for library in [&left, &right] {
                assert!(selected.dsos.iter().any(|d| d.bytes.as_ref() == library.image.as_slice()));
            }
            validate_invocation(&app.invocation, &app.image).unwrap();
            mutations(&app);
            let result = Command::new(dir.join("app")).env_clear().env("LD_LIBRARY_PATH", dir).output().unwrap();
            assert!(result.status.success(), "{result:?}");
            let expected = format!(
                "{order}\n33 44 {} {} {} 43\n11 23 {initial} {} {} 37\n",
                initial + 5,
                initial + 38,
                initial + 49,
                initial + 11,
                initial + 23
            );
            assert_eq!(String::from_utf8(result.stdout).unwrap(), expected);
        }
    }
}

fn section<'a>(elf: &Elf<'a>, name: &[u8]) -> Section<'a> {
    *elf.sections.iter().find(|s| s.name == name).unwrap()
}

fn mutations(saved: &Replay) {
    let elf = parse_pie(&saved.image).unwrap();
    let shared = saved.invocation.shared;
    let dynsym = section(&elf, b".dynsym");
    let names = section(&elf, b".dynstr").data;
    let symbol = |name: &[u8]| {
        dynsym.data.as_chunks::<24>().0.iter().position(|row| {
            let start = u32::from_le_bytes(row[..4].try_into().unwrap()) as usize;
            row[4] & 15 == 6 && names[start..].starts_with(name)
        })
    };
    let left = symbol(b"left_token\0");
    let own = left.or_else(|| symbol(b"right_token\0")).unwrap();
    let other = symbol(if shared { b"common_token\0" } else { b"right_token\0" }).unwrap();
    let reject = |image: &[u8], reason: &str| {
        let err = validate_invocation(&saved.invocation, image).unwrap_err();
        assert!(matches!(&err,Error::Contradiction(s) if s.contains(reason)), "expected {reason:?}, got {err}");
    };
    let change = |offset: usize, reason: &str| {
        let mut bad = saved.image.clone();
        bad[offset] ^= 1;
        reject(&bad, reason);
    };
    let descriptors =
        section(&elf, b".rela.plt").data.as_chunks::<24>().0.iter().any(|r| r[8..12] == 36u32.to_le_bytes());
    let table = section(&elf, if descriptors { b".rela.plt" } else { b".rela.dyn" });
    let rows = table.data.as_chunks::<24>().0;
    let dynamic = shared && left.is_some();
    let kind = if descriptors {
        36u32
    } else if dynamic {
        16
    } else {
        18
    };
    let row = |symbol: usize, kind: u32| {
        rows.iter().position(|r| r[8..12] == kind.to_le_bytes() && r[12..16] == (symbol as u32).to_le_bytes()).unwrap()
    };
    let at = |i: usize| table.offset as usize + 24 * i;
    let mut bad = saved.image.clone();
    for kind in if dynamic { &[16, 17][..] } else { std::slice::from_ref(&kind) } {
        let a = at(row(own, *kind));
        let b = at(row(other, *kind));
        for n in 12..16 {
            bad.swap(a + n, b + n);
        }
    }
    reject(&bad, "expected target");
    if !shared {
        // The import displacements coexist with a cache-line-aligned
        // static module. Keep all TPOFF64 imports intact but halve its
        // required alignment, changing the TP-relative local layout.
        let header = elf.segments.iter().position(|p| p.kind == 7).unwrap();
        assert_eq!(elf.segments[header].align, 64);
        let align = elf.phoff as usize + header * 56 + 48;
        let mut bad = saved.image.clone();
        bad[align] = 32;
        let error = validate_invocation(&saved.invocation, &bad).unwrap_err();
        assert!(matches!(&error, Error::Contradiction(s) if s.contains("TLS")), "{error}");
        let dynamic = section(&elf, b".dynamic");
        let offsets = dynamic
            .data
            .as_chunks::<16>()
            .0
            .iter()
            .enumerate()
            .filter(|(_, r)| r[..8] == 1u64.to_le_bytes())
            .map(|(i, _)| dynamic.offset as usize + 16 * i)
            .collect::<Vec<_>>();
        let mut bad = saved.image.clone();
        for n in 8..16 {
            bad.swap(offsets[0] + n, offsets[1] + n);
        }
        reject(&bad, "wrong DT_NEEDED");
        return;
    }
    change(dynsym.offset as usize + 24 * own + 8, "wrong shared export");
    let got = section(&elf, if descriptors { b".got.plt" } else { b".got" });
    let slot = u64::from_le_bytes(rows[row(own, kind)][..8].try_into().unwrap());
    change((got.offset + slot - got.addr) as usize, "nonzero initial dynamic TLS word");
    if dynamic {
        let mut bad = saved.image.clone();
        let dst = at(row(own, 17)) + 12;
        bad[dst..dst + 4].copy_from_slice(&(other as u32).to_le_bytes());
        reject(&bad, "mismatched TLS module and offset");
        let local = at(row(0, 16));
        change(local + 16, "invalid or duplicate TLS module relocation");
    }
    if descriptors {
        let plt = section(&elf, b".plt");
        change((plt.offset + plt.size - 1) as usize, "wrong hosted TLSDESC resolver");
    }
}

const IMPORTS: &str = r#"
#include <stdio.h>
extern __thread int alpha,beta;
__attribute__((constructor)) static void init(void){puts("reader");}
#ifdef PRIVATE
__thread int extra=7;
#else
#define extra 0
#endif
int via(void){
#ifdef REVERSED
 return 100*beta+alpha+extra;
#else
 return 100*alpha+beta+extra;
#endif
}
"#;
const THROUGH: &str = r#"
#include <stdio.h>
extern __thread int alpha,beta;
extern int via(void);
int main(void){
 printf("%d %d %d\n",alpha,beta,via());
 alpha=31;
 beta=5;
 printf("%d %d %d\n",alpha,beta,via());
}
"#;

#[test]
#[ignore = "requires GCC, Clang, glibc, Bald and the link_snapshot example"]
fn shared_tls_imports_and_a_coherent_stale_reader() {
    for (cc, driver, modes) in [
        ("gcc", "bfd", ["-ftls-model=global-dynamic", "-mtls-dialect=gnu2"]),
        ("clang", "lld", ["-ftls-model=initial-exec", "-ftls-model=global-dynamic"]),
    ] {
        let side = |name: &str, value: i32| {
            let tmp = tempfile::tempdir().unwrap();
            let saved = hosted::capture(
                tmp.path(),
                cc,
                driver,
                &format!(
                    "#include <stdio.h>\n__thread int {name}={value};\n__attribute__((constructor)) static void init(void){{puts(\"{name}\");}}\n"
                ),
                &["-fPIC", "-shared", &format!("-Wl,-soname,lib{name}.so")],
            );
            validate_invocation(&saved.invocation, &saved.image).unwrap();
            let elf = parse_pie(&saved.image).unwrap();
            assert!(elf.symbols.iter().any(|s| s.name == name.as_bytes() && s.kind == 6 && s.value == 0));
            saved
        };
        let alpha = side("alpha", 11);
        let beta = side("beta", 23);
        let write = |dir: &std::path::Path| {
            fs::write(dir.join("libalpha.so"), &alpha.image).unwrap();
            fs::write(dir.join("libbeta.so"), &beta.image).unwrap();
        };
        let checked = |link: &Replay| {
            validate_invocation(&link.invocation, &link.image).unwrap();
            let selected = bald_validate_invocation::select_dynamic(&link.invocation).unwrap();
            for expected in [&alpha, &beta] {
                assert!(selected.dsos.iter().any(|d| d.bytes.as_ref() == expected.image.as_slice()));
            }
        };
        for (i, mode) in modes.into_iter().enumerate() {
            let reader = |order: &str| {
                let tmp = tempfile::tempdir().unwrap();
                write(tmp.path());
                let saved = hosted::capture(
                    tmp.path(),
                    cc,
                    driver,
                    IMPORTS,
                    &[
                        "-fPIC",
                        "-shared",
                        mode,
                        order,
                        if i == 0 { "-UPRIVATE" } else { "-DPRIVATE" },
                        "-Wl,-soname,libreader.so,--build-id=0x456789ab",
                        "./libalpha.so",
                        "./libbeta.so",
                    ],
                );
                checked(&saved);
                let elf = parse_pie(&saved.image).unwrap();
                assert_eq!(elf.segments.iter().any(|p| p.kind == 7), i == 1);
                let bad = swapped(&saved, &elf);
                let err = validate_invocation(&saved.invocation, &bad).unwrap_err();
                assert!(matches!(&err,Error::Contradiction(s) if s.contains("expected target")), "{err}");
                saved
            };
            let old = reader("-UREVERSED");
            let current = reader("-DREVERSED");
            let stale = validate_invocation(&current.invocation, &old.image).unwrap_err();
            assert!(
                matches!(&stale,Error::Contradiction(s) if s.contains("expected target")||s.contains("unrelocated byte")),
                "{stale}"
            );

            let tmp = tempfile::tempdir().unwrap();
            let dir = tmp.path();
            write(dir);
            let path = dir.join("libreader.so");
            fs::write(&path, &current.image).unwrap();
            let app = hosted::capture(
                dir,
                cc,
                driver,
                THROUGH,
                &["-fPIE", "-pie", "./libreader.so", "./libalpha.so", "./libbeta.so"],
            );
            checked(&app);
            let selected = bald_validate_invocation::select_dynamic(&app.invocation).unwrap();
            assert!(selected.dsos.iter().any(|d| d.bytes.as_ref() == current.image.as_slice()));
            // The older DSO is independently well formed, with the same
            // SONAME and ABI. Loading that stale file changes both calls.
            for (provider, first, second) in [(&current, 2311, 531), (&old, 1123, 3105)] {
                fs::write(&path, &provider.image).unwrap();
                let result = Command::new(dir.join("app")).env_clear().env("LD_LIBRARY_PATH", dir).output().unwrap();
                assert!(result.status.success(), "{result:?}");
                let extra = 7 * i;
                let expected = format!("beta\nalpha\nreader\n11 23 {}\n31 5 {}\n", first + extra, second + extra);
                assert_eq!(String::from_utf8(result.stdout).unwrap(), expected);
            }
        }
    }
}

fn swapped(saved: &Replay, elf: &Elf<'_>) -> Vec<u8> {
    let table = section(elf, b".dynsym");
    let names = section(elf, b".dynstr").data;
    let index = |name: &[u8]| {
        table
            .data
            .as_chunks::<24>()
            .0
            .iter()
            .position(|row| {
                let start = u32::from_le_bytes(row[..4].try_into().unwrap()) as usize;
                row[4] & 15 == 6 && row[6..8] == [0; 2] && names[start..].starts_with(name)
            })
            .unwrap() as u32
    };
    let (a, b) = (index(b"alpha\0"), index(b"beta\0"));
    let mut bad = saved.image.clone();
    let mut count = 0;
    for name in [b".rela.dyn", b".rela.plt"] {
        let s = section(elf, name);
        for (i, row) in s.data.as_chunks::<24>().0.iter().enumerate() {
            let symbol = u32::from_le_bytes(row[12..16].try_into().unwrap());
            if symbol == a || symbol == b {
                let at = s.offset as usize + i * 24 + 12;
                bad[at..at + 4].copy_from_slice(&if symbol == a { b } else { a }.to_le_bytes());
                count += 1;
            }
        }
    }
    assert!(matches!(count, 2 | 4));
    bad
}

const MOVING: &str = r#"
#include <stdio.h>
extern __thread int alpha, beta;
extern int from_alpha(int), from_beta(int);
__thread int data[N]={VAL,[N-1]=7};
__thread int zero[N];
__attribute__((constructor)) static void init(void){puts("hello");}
int (* const dispatch[2])(int)={from_alpha,from_beta};
int FUNC(int x){return x+400;}
int answer(int x){return x+alpha+100*beta+data[0]++ +data[N-1]+zero[N-1]++;}
"#;
const THREADS: &str = r#"
#include <pthread.h>
#include <stdio.h>
#include <dlfcn.h>
extern __thread int alpha, beta;
extern int answer(int);
typedef int (*function)(int);
static void *task(void *p){
    const function *table=dlsym(RTLD_DEFAULT,"dispatch");
    if (!table) return p;
    int first=answer(3), next=answer(3);
    printf("%d %d %d %d\n",first,next,table[0](1),table[1](1));
    return p;
}
int main(void){
    pthread_t thread;
    printf("%d %d\n",dlsym(RTLD_DEFAULT,"plus")!=NULL,dlsym(RTLD_DEFAULT,"more")!=NULL);
    alpha=31;
    beta=5;
    task(NULL);
    if (pthread_create(&thread,NULL,task,NULL)) return 1;
    return pthread_join(thread,NULL);
}
"#;

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn tls_transfer_with_protected_pointers_and_renamed_exports() {
    let side = |name: &str, value: i32| {
        let tmp = tempfile::tempdir().unwrap();
        let source = format!(
            "#include <stdio.h>\n__thread int {name}={value};\nint from_{name}(int n){{return {value}+n;}}\n__attribute__((constructor)) static void init(void){{puts(\"{name}\");}}\n"
        );
        let link = hosted::capture(
            tmp.path(),
            "gcc",
            "bfd",
            &source,
            &["-fPIC", "-shared", &format!("-Wl,-soname,lib{name}.so")],
        );
        validate_invocation(&link.invocation, &link.image).unwrap();
        let elf = parse_pie(&link.image).unwrap();
        assert!(elf.symbols.iter().any(|s| s.name == name.as_bytes() && s.kind == 6 && s.value == 0));
        link
    };
    let alpha = side("alpha", 11);
    let beta = side("beta", 23);
    let check_inputs = |link: &Replay| {
        let selected = bald_validate_invocation::select_dynamic(&link.invocation).unwrap();
        for expected in [&alpha, &beta] {
            assert!(selected.dsos.iter().any(|d| d.bytes.as_ref() == expected.image.as_slice()));
        }
    };
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("libalpha.so"), &alpha.image).unwrap();
    fs::write(dir.join("libbeta.so"), &beta.image).unwrap();
    fs::write(dir.join("reader.c"), MOVING).unwrap();
    let mut gcc = hosted::compiler(dir, "gcc", "bfd");
    fs::write(dir.join("shim/ld.bfd"), "#!/bin/sh\nexec \"$SNAPSHOT\" run-edits frozen \"$DRIVER\" \"$@\" >pin\n")
        .unwrap();
    gcc.args([
        "-Bshim/",
        "-fuse-ld=bfd",
        "-shared",
        "-Wl,--incremental,--no-fork,--stats,--eh-frame-hdr,-soname,libdemo.so,--build-id=0x1234abcd",
        "reader.o",
        "./libalpha.so",
        "./libbeta.so",
        "-o",
        "libdemo.so",
    ]);
    let mut publish = |n: i32, value: i32, name: &str, route: &str| {
        if route != "null-link" {
            assert!(
                Command::new("gcc")
                    .current_dir(dir)
                    .args([
                        "-fPIC",
                        "-O2",
                        "-ffunction-sections",
                        "-fno-reorder-functions",
                        &format!("-DN={n}"),
                        &format!("-DVAL={value}"),
                        &format!("-DFUNC={name}"),
                        "-c",
                        "reader.c"
                    ])
                    .status()
                    .unwrap()
                    .success()
            );
        }
        let result = gcc.output().unwrap();
        let log = String::from_utf8_lossy(&result.stderr);
        assert!(result.status.success() && log.contains(&format!("{route}:")), "{log}");
        let frozen = dir.join("frozen");
        let saved =
            bald_validate_capture::replay(&frozen, fs::read_to_string(dir.join("pin")).unwrap().trim()).unwrap();
        fs::remove_dir_all(frozen).unwrap();
        assert_eq!(saved.image, fs::read(dir.join("libdemo.so")).unwrap());
        check_inputs(&saved);
        saved
    };
    let cold = publish(3, 1, "plus", "startup");
    let mut history = HostedHistory::start(&cold).unwrap();
    let client = tempfile::tempdir().unwrap();
    for name in ["libalpha.so", "libbeta.so", "libdemo.so"] {
        fs::copy(dir.join(name), client.path().join(name)).unwrap();
    }
    let app = hosted::capture(
        client.path(),
        "gcc",
        "bfd",
        THREADS,
        &["-fPIE", "-pie", "./libdemo.so", "./libalpha.so", "./libbeta.so"],
    );
    check_inputs(&app);
    let selected = bald_validate_invocation::select_dynamic(&app.invocation).unwrap();
    assert!(selected.dsos.iter().any(|d| d.bytes.as_ref() == cold.image.as_slice()));
    validate_invocation(&app.invocation, &app.image).unwrap();
    let run = |value: i32, names: &str| {
        let result = Command::new(client.path().join("app")).env_clear().env("LD_LIBRARY_PATH", dir).output().unwrap();
        assert!(result.status.success(), "{result:?}");
        // Each call adds the two external TLS words and both local
        // endpoints. The second call sees two per-thread increments.
        let main = 3 + 31 + 100 * 5 + value + 7;
        let worker = 3 + 11 + 100 * 23 + value + 7;
        let expected =
            format!("beta\nalpha\nhello\n{names}\n{} {} 12 24\n{} {} 12 24\n", main, main + 2, worker, worker + 2);
        assert_eq!(result.stdout, expected.as_bytes());
    };
    run(1, "1 0");
    let start = parse_pie(&cold.image).unwrap();
    let original = section(&start, b".tdata").offset;
    let mut previous = None;
    for (n, value, name, names) in [(7, 2, "more", "0 1"), (3, 3, "plus", "1 0")] {
        let edit = publish(n, value, name, "replace-link");
        let elf = parse_pie(&edit.image).unwrap();
        let moved = section(&elf, b".tdata");
        let got = section(&elf, b".got");
        assert_eq!(section(&elf, b".data.rel.ro").size, 16);
        assert_eq!(got.offset + got.size, moved.offset);
        assert!(moved.offset > original);
        assert_ne!(section(&start, b".dynsym").offset, section(&elf, b".dynsym").offset);
        reject_wrong_transfer(&mut history, &edit, &elf, original, previous);
        previous = Some(moved.offset);
        history.validate(&edit).unwrap();
        run(value, names);
    }
    history.validate(&publish(3, 3, "plus", "null-link")).unwrap();
    run(3, "1 0");
}

// Swap both words of each module pair, then independently swap two
// complete pointer bindings. Every replacement target exists in scope.
fn reject_wrong_transfer(
    history: &mut HostedHistory,
    edit: &Replay,
    elf: &Elf<'_>,
    original: u64,
    previous: Option<u64>,
) {
    let mut reject = |image, reason: &str| {
        let bad = Replay {
            invocation: edit.invocation.clone(),
            environment: edit.environment.clone(),
            driver_sha256: edit.driver_sha256.clone(),
            image,
        };
        let err = history.validate(&bad).unwrap_err();
        assert!(matches!(&err, Error::Contradiction(s) if s.contains(reason)), "expected {reason}, got {err}");
    };
    reject(swapped(edit, elf), "expected target");
    let table = section(elf, b".rela.dyn");
    let mut wrong = edit.image.clone();
    let end = (table.offset + table.size) as usize;
    let pointers = section(elf, b".data.rel.ro");
    for at in [end - 48, end - 24] {
        let site = u64::from_le_bytes(wrong[at..at + 8].try_into().unwrap());
        assert!((pointers.addr..pointers.addr + pointers.size).contains(&site));
    }
    for i in 12..16 {
        wrong.swap(end - 48 + i, end - 24 + i);
    }
    reject(wrong, "wrong imported pointer");
    let got = section(elf, b".got");
    let moved = section(elf, b".tdata").offset;
    let module = table.data.as_chunks::<24>().0.iter().find(|r| r[8..12] == 16u32.to_le_bytes()).unwrap();
    let slot = u64::from_le_bytes(module[..8].try_into().unwrap());
    for (offset, reason) in [
        (original, "retired hosted TLS prefix"),
        (moved, "unrelocated byte"),
        (moved - 1, "GOT spare"),
        (got.offset + slot - got.addr, "nonzero initial dynamic TLS word"),
    ] {
        let mut wrong = edit.image.clone();
        wrong[offset as usize] ^= 1;
        reject(wrong, reason);
    }
    if let Some(old) = previous {
        assert!(moved < old);
        let mut wrong = edit.image.clone();
        wrong[old as usize] ^= 1;
        reject(wrong, "retired hosted TLS tail");
    }
}

#[test]
#[ignore = "requires Clang, glibc, Bald and the link_snapshot example"]
fn local_dynamic_tls_binds_a_hidden_definition_in_another_object() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("slot.c"), "__attribute__((visibility(\"hidden\"))) __thread int slot[2] = {2, 3};\n")
        .unwrap();
    assert!(Command::new("clang").current_dir(dir.path()).args(["-fPIC", "-c", "slot.c"]).status().unwrap().success());
    let saved = hosted::capture(
        dir.path(),
        "clang",
        "lld",
        r#"
        extern __attribute__((visibility("hidden"),tls_model("local-dynamic"))) __thread int slot[2];
        int read_slot(void){return slot[1];}
        "#,
        &["-fPIC", "-shared", "slot.o", "-Wl,-soname,libtls.so,--build-id=0x34567890"],
    );
    let selected = bald_validate_invocation::select_dynamic(&saved.invocation).unwrap();
    let field = selected
        .objects
        .iter()
        .find_map(|bytes| {
            let obj = bald_validate_elf::parse(bytes).unwrap();
            let base = obj.relas.iter().find(|r| r.kind == 20 && obj.symbols[r.symbol].section == 0)?;
            let offset = obj.relas.iter().find(|r| r.kind == 21 && r.symbol == base.symbol && r.addend == 4)?;
            let reader = obj.symbols.iter().find(|s| s.name == b"read_slot" && s.section == offset.section)?;
            Some((offset.offset - reader.value) as usize)
        })
        .unwrap();
    validate_invocation(&saved.invocation, &saved.image).unwrap();
    let out = parse_pie(&saved.image).unwrap();
    let text = section(&out, b".text");
    let entry = out.symbols.iter().find(|s| s.name == b"read_slot" && s.section != 0).unwrap();
    let start = (text.offset + entry.value - text.addr) as usize;
    let mut damaged = saved.image.clone();
    // Redirect the load from slot[1] to the valid but stale slot[0].
    assert_eq!(&damaged[start + field..start + field + 4], &4i32.to_le_bytes());
    damaged[start + field] = 0;
    assert!(matches!(validate_invocation(&saved.invocation, &damaged), Err(Error::Contradiction(_))));
}

#[test]
#[ignore = "requires Clang, glibc, Bald and the link_snapshot example"]
fn script_local_gd_pairs_retain_the_winning_tls_offsets() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("exports.map"), "HOOKS { global: read_slots; local: *; };").unwrap();
    fs::write(dir.path().join("slots.c"), "__thread int first = 11; __attribute__((weak)) __thread int second = 23;")
        .unwrap();
    assert!(Command::new("clang").current_dir(dir.path()).args(["-fPIC", "-c", "slots.c"]).status().unwrap().success());
    let saved = hosted::capture(
        dir.path(),
        "clang",
        "lld",
        "extern __thread int first, second; int read_slots(void){return first + second;}",
        &["-fPIC", "-shared", "slots.o", "-Wl,--version-script=exports.map,-soname,libslots.so,--build-id=0x34567890"],
    );
    validate_invocation(&saved.invocation, &saved.image).unwrap();
    let out = parse_pie(&saved.image).unwrap();
    let got = section(&out, b".got");
    let sites: Vec<_> = section(&out, b".rela.dyn")
        .data
        .as_chunks::<24>()
        .0
        .iter()
        .filter(|r| r[8..16] == 16u64.to_le_bytes())
        .map(|r| (got.offset + u64::from_le_bytes(r[..8].try_into().unwrap()) - got.addr) as usize)
        .collect();
    assert_eq!(sites.len(), 2);
    let offset = |at: usize| u64::from_le_bytes(saved.image[at + 8..at + 16].try_into().unwrap());
    let mut offsets = [offset(sites[0]), offset(sites[1])];
    offsets.sort_unstable();
    assert_eq!(offsets, [0, 4]);
    let mut wrong = saved.image.clone();
    // Both offsets still name valid objects. Each call must choose its own.
    for &at in &sites {
        wrong[at + 8] ^= 4;
    }
    assert!(matches!(validate_invocation(&saved.invocation, &wrong), Err(Error::Contradiction(_))));
}
