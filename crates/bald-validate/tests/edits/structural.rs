use super::*;

fn consumer(cold: &Replay, source: &str) -> impl Fn(&Path, &str) + use<> {
    let appdir = tempfile::tempdir().unwrap();
    fs::write(appdir.path().join("libdemo.so"), &cold.image).unwrap();
    let app = hosted::capture(appdir.path(), "gcc", "bfd", source, &["-fPIE", "-pie", "./libdemo.so"]);
    validate_invocation(&app.invocation, &app.image).unwrap();
    move |dir, expected| {
        let output = Command::new(appdir.path().join("app")).env_clear().env("LD_LIBRARY_PATH", dir).output().unwrap();
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, format!("init\n{expected}\nfini\n").as_bytes());
    }
}

#[test]
#[ignore = "requires GNU C++, glibc, Bald and link_snapshot"]
fn exceptions_tls_versions() {
    structural_edit(false, false);
}

#[test]
#[ignore = "requires GNU C++, glibc, Bald and link_snapshot"]
fn exceptions_tls_versions_and_moved_pointers() {
    structural_edit(true, false);
}

#[test]
#[ignore = "requires GNU C++, glibc, Bald and link_snapshot"]
fn exceptions_tls_and_two_moved_tables() {
    structural_edit(true, true);
}

fn structural_edit(move_pointers: bool, two: bool) {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let build = |width: usize, n: usize| {
        let grow = "n+=counter;".repeat(n);
        let dispatch = "extern int (*const dispatch[])(int)={plus,spare};";
        let backup = "extern int (*const backup[])(int)={spare,plus};";
        let (first, second) = if !move_pointers {
            (dispatch, "")
        } else if width == 3 {
            (dispatch, backup)
        } else {
            (backup, dispatch)
        };
        let extra = if two {
            format!("{first}\n{second}")
                .replace("dispatch", "more")
                .replace("backup", "unused")
                .replace("extern int", r#"extern __attribute__((section(".data.rel.ro.extra"))) int"#)
        } else {
            String::new()
        };
        let src = format!(
            r#"
#include <stdio.h>
extern "C" {{
volatile int counter=3;
__thread int local[{width}] __attribute__((aligned(4)))={{7}};
__attribute__((constructor)) static void init(){{puts("init");}}
__attribute__((destructor)) static void fini(){{puts("fini");}}
__attribute__((noinline)) int plus(int n){{if(n<0) throw n; {grow} return n+local[{width}-1]+local[0]++;}}
int spare(int n){{return n+3;}}
{first}
{second}
{extra}
int answer(int n){{try {{return plus(n);}} catch(int e) {{ {grow} return e+n;}}}}
}}
"#
        );
        fs::write(dir.join("lib.cc"), src).unwrap();
        assert!(
            Command::new("g++")
                .current_dir(dir)
                .args([
                    "-O2",
                    "-fPIC",
                    "-ffunction-sections",
                    "-fno-reorder-functions",
                    "-fno-toplevel-reorder",
                    "-fno-reorder-blocks-and-partition",
                    "-c",
                    "lib.cc"
                ])
                .status()
                .unwrap()
                .success()
        );
    };
    build(3, 1);
    let args = driver_args(dir, "g++", true, &["lib.o"]);
    fs::write(dir.join("exports.map"), "DEMO_1 { global: plus; counter; }; DEMO_2 { global: answer; };").unwrap();
    let cold = publish(dir, &args, "startup");
    let mut history = HostedHistory::start(&cold).unwrap();
    let run = consumer(
        &cold,
        r#"
#include <stdio.h>
#include <dlfcn.h>
extern int answer(int),plus(int);
int main(void) {
    int (*const *p)(int)=dlsym(RTLD_DEFAULT,"dispatch");
    if (!p || p[0]!=plus) return 1;
    int a=p[0](2), b=answer(-8);
    printf("%d %d %d %d\n",a,b,p[1](3),answer(3));
}"#,
    );
    let mut previous = slot(&cold.image, b"dispatch").0;
    for (width, n) in [(7, 5), (3, 12)] {
        build(width, n);
        let mut edit = publish(dir, &args, "replace-link");
        if move_pointers {
            let dispatch = slot(&edit.image, b"dispatch").0;
            let got = section(&edit.image, b".got");
            assert!(dispatch != previous && dispatch >= got.addr && dispatch + 16 <= got.addr + got.size);
            if two {
                let more = slot(&edit.image, b"more").0;
                assert!(
                    more != dispatch && more >= got.addr && more + 16 <= got.addr + got.size,
                    "dispatch={dispatch:#x} more={more:#x} got={:#x}",
                    got.addr
                );
            }
            let pointer = got.offset + (dispatch - got.addr);
            let active = got.addr.to_le_bytes();
            let symtab = section(&edit.image, b".symtab");
            let i = symtab
                .data
                .as_chunks::<24>()
                .0
                .iter()
                .position(|r| {
                    r[4] == 0x11
                        && (got.addr..got.addr + got.size).contains(&u64::from_le_bytes(r[8..16].try_into().unwrap()))
                })
                .unwrap();
            let anchor = symtab.offset + 24 * i as u64 + 8;
            if two {
                let copy = slot(&edit.image, b"more").0;
                let mut aliased = symtab.data.to_vec();
                let mut changed = 0;
                for row in aliased.as_chunks_mut::<24>().0 {
                    let address = u64::from_le_bytes(row[8..16].try_into().unwrap());
                    if row[4] == 0x11 && [copy, slot(&edit.image, b"unused").0].contains(&address) {
                        let target = if address == copy { dispatch } else { slot(&edit.image, b"backup").0 };
                        row[8..16].copy_from_slice(&target.to_le_bytes());
                        changed += 1;
                    }
                }
                assert_eq!(changed, 2);
                let at = symtab.offset;
                damage(&mut history, &mut edit, at, &aliased, "overlapping protected tables");
            }
            damage(&mut history, &mut edit, anchor, &active, "outside GOT spare");
            damage(&mut history, &mut edit, pointer, &[1], "nonzero incremental GOT spare");
            let rows = section(&edit.image, b".rela.dyn");
            let i = rows.data.as_chunks::<24>().0.iter().position(|r| r[..8] == dispatch.to_le_bytes()).unwrap();
            let field = rows.offset + 24 * i as u64;
            damage(&mut history, &mut edit, field, &previous.to_le_bytes(), "pointer");
            previous = dispatch;
        }
        let tls = section(&edit.image, b".tdata");
        let old = section(&cold.image, b".tdata");
        assert!(tls.addr > old.addr);
        let retired = section(&edit.image, b".gcc_except_table");
        let lsda = section(&edit.image, b".bald.rodata");
        assert!(lsda.size > 0 && lsda.addr > retired.addr);
        assert!(section(&edit.image, b".eh_frame").size > section(&cold.image, b".eh_frame").size);
        let relro = section(&edit.image, b".data.rel.ro");
        let old_pointer = relro.offset;
        for sym in [b"plus".as_slice(), b"answer"] {
            assert_ne!(slot(&cold.image, sym).0, slot(&edit.image, sym).0);
        }
        let checks = [
            (old.offset, "retired hosted TLS prefix"),
            (tls.offset, "unrelocated byte"),
            (retired.offset + retired.size - 1, "unexplained retired read-only bytes"),
            (lsda.offset, "unrelocated byte"),
            (old_pointer, if move_pointers { "changed retired protected pointers" } else { "relocation type" }),
        ];
        for (at, reason) in checks {
            let wrong = edit.image[at as usize] ^ 1;
            damage(&mut history, &mut edit, at, &[wrong], reason);
        }
        check_versions(&mut history, &mut edit);
        history.validate(&edit).unwrap();
        compare(dir, &args, &edit, |path| run(path, &format!("{} {} 6 {}", 9 + 3 * n, 3 * n as i32 - 16, 11 + 3 * n)));
    }
}

#[test]
#[ignore = "requires GCC, glibc, Bald and link_snapshot"]
fn two_functions() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    compile(dir, 0, Some(ORIGINAL));
    let build = |n: usize| {
        fs::write(
            dir.join("pair.s"),
            format!(
                r#"
.section .rodata.str1.1,"aMS",@progbits,1
.Ls: .string "reserve"
.text
.globl one,two
.type one,@function
.type two,@function
one: lea .Ls(%rip),%rax
mov $1,%eax
.fill {n},1,0x90
ret
.size one,.-one
two: mov $2,%eax
.fill {n},1,0x90
ret
.size two,.-two
.section .note.GNU-stack,"",@progbits
"#
            ),
        )
        .unwrap();
        assert!(Command::new("gcc").current_dir(dir).args(["-c", "pair.s"]).status().unwrap().success());
    };
    build(0);
    let args = publication_args(dir, false, &["left.o", "right.o", "pair.o"]);
    let cold = publish(dir, &args, "startup");
    let mut history = HostedHistory::start(&cold).unwrap();
    let run = consumer(
        &cold,
        r#"
#include <stdio.h>
#include <dlfcn.h>
extern int one(void),two(void);
int main(void) {
    if (one!=dlsym(RTLD_DEFAULT,"one") || two!=dlsym(RTLD_DEFAULT,"two")) return 1;
    printf("%d %d\n",one(),two());
}"#,
    );
    let text = section(&cold.image, b".text");
    let original = |name| slot(&cold.image, name).0;
    let mut prior = original(b"two");
    for n in [5, 15] {
        build(n);
        let mut edit = publish(dir, &args, "replace-link");
        let entry = original(b"two");
        let body = slot(&edit.image, b"two").0;
        assert_ne!(prior, body);
        let at = text.offset + entry - text.addr;
        // A different body, a chain via the first slot, a cycle and
        // the previous target must all be rejected.
        for wrong in [slot(&edit.image, b"one").0, original(b"one"), entry, prior] {
            let rel = i32::try_from(i128::from(wrong) - i128::from(entry + 5)).unwrap();
            damage(&mut history, &mut edit, at + 1, &rel.to_le_bytes(), "invalid forwarding jump");
        }
        damage(&mut history, &mut edit, at + 5, &[0x90], "unexplained released code");
        history.validate(&edit).unwrap();
        compare(dir, &args, &edit, |path| run(path, "1 2"));
        prior = body;
    }
}

#[test]
#[ignore = "requires GCC, glibc, Bald and link_snapshot"]
fn exact_text() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    compile(dir, 0, Some(ORIGINAL));
    let build = |size: usize, step: usize| {
        for i in 0..3 {
            let n = if i >= step {
                16
            } else if i < 2 {
                size / 3
            } else {
                size - 2 * (size / 3)
            };
            fs::write(
                dir.join(format!("f{i}.s")),
                format!(
                    r#"
.section .rodata.str1.1,"aMS",@progbits,1
.Ls: .string "reserve{i}"
.text
.globl f{i}
.type f{i},@function
f{i}: lea .Ls(%rip),%rax
mov ${i},%eax
.fill {},1,0x90
ret
.size f{i},.-f{i}
.section .note.GNU-stack,"",@progbits
"#,
                    n - 13
                ),
            )
            .unwrap();
        }
        assert!(Command::new("gcc").current_dir(dir).args(["-c", "f0.s", "f1.s", "f2.s"]).status().unwrap().success());
    };
    build(0, 0);
    let args = publication_args(dir, false, &["left.o", "right.o", "f0.o", "f1.o", "f2.o"]);
    let cold = publish(dir, &args, "startup");
    let mut history = HostedHistory::start(&cold).unwrap();
    let run = consumer(
        &cold,
        r#"
#include <stdio.h>
extern int f0(void),f1(void),f2(void);
int main(void){printf("%d %d %d\n",f0(),f1(),f2());}
"#,
    );
    for (step, n) in [(1, 0x200000), (2, 0x200000), (3, 0x200000), (3, 0x200001)] {
        build(n, step);

        let mut edit = publish(dir, &args, if n == 0x200000 { "replace-link" } else { "startup" });
        if step == 3 && n == 0x200000 {
            let full = section(&edit.image, b".bald.text");
            assert_eq!(full.size, n as u64);
            let last = full.offset + full.size - 1;
            damage(&mut history, &mut edit, last, &[0x90], "unrelocated byte");
        }
        history.validate(&edit).unwrap();
        compare(dir, &args, &edit, |path| run(path, "0 1 2"));
    }
}

#[test]
#[ignore = "requires GCC, glibc, Bald and link_snapshot"]
fn mixed_tls_models() {
    for (model, route) in
        [("-DLD", "replace-link"), ("-ftls-model=initial-exec", "replace-link"), ("-mtls-dialect=gnu2", "startup")]
    {
        eprintln!("{model}");
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        let build = |len: usize, v: usize| {
            fs::write(
                dir.join("models.c"),
                format!(
                    r#"
#include <stdio.h>
__attribute__((constructor)) static void init(void){{puts("init");}}
__attribute__((destructor)) static void fini(void){{puts("fini");}}
__thread int gd[{len}] __attribute__((aligned(64)))={{{v}}};
#ifdef LD
static __thread int ld __attribute__((tls_model("local-dynamic")))=100;
#else
__thread int ld=100;
#endif
int models(void){{return gd[0]++ + gd[{len}-1] + ld++;}}
"#
                ),
            )
            .unwrap();
            assert!(
                Command::new("gcc")
                    .current_dir(dir)
                    .args(["-O2", "-fPIC", "-ffunction-sections", "-fno-reorder-functions", model, "-c", "models.c"])
                    .status()
                    .unwrap()
                    .success()
            );
        };
        build(3, 1);
        let args = publication_args(dir, false, &["models.o"]);
        let cold = publish(dir, &args, "startup");
        let mut history = HostedHistory::start(&cold).unwrap();
        let run = consumer(
            &cold,
            r#"
#include <stdio.h>
#include <pthread.h>
extern int models(void);
static __thread volatile int own __attribute__((tls_model("local-exec")))=10000;
static void *work(void *arg){int a=models()+own++; printf("%d %d\n",a,models()+own);return arg;}
int main(void){pthread_t t; work(NULL);return pthread_create(&t,NULL,work,NULL)||pthread_join(t,NULL);}
"#,
        );
        // A changed TLSDESC template can patch in place. Growing it
        // still requires a fresh link when the descriptor must move.
        let steps = if model == "-mtls-dialect=gnu2" {
            &[(3, 2, "patch-link"), (19, 3, route), (19, 4, "patch-link"), (3, 5, route)][..]
        } else {
            &[(19, 2, route), (3, 3, route)]
        };
        for &(len, v, route) in steps {
            build(len, v);
            let mut edit = publish(dir, &args, route);
            if route == "patch-link" {
                let rows = section(&edit.image, b".rela.plt");
                let i = rows.data.as_chunks::<24>().0.iter().position(|row| row[8..12] == 36u32.to_le_bytes()).unwrap();
                let field = rows.offset + 24 * i as u64;
                let wrong = edit.image[field as usize] ^ 8;
                damage(&mut history, &mut edit, field, &[wrong], "invalid TLS relocation");
            }
            let tls = section(&edit.image, b".tdata");
            assert_eq!(tls.align, 64);
            assert!(tls.addr.is_multiple_of(64));
            if route == "replace-link" {
                let old = section(&cold.image, b".tdata").offset;
                assert!(tls.offset > old);
                let wrong = edit.image[old as usize] ^ 1;
                damage(&mut history, &mut edit, old, &[wrong], "retired hosted TLS prefix");
            }
            history.validate(&edit).unwrap();
            let line = format!("{} {}", 10100 + v, 10103 + v);
            compare(dir, &args, &edit, |path| run(path, &format!("{line}\n{line}")));
        }
    }
}

// One object carries one FDE and its CIE. Use DW_CFA_nop padding to
// consume exactly the available append space without growing .text.
#[test]
#[ignore = "requires GCC, GNU as, glibc, Bald and link_snapshot"]
fn exact_unwind() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    compile(dir, 0, Some(ORIGINAL));
    let build = |growth: usize, padding: u64| {
        fs::write(
            dir.join("frame.s"),
            format!(
                r#"
.section .rodata.str1.1,"aMS",@progbits,1
.Ls: .string "frame"
.text
.globl frame
.type frame,@function
frame:
.cfi_startproc
lea .Ls(%rip),%rax
mov ${growth},%eax
.fill {growth},1,0x90
.rept {padding}
.cfi_escape 0
.endr
ret
.cfi_endproc
.size frame,.-frame
.section .note.GNU-stack,"",@progbits
"#
            ),
        )
        .unwrap();
        assert!(Command::new("gcc").current_dir(dir).args(["-c", "frame.s"]).status().unwrap().success());
        let bytes = fs::read(dir.join("frame.o")).unwrap();
        bald_validate_elf::parse(&bytes).unwrap().sections.iter().find(|s| s.name == b".eh_frame").unwrap().size
    };
    let pair = build(0, 0);
    let args = publication_args(dir, false, &["left.o", "right.o", "frame.o"]);
    let cold = publish(dir, &args, "startup");
    let mut history = HostedHistory::start(&cold).unwrap();
    let run = consumer(
        &cold,
        r#"
#include <stdio.h>
extern int frame(void);
int main(void){printf("%d\n",frame());}
"#,
    );
    let initial = section(&cold.image, b".eh_frame").size;
    let spare = initial + 0x4_0000;
    assert_eq!(build(2, spare - pair), spare);
    let edit = publish(dir, &args, "replace-link");
    assert_eq!(section(&edit.image, b".eh_frame").size, initial + spare);
    history.validate(&edit).unwrap();
    compare(dir, &args, &edit, |path| run(path, "2"));
    assert_eq!(build(4, 0), pair);
    let fallback = publish(dir, &args, "startup");
    history.validate(&fallback).unwrap();
    compare(dir, &args, &fallback, |path| run(path, "4"));
}

fn words(dir: &Path, exports: u64, got: u64) {
    use std::fmt::Write;
    let mut source = String::from(
        r#"
.section .rodata.str1.1,"aMS",@progbits,1
.Ls: .string "extra"
.text
.globl count
.type count,@function
count:
lea .Ls(%rip),%rax
"#,
    );
    for i in 0..got {
        writeln!(source, "mov extra{i}@GOTPCREL(%rip),%rax").unwrap();
    }
    if got > 0 {
        source.push_str("mov (%rax),%eax\nadd $1,%eax\n");
    } else {
        writeln!(source, "mov ${exports},%eax").unwrap();
    }
    source.push_str("ret\n.size count,.-count\n.data\n");
    for i in 0..3000 {
        if i < exports {
            writeln!(source, ".globl extra{i}\n.type extra{i},@object\nextra{i}:\n.size extra{i},4").unwrap();
        }
        writeln!(source, ".long {i}").unwrap();
    }
    source.push_str(".section .note.GNU-stack,\"\",@progbits\n");
    fs::write(dir.join("words.s"), source).unwrap();
    assert!(Command::new("gcc").current_dir(dir).args(["-c", "words.s"]).status().unwrap().success());
}

fn initial_tables(dir: &Path, exports: u64) -> Vec<String> {
    words(dir, exports, 0);
    fs::write(
        dir.join("events.c"),
        r#"
#include <stdio.h>
__attribute__((constructor)) static void init(void){puts("init");}
__attribute__((destructor)) static void fini(void){puts("fini");}
"#,
    )
    .unwrap();
    assert!(
        Command::new("gcc")
            .current_dir(dir)
            .args(["-fPIC", "-ffunction-sections", "-c", "events.c"])
            .status()
            .unwrap()
            .success()
    );
    publication_args(dir, false, &["events.o", "words.o"])
}

#[test]
#[ignore = "requires GCC, GNU as, glibc, Bald and link_snapshot"]
fn exact_got() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entries = 16384 / 8;
    let args = initial_tables(dir, entries + 1);
    let cold = publish(dir, &args, "startup");
    let mut history = HostedHistory::start(&cold).unwrap();
    let run = consumer(
        &cold,
        r#"
#include <stdio.h>
extern int count(void);
int main(void){printf("%d\n",count());}
"#,
    );
    for count in [entries, entries + 1] {
        words(dir, entries + 1, count);
        let mut edit = publish(dir, &args, if count == entries { "replace-link" } else { "startup" });
        if count == entries {
            let got = section(&edit.image, b".got");
            let rows = section(&edit.image, b".rela.dyn");
            assert_eq!(got.size, section(&cold.image, b".got").size);
            assert_eq!(rows.size, section(&cold.image, b".rela.dyn").size + 24 * entries);
            let last = rows.offset + rows.size - 24;
            assert_eq!(rows.data.last_chunk::<24>().unwrap()[..8], (got.addr + got.size - 8).to_le_bytes());
            let past = (got.addr + got.size).to_le_bytes();
            damage(&mut history, &mut edit, last, &past, "unexpected new GOT site");
        }
        history.validate(&edit).unwrap();
        compare(dir, &args, &edit, |path| run(path, &count.to_string()));
    }
}

// Keep storage fixed and grow just the number of externally visible words.
#[test]
#[ignore = "requires GCC, GNU as, glibc, Bald and link_snapshot"]
fn exact_dynamic_symbols() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let args = initial_tables(dir, 1);
    let cold = publish(dir, &args, "startup");
    let mut history = HostedHistory::start(&cold).unwrap();
    let run = consumer(
        &cold,
        r#"
#include <stdio.h>
#include <dlfcn.h>
extern int count(void);
int main(void){
    char name[32]; int n=count();
    sprintf(name,"extra%d",n-1);
    int *last=dlsym(RTLD_DEFAULT,name);
    sprintf(name,"extra%d",n);
    if(!last || *last!=n-1 || dlsym(RTLD_DEFAULT,name)) return 1;
    printf("%d\n",n);
}
"#,
    );
    words(dir, 2, 0);
    let moved = publish(dir, &args, "replace-link");
    history.validate(&moved).unwrap();
    compare(dir, &args, &moved, |path| run(path, "2"));
    let first = section(&moved.image, b".dynsym");
    assert_ne!(first.offset, section(&cold.image, b".dynsym").offset);
    let rows = (2 * first.size + 0x10000) / 24;
    let limit = 2 + rows - first.size / 24;
    assert!(limit < 3000);
    for count in [limit, limit + 1] {
        words(dir, count, 0);
        let edit = publish(dir, &args, if count == limit { "replace-link" } else { "startup" });
        let symbols = section(&edit.image, b".dynsym");
        assert_eq!(symbols.offset == first.offset, count == limit);
        assert_eq!(symbols.size / 24, rows + (count - limit));
        history.validate(&edit).unwrap();
        compare(dir, &args, &edit, |path| run(path, &count.to_string()));
    }
}
