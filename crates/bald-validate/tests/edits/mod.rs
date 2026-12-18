mod structural;
use super::*;

fn compare(dir: &Path, args: &[String], edited: &Replay, run: impl Fn(&Path)) {
    let mut fresh_args = args.to_vec();
    let inc = args.iter().position(|a| a == "--incremental").unwrap();
    fresh_args[inc] = "--no-incremental".into();
    let out = args.iter().position(|a| a == "-o").unwrap() + 1;
    let fresh_dir = tempfile::tempdir_in(dir).unwrap();
    fresh_args[out] = fresh_dir.path().join("libdemo.so").to_str().unwrap().into();
    let fresh = publish(dir, &fresh_args, "startup");
    validate_invocation(&fresh.invocation, &fresh.image).unwrap();
    assert_eq!(fresh.invocation.inputs.len(), edited.invocation.inputs.len());
    for (a, b) in fresh.invocation.inputs.iter().zip(&edited.invocation.inputs) {
        assert!(a == b, "{:?} vs {:?}", a.path, b.path);
    }
    assert_eq!(fresh.invocation.version_script, edited.invocation.version_script);
    assert_eq!(exports(&edited.image), exports(&fresh.image));
    run(dir);
    run(fresh_dir.path());
}

// A forwarded function's exported extent describes a jump stub. Its
// body and target are checked independently on each link. Compare sizes
// for storage and preserve multiplicity for every loader write.
fn exports(bytes: &[u8]) -> impl std::fmt::Debug + PartialEq + '_ {
    let lib = bald_validate_provider::read(bytes).unwrap();
    let mut rows: Vec<_> = lib
        .exports()
        .iter()
        .map(|e| {
            let s = e.symbol;
            (s.name, s.bind, s.kind, s.vis, (s.kind != 2).then_some(s.size), e.version, e.default)
        })
        .collect();
    rows.sort_unstable();
    let elf = bald_validate_elf::parse_pie(bytes).unwrap();
    let mut dynamic = bald_validate_elf::dynamic::read(&elf, bald_validate_dynsym::generated).unwrap();
    let name = |offset: u64| bald_validate_elf::dynamic::string(dynamic.strings.data, offset).unwrap();
    let needed: Vec<_> = dynamic.tags.take_needed().into_iter().map(name).collect();
    let mut writes = Vec::new();
    for section in [b".rela.dyn", b".rela.plt"] {
        for r in dynamic.section(section).unwrap().data.as_chunks::<24>().0 {
            let kind = u32::from_le_bytes(r[8..12].try_into().unwrap());
            let index = u32::from_le_bytes(r[12..16].try_into().unwrap()) as usize;
            let symbol = dynamic.symbols.data.as_chunks::<24>().0[index];
            writes.push((kind, name(u32::from_le_bytes(symbol[..4].try_into().unwrap()).into())));
        }
    }
    writes.sort_unstable();
    (lib.soname(), rows, needed, writes)
}

fn variant(dir: &Path, n: usize, width: usize, value: usize, name: &str) {
    let extra = if name.is_empty() { String::new() } else { format!("int {name}(int n){{return n+3;}}") };
    let add = "n+=counter;".repeat(n);
    fs::write(
        dir.join("left.c"),
        format!(
            r#"
#include <stdio.h>
volatile int counter={value};
static const int table[]={{{value}+1,{value}+3}};
int constant(int n){{ return table[n&1]; }}
__attribute__((constructor)) static void init(void){{ puts("init"); }}
int plus(int n){{{add}return n+counter;}}
{extra}
"#
        ),
    )
    .unwrap();
    fs::write(
        dir.join("right.c"),
        format!(
            r#"
#include <stdio.h>
extern volatile int counter;
extern int constant(int);
__thread int local[{width}] __attribute__((aligned(4)))={{{value}, [{width}-1]=7}};
extern int plus(int);
int (* const dispatch[])(int)={{plus}};
__attribute__((destructor)) static void fini(void){{ puts("fini"); }}
int second(int n){{{add}return n+counter;}}
int answer(int n){{return plus(n)+second(n)+constant(n)+local[0]++ +local[{width}-1];}}
"#
        ),
    )
    .unwrap();
    compile_sources(dir);
}

const CHECK: &str = r#"
#include <stdio.h>
#include <dlfcn.h>
extern int answer(int),plus(int);
int main(void) {
    int (*const *dispatch)(int) = dlsym(RTLD_DEFAULT,"dispatch");
    if (!dispatch || *dispatch != plus) return 1;
    int a=answer(2), b=answer(2);
    printf("%d %d %d %d %d\n",a,b,dispatch[0](3),dlsym(RTLD_DEFAULT,"spare")!=NULL,dlsym(RTLD_DEFAULT,"other")!=NULL);
}
"#;

#[test]
#[ignore = "requires GCC, glibc, Bald and link_snapshot"]
fn generated_publications() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    variant(dir, 0, 3, 1, "spare");
    let args = publication_args(dir, true, &["left.o", "right.o"]);
    let script = dir.join("exports.map");
    let base = fs::read_to_string(&script).unwrap();
    let versions = |v| fs::write(&script, format!("{base} SLOT_{v} {{ global: constant; }};")).unwrap();
    versions(1);
    let cold = publish(dir, &args, "startup");
    let mut history = HostedHistory::start(&cold).unwrap();
    let tmp_client = tempfile::tempdir().unwrap();
    fs::write(tmp_client.path().join("libdemo.so"), &cold.image).unwrap();
    let app = hosted::capture(tmp_client.path(), "gcc", "bfd", CHECK, &["-fPIE", "-pie", "./libdemo.so"]);
    validate_invocation(&app.invocation, &app.image).unwrap();
    let check = |edit: &Replay, n: usize, value: usize, name: &str| {
        let a = 12 + 2 * value * (n + 2);
        let expected = format!(
            "init\n{a} {} {} {} {}\nfini\n",
            a + 1,
            3 + (n + 1) * value,
            usize::from(name == "spare"),
            usize::from(name == "other")
        );
        compare(dir, &args, edit, |path| {
            let out =
                Command::new(tmp_client.path().join("app")).env_clear().env("LD_LIBRARY_PATH", path).output().unwrap();
            assert!(out.status.success(), "{out:?}");
            assert_eq!(out.stdout, expected.as_bytes());
        });
    };
    check(&cold, 0, 1, "spare");
    let mut replayed = HostedHistory::start(&cold).unwrap();
    let seed = std::env::var("BALD_INTERNAL_TEST_EDIT_SEED").map_or(73u64, |s| s.parse().unwrap());
    let steps = std::env::var("BALD_INTERNAL_TEST_EDIT_STEPS").map_or(6usize, |s| s.parse().unwrap());
    assert!(steps >= 6);
    let mut random = seed;
    for step in 0..steps {
        random = random.wrapping_mul(6364136223846793005).wrapping_add(1);
        let value = (random >> 32) as usize % 127 + 1;
        let name = ["spare", "other", "", "spare", "other", "other"][step % 6];
        let n = [4, 14, 6, 2, 7, 14][step % 6] + (random >> 48) as usize % 3;
        let width = if step % 2 == 0 { 7 } else { 3 };
        eprintln!("seed {seed}, edit {step}, n={n}, width={width}, value={value}, name={name:?}");
        variant(dir, n, width, value, name);
        let reset = step % 6 == 4;
        if reset {
            versions(2 + step / 6);
        }
        let mut edit = publish(
            dir,
            &args,
            if reset {
                "startup"
            } else if step == 0 {
                "replace-link"
            } else {
                "replace-link|startup"
            },
        );
        if reset {
            assert!(matches!(history.validate(&edit), Err(Error::Unsupported(_))));
            history = HostedHistory::start(&edit).unwrap();
            replayed = HostedHistory::start(&edit).unwrap();
        } else {
            if step == 0 {
                let tls = section(&cold.image, b".tdata").offset;
                let live = section(&edit.image, b".tdata").offset;
                assert!(live > tls);
                // Frame search entries are checked after current bytes,
                // relocations and retired TLS have all been examined.
                let header = section(&edit.image, b".eh_frame_hdr");
                let last = header.offset + header.size - 8;
                for (at, reason) in [
                    (tls, "retired hosted TLS prefix"),
                    (live, "unrelocated byte"),
                    (last, "incorrect or unsorted search entry"),
                ] {
                    let wrong = edit.image[at as usize] ^ 1;
                    damage(&mut history, &mut edit, at, &[wrong], reason);
                }
            }
            assert_eq!(history.validate(&edit).unwrap(), replayed.validate(&edit).unwrap());
        }
        check(&edit, n, value, name);
    }
}

// Interrupt the cache marker after the writer has published its output.
// On later restarts substitute cache bytes from another generation, a
// short write, an uncommitted rename and an entirely absent cache.
#[test]
#[ignore = "requires GCC, glibc, Bald with test hooks and link_snapshot"]
fn interrupted_and_missing_commits() {
    let tmp = crate::hosted::cache_tempdir();
    let dir = tmp.path();
    compile(dir, 0, Some(ORIGINAL));
    let args = publication_args(dir, false, &["left.o", "right.o"]);
    let cold = publish(dir, &args, "startup");
    let mut history = HostedHistory::start(&cold).unwrap();
    let cache = beside_cache(dir);
    let stale = fs::read(&cache).unwrap();
    let run = client_at(&cold);
    for (step, n) in [4, 9, 14, 18, 24].into_iter().enumerate() {
        compile(dir, n, Some(ORIGINAL));
        let edit = publish(dir, &args, if step == 0 { "abort" } else { "replace-link" });
        history.validate(&edit).unwrap();
        compare(dir, &args, &edit, |path| run(path, n, true, ""));
        match step {
            0 => (),
            1 => fs::write(&cache, &stale).unwrap(),
            2 => fs::OpenOptions::new().write(true).open(&cache).unwrap().set_len(17).unwrap(),
            3 => fs::rename(&cache, cache.with_extension("tmp")).unwrap(),
            _ => fs::remove_file(&cache).unwrap(),
        }
        let recovered = publish(dir, &args, "startup");
        history.validate(&recovered).unwrap();
        compare(dir, &args, &recovered, |path| run(path, n, true, ""));
        let restart = publish(dir, &args, "null-link");
        history.validate(&restart).unwrap();
        assert!(recovered.image == restart.image);
    }
}

#[test]
#[ignore = "requires GCC, GNU ar, glibc, Bald and link_snapshot"]
fn changing_input_graph() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    compile(dir, 0, Some(ORIGINAL));
    for (file, side) in [("left", "alpha"), ("right", "beta")] {
        assert!(
            Command::new("ar")
                .current_dir(dir)
                .args(["crsD", &format!("{file}.a"), &format!("{file}.o")])
                .status()
                .unwrap()
                .success()
        );
        let built = tempfile::tempdir().unwrap();
        let provider = hosted::capture(
            built.path(),
            "gcc",
            "bfd",
            &format!(
                "#include <stdio.h>\n__attribute__((constructor)) static void init(void){{puts(\"{side}\");}}\nint {side}(int x){{return x;}}"
            ),
            &["-fPIC", "-shared", &format!("-Wl,-soname,lib{side}.so")],
        );
        validate_invocation(&provider.invocation, &provider.image).unwrap();
        fs::write(dir.join(format!("lib{side}.so")), provider.image).unwrap();
    }
    let mut args = publication_args(dir, false, &["left.o", "right.o"]);
    let cold = publish(dir, &args, "startup");
    HostedHistory::start(&cold).unwrap();
    let run = client_at(&cold);
    let start = args.iter().position(|a| a == "left.o").unwrap();
    let mut length = 2;
    for files in [
        &["right.o", "left.o"][..],
        &["left.o", "--whole-archive", "right.a", "--no-whole-archive"],
        &["--whole-archive", "right.a", "left.a", "--no-whole-archive"],
        &[
            "--whole-archive",
            "left.a",
            "right.a",
            "--no-whole-archive",
            "--no-as-needed",
            "./libalpha.so",
            "./libbeta.so",
        ],
        &["right.o", "left.o", "--no-as-needed", "./libbeta.so", "./libalpha.so"],
        &["left.o", "right.o"],
    ] {
        args.splice(start..start + length, files.iter().map(|s| s.to_string()));
        length = files.len();
        let edit = publish(dir, &args, "startup");
        let mut history = HostedHistory::start(&edit).unwrap();
        compare(dir, &args, &edit, |path| {
            if files.contains(&"./libalpha.so") {
                for side in ["libalpha.so", "libbeta.so"] {
                    if dir != path {
                        fs::copy(dir.join(side), path.join(side)).unwrap();
                    }
                }
            }
            let order = match files.last() {
                Some(&"./libbeta.so") => "beta\nalpha\n",
                Some(&"./libalpha.so") => "alpha\nbeta\n",
                _ => "",
            };
            run(path, 0, true, order);
        });
        let restart = publish(dir, &args, "null-link");
        history.validate(&restart).unwrap();
        assert!(restart.image == edit.image);
    }
}

#[test]
#[ignore = "requires GCC, GNU as, glibc, Bald and link_snapshot"]
fn exact_limits() {
    for (name, cap) in [("tls", 4096usize), ("code", 0x10_0000 - 4096), ("data", 0x4_0000)] {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        let build = |size: usize| {
            if name == "tls" {
                variant(dir, 0, size, 3, "spare");
                return;
            }
            let section = if name == "code" {
                format!(
                    ".section .rodata.str1.1,\"aMS\",@progbits,1\n.Ls: .string \"reserve\"\n.text\n.type pad,@function\npad: lea .Ls(%rip),%rax\nret\n.fill {},1,0x90",
                    size - 8
                )
            } else {
                format!(".data\n.type pad,@object\npad: .fill {size},1,1")
            };
            fs::write(
                dir.join("pad.s"),
                format!(".globl pad\n{section}\n.size pad,.-pad\n.section .note.GNU-stack,\"\",@progbits\n"),
            )
            .unwrap();
            assert!(Command::new("gcc").current_dir(dir).args(["-c", "pad.s"]).status().unwrap().success());
            // Inspection stops at one MiB, before reaching the text
            // reserve. Include the actual ELF overhead in that limit.
            if name == "code" && size >= cap {
                assert!(fs::metadata(dir.join("pad.o")).unwrap().len() <= size as u64 + 4096);
                fs::OpenOptions::new()
                    .write(true)
                    .open(dir.join("pad.o"))
                    .unwrap()
                    .set_len(size as u64 + 4096)
                    .unwrap();
            }
        };
        compile(dir, 0, Some(ORIGINAL));
        build(8);
        let args = publication_args(
            dir,
            false,
            if name == "tls" { &["left.o", "right.o"] } else { &["left.o", "right.o", "pad.o"] },
        );
        let cold = publish(dir, &args, "startup");
        let mut history = HostedHistory::start(&cold).unwrap();
        let app_dir = tempfile::tempdir().unwrap();
        fs::write(app_dir.path().join("libdemo.so"), &cold.image).unwrap();
        let body = match name {
            "data" => r#"unsigned char *p=dlsym(RTLD_DEFAULT,"pad"); return !p || p[0]!=1 || p[atoi(argv[1])-1]!=1;"#,
            "tls" => r#"int *p=dlsym(RTLD_DEFAULT,"local"); return !p || p[0]!=4 || p[atoi(argv[1])-1]!=7;"#,
            _ => r#"const char *(*p)(void)=dlsym(RTLD_DEFAULT,"pad");return !p || strcmp(p(),"reserve");"#,
        };
        let program = format!(
            r#"
#include <stdio.h>
#include <stdlib.h>
#include <dlfcn.h>
#include <string.h>
extern int answer(int);
int main(int argc, char **argv){{
    printf("%d\n",answer(2));
    {body}
}}
"#
        );
        let app = hosted::capture(app_dir.path(), "gcc", "bfd", &program, &["-fPIE", "-pie", "./libdemo.so"]);
        validate_invocation(&app.invocation, &app.image).unwrap();
        for size in [cap, cap + 1] {
            build(size);
            let mut edit = publish(dir, &args, if size == cap { "replace-link" } else { "startup" });
            if size == cap {
                match name {
                    "data" => {
                        let original = section(&cold.image, b".data");
                        let retired = original.offset + slot(&cold.image, b"pad").0 - original.addr;
                        let data = section(&edit.image, b".bald.data");
                        let live = data.offset;
                        assert_eq!(data.size, cap as u64);
                        assert_eq!(slot(&edit.image, b"pad"), (data.addr, data.size));
                        for (at, reason) in
                            [(retired, "changed retired data slot"), (live + cap as u64 - 1, "unrelocated byte")]
                        {
                            let wrong = edit.image[at as usize] ^ 1;
                            damage(&mut history, &mut edit, at, &[wrong], reason);
                        }
                    }
                    "tls" => {
                        let tls = section(&edit.image, b".tdata");
                        let got = section(&edit.image, b".got");
                        assert_eq!(tls.size, 16384);
                        assert_eq!(got.offset + got.size, tls.offset);
                        assert_eq!(section(&cold.image, b".got").size - got.size, tls.size);
                    }
                    _ => assert_eq!(section(&edit.image, b".bald.text").size, cap as u64),
                }
            }
            history.validate(&edit).unwrap();
            compare(dir, &args, &edit, |path| {
                let out = Command::new(app_dir.path().join("app"))
                    .env_clear()
                    .env("LD_LIBRARY_PATH", path)
                    .arg(size.to_string())
                    .output()
                    .unwrap();
                assert!(out.status.success(), "{out:?}");
                assert_eq!(out.stdout, if name == "tls" { b"init\n24\nfini\n" } else { b"init\n35\nfini\n" });
            });
        }
    }
}

// Same output name and arguments, different input and cache identities.
// The failed writer is deliberately run directly, so no compiler driver
// removes the public name after the kernel delivers SIGXFSZ.
#[test]
#[ignore = "requires GCC, glibc, prlimit, Bald and link_snapshot"]
fn failed_write_with_foreign_cache() {
    let a = crate::hosted::cache_tempdir();
    let b = crate::hosted::cache_tempdir();
    let dir = a.path();
    let cache = beside_cache;
    let build = |path: &Path, n| {
        compile(path, n, Some(ORIGINAL));
        let args = publication_args(path, false, &["left.o", "right.o"]);
        let cold = publish(path, &args, "startup");
        let history = HostedHistory::start(&cold).unwrap();
        (args, cold, history)
    };
    let (args, cold, mut history) = std::thread::scope(|scope| {
        let other = scope.spawn(|| build(b.path(), 14));
        let here = build(dir, 0);
        let (_, foreign, _) = other.join().unwrap();
        assert!(here.1.image != foreign.image);
        fs::create_dir_all(cache(dir).parent().unwrap()).unwrap();
        fs::copy(cache(b.path()), cache(dir)).unwrap();
        here
    });
    let run = client_at(&cold);
    compile(dir, 4, Some(ORIGINAL));
    let failed = Command::new("prlimit")
        .current_dir(dir)
        .env_clear()
        .env(EDIT_SPACING, "0")
        .envs(user_cache())
        .args(["--fsize=1024:1024", "./ld.bfd"])
        .args(&args)
        .output()
        .unwrap();
    assert_eq!(failed.status.signal(), Some(25), "{failed:?}");
    assert!(fs::read(dir.join("libdemo.so")).unwrap() == cold.image);
    run(dir, 0, true, "");
    let recovered = publish(dir, &args, "startup");
    history.validate(&recovered).unwrap();
    compare(dir, &args, &recovered, |path| run(path, 4, true, ""));
    let restart = publish(dir, &args, "null-link");
    assert!(recovered.image == restart.image);
    history.validate(&restart).unwrap();
}

/// The relink cache of `libdemo.so` in a directory marked as a cache
/// (`hosted::cache_tempdir`): beside the output, as Bald keeps it there.
fn beside_cache(dir: &Path) -> std::path::PathBuf {
    dir.join(".libdemo.so.bald-cache.d").join("libdemo.so.bald-cache")
}
