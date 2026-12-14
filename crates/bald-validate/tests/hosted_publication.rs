//! Keep one consumer binary against two independently edited input objects.
//! Observe the interrupted library before another link can repair its cache.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu", not(kani)))]
#![forbid(unsafe_code)]
mod dso;
mod hosted;
use bald_validate::{Error, HostedHistory, validate_invocation};
use bald_validate_capture::{EDIT_SPACING, Record, Replay, replay};
use dso::{damage, section, slot};
use std::fs;
use std::os::unix::process::ExitStatusExt;
use std::path::Path;
use std::process::Command;

const ORIGINAL: [&str; 2] = ["spare", "aux"];
const RENAMED: [&str; 2] = ["other", "more"];

fn compile(dir: &Path, n: usize, optional: Option<[&str; 2]>) {
    let add = "n+=counter;".repeat(n);
    let [spare, aux] = optional
        .map(|[left, right]| {
            [format!("int {left}(int n){{return n+3;}}"), format!("int {right}(int n){{return n+4;}}")]
        })
        .unwrap_or_default();
    fs::write(
        dir.join("left.c"),
        format!(
            r#"
#include <stdio.h>
volatile int counter=9;
__attribute__((noinline)) int plus(int n){{{add}return n+1+counter;}}
__attribute__((constructor)) static void open_library(void){{ puts("init"); }}
{spare}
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
extern int plus(int);
__attribute__((noinline)) int second(int n){{{add}return n+3+counter;}}
__attribute__((destructor)) static void close_library(void){{ puts("fini"); }}
int answer(int value){{ return plus(value)+second(value)+counter; }}
{aux}
"#
        ),
    )
    .unwrap();
    assert!(
        Command::new("gcc")
            .current_dir(dir)
            .args([
                "-O2",
                "-fno-reorder-functions",
                "-ffunction-sections",
                "-fPIC",
                "-fsemantic-interposition",
                "-c",
                "left.c",
                "right.c"
            ])
            .status()
            .unwrap()
            .success()
    );
}

fn publisher(dir: &Path, versions: bool) -> impl Fn(&str) -> Replay + '_ {
    // Obtain the host's CRT paths and library search order once. Run the
    // linker directly so GCC cannot unlink the output after SIGABRT.
    let mut gcc = hosted::compiler(dir, "gcc", "bfd");
    fs::write(dir.join("shim/ld.bfd"), "#!/bin/sh\nprintf '%s\\0' \"$@\" >arguments\n").unwrap();
    if versions {
        fs::write(dir.join("exports.map"), "DEMO_1 { global: plus; counter; }; DEMO_2 { global: second; answer; };")
            .unwrap();
        gcc.arg("-Wl,--version-script=exports.map");
    }
    assert!(
        gcc.args([
            "-B",
            "shim/",
            "-fno-use-linker-plugin",
            "-fuse-ld=bfd",
            "-shared",
            "-Wl,-soname,libdemo.so,--incremental,--no-fork,--stats,--eh-frame-hdr,--build-id=0x1234abcd",
            "-o",
            "libdemo.so",
            "left.o",
            "right.o"
        ])
        .status()
        .unwrap()
        .success()
    );
    let args = fs::read_to_string(dir.join("arguments")).unwrap();
    let driver = dir.join("ld.bfd");
    move |route| {
        let record = Record {
            cwd: dir.into(),
            argv: args.split_terminator('\0').map(String::from).collect(),
            environment: [(EDIT_SPACING.into(), "0".into())].into(),
        };
        let mut cmd = Command::new(&driver);
        cmd.current_dir(dir).args(&record.argv).env_clear().envs(&record.environment);
        let prepared = record.prepare(&driver).unwrap();
        if route == "abort" {
            cmd.env("BALD_INTERNAL_TEST_COMMIT_CRASH", "1");
        }
        let result = cmd.output().unwrap();
        let log = String::from_utf8_lossy(&result.stderr);
        if route == "abort" {
            assert_eq!(result.status.signal(), Some(6), "{log}");
        } else {
            assert!(result.status.success() && log.contains(&format!("{route}:")), "{log}");
        }
        let bundle = dir.join("frozen");
        let pin = prepared.seal(&bundle).unwrap();
        let saved = replay(&bundle, &pin).unwrap();
        fs::remove_dir_all(bundle).unwrap();
        assert_eq!(saved.image, fs::read(dir.join("libdemo.so")).unwrap());
        saved
    }
}

fn client<'a>(dir: &'a Path, cold: &Replay) -> impl Fn(usize, bool) + 'a {
    let tmp = tempfile::tempdir().unwrap();
    fs::write(tmp.path().join("libdemo.so"), &cold.image).unwrap();
    let main = r#"
#include <dlfcn.h>
#include <stdio.h>
extern int answer(int), plus(int);
int main(void) {
    int (*spare)(int) = dlsym(RTLD_DEFAULT, "spare");
    int (*aux)(int) = dlsym(RTLD_DEFAULT, "aux");
    printf("%d %d %d %d\n", answer(34), plus(7), spare ? spare(6) : -1, aux ? aux(4) : -1);
}
"#;
    let app = hosted::capture(tmp.path(), "gcc", "bfd", main, &["-fPIE", "-pie", "./libdemo.so"]);
    validate_invocation(&app.invocation, &app.image).unwrap();
    move |n, optional| {
        let result = Command::new(tmp.path().join("app")).env_clear().env("LD_LIBRARY_PATH", dir).output().unwrap();
        assert!(result.status.success(), "{result:?}");
        let expected =
            format!("init\n{} {} {}\nfini\n", 99 + 18 * n, 17 + 9 * n, if optional { "9 8" } else { "-1 -1" });
        assert_eq!(result.stdout, expected.as_bytes());
    }
}

// A fresh consumer takes direct references to both optional symbols.
// Verify the exact dependency bytes before testing them in the loader.
fn rebuild(dir: &Path, provider: &Replay, [left, right]: [&str; 2]) {
    let tmp = tempfile::tempdir().unwrap();
    fs::write(tmp.path().join("libdemo.so"), &provider.image).unwrap();
    let source = format!(
        r#"
#include <stdio.h>
extern int {left}(int), {right}(int), answer(int), plus(int);
int main(void) {{ printf("%d %d %d %d\n", answer(34), plus(7), {left}(6), {right}(4)); }}
"#
    );
    let app = hosted::capture(tmp.path(), "gcc", "bfd", &source, &["-fPIE", "-pie", "./libdemo.so"]);
    let selected = bald_validate_invocation::select_dynamic(&app.invocation).unwrap();
    assert!(selected.dsos.iter().any(|d| d.bytes.as_ref() == provider.image.as_slice()));
    validate_invocation(&app.invocation, &app.image).unwrap();
    let result = Command::new(tmp.path().join("app")).env_clear().env("LD_LIBRARY_PATH", dir).output().unwrap();
    assert!(result.status.success(), "{result:?}");
    assert_eq!(result.stdout, b"init\n351 143 9 8\nfini\n");
}

enum Scenario {
    Interrupted,
    Versioned,
    Renamed,
}

fn exercise(scenario: Scenario) {
    let versions = matches!(scenario, Scenario::Versioned);
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    compile(dir, 0, Some(ORIGINAL));
    let publish = publisher(dir, versions);
    let mut cold = publish("startup");
    if versions {
        let script = cold.invocation.version_script.as_mut().unwrap();
        let original = script.1.clone();
        // Both scripts are well formed and use the same version nodes.
        script.1 =
            std::sync::Arc::from(b"DEMO_1 { global: answer; counter; }; DEMO_2 { global: second; plus; };".as_slice());
        assert!(
            matches!(HostedHistory::start(&cold),Err(Error::Contradiction(s)) if s.contains("wrong shared export"))
        );
        cold.invocation.version_script.as_mut().unwrap().1 = original;
    }
    let mut history = HostedHistory::start(&cold).unwrap();
    let run = client(dir, &cold);
    run(0, true);
    let text = section(&cold.image, b".text");
    for n in [4, 14] {
        compile(dir, n, Some(ORIGINAL));
        let mut edit = publish("replace-link");
        for (name, other) in [(b"plus".as_slice(), b"second".as_slice()), (b"second", b"plus")] {
            let entry = slot(&cold.image, name).0;
            let wrong = slot(&edit.image, other).0;
            let rel = i32::try_from(wrong - (entry + 5)).unwrap();
            damage(
                &mut history,
                &mut edit,
                text.offset + entry - text.addr + 1,
                &rel.to_le_bytes(),
                "invalid forwarding jump",
            );
        }
        if versions {
            check_versions(&mut history, &mut edit);
        }
        history.validate(&edit).unwrap();
        run(n, true);
    }
    let renamed = matches!(scenario,Scenario::Renamed).then(|| {
        compile(dir, 14, Some(RENAMED));
        let mut renamed = publish("replace-link");
        // Different definition sets cannot identify these objects without
        // two distinct, stable paths in the checked captures.
        let i=renamed.invocation.inputs.iter().position(|f| f.path.ends_with("left.o")).unwrap();
        let path=std::mem::replace(&mut renamed.invocation.inputs[i].path,dir.join("unknown.o"));
        assert!(matches!(history.validate(&renamed),Err(Error::Unsupported(s)) if s.contains("changed object definition set")));
        renamed.invocation.inputs[i].path=path;
        history.validate(&renamed).unwrap();
        run(14, false);
        rebuild(dir, &renamed, RENAMED);
        renamed
    });
    compile(dir, 14, None);
    let mut removed = publish(match scenario {
        Scenario::Interrupted => "abort",
        Scenario::Versioned => "startup",
        Scenario::Renamed => "replace-link",
    });
    let old = section(&cold.image, b".dynsym");
    let new = section(&removed.image, b".dynsym");
    assert_eq!(old.size, new.size + 48);
    if !versions {
        assert_ne!(old.offset, new.offset);
        damage(&mut history, &mut removed, old.offset + 24, &[old.data[24] ^ 1], "retired dynamic tables");
    }
    if let Some(prior) = renamed {
        for table in [b".dynsym".as_slice(), b".gnu.hash", b".gnu.version"] {
            let before = section(&prior.image, table);
            let after = section(&removed.image, table);
            assert_eq!(before.offset, after.offset);
            assert!(before.size > after.size);
            let at = after.offset + after.size;
            let wrong = removed.image[at as usize] ^ 1;
            damage(&mut history, &mut removed, at, &[wrong], "retired loader rows changed");
        }
    }
    history.validate(&removed).unwrap();
    run(14, false);
    if matches!(scenario, Scenario::Interrupted) {
        let recovered = publish("startup");
        history.validate(&recovered).unwrap();
        run(14, false);
        let restart = publish("null-link");
        assert_eq!(restart.image, recovered.image);
        history.validate(&restart).unwrap();
    }
    compile(dir, 14, Some(ORIGINAL));
    let restored = publish(if versions { "startup" } else { "replace-link" });
    history.validate(&restored).unwrap();
    rebuild(dir, &restored, ORIGINAL);
    run(14, true);
    let restart = publish("null-link");
    assert_eq!(restored.image, restart.image);
    history.validate(&restart).unwrap();
    run(14, true);
}

#[test]
#[ignore = "requires GCC, glibc, Bald with test hooks and link_snapshot"]
fn interrupted_table_move_with_two_changed_objects() {
    exercise(Scenario::Interrupted);
}

#[test]
#[ignore = "requires GCC, glibc, Bald and link_snapshot"]
fn versioned_shared_exports_and_imports() {
    exercise(Scenario::Versioned);
}

#[test]
#[ignore = "requires GCC, glibc, Bald and link_snapshot"]
fn renamed_exports_and_retired_loader_rows() {
    exercise(Scenario::Renamed);
}

fn check_versions(history: &mut HostedHistory, edit: &mut Replay) {
    let rows = section(&edit.image, b".dynsym");
    let names = section(&edit.image, b".dynstr").data;
    let row = |name: &[u8]| {
        rows.data
            .as_chunks::<24>()
            .0
            .iter()
            .position(|r| {
                let at = u32::from_le_bytes(r[..4].try_into().unwrap()) as usize;
                names[at..].starts_with(name)
            })
            .unwrap() as u64
    };
    let table = section(&edit.image, b".gnu.version").offset;
    let defs = section(&edit.image, b".gnu.version_d").offset;
    let plus = table + 2 * row(b"plus\0");
    let answer = table + 2 * row(b"answer\0");
    let puts = table + 2 * row(b"puts\0");
    let marker = rows.offset + 24 * row(b"DEMO_1\0");
    for (site, index, reason) in [
        (plus, 3u16, "wrong shared export"),
        (answer, 0x8003, "wrong shared export"),
        (puts, 2, "unknown client version index"),
        (marker + 6, 1, "wrong GNU version symbol"),
        (defs + 28 + 8, 0, "wrong version definition"),
    ] {
        damage(history, edit, site, &index.to_le_bytes(), reason);
    }
    let script = edit.invocation.version_script.take();
    assert!(matches!(history.validate(edit), Err(Error::Unsupported(_))));
    edit.invocation.version_script = script;
}
