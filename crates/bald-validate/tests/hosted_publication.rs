//! Keep one consumer binary against two independently edited input objects.
//! Observe the interrupted library before another link can repair its cache.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu", not(kani)))]
#![forbid(unsafe_code)]
mod dso;
mod edits;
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
            [
                format!("int {left}(int n){{return n+3;}}"),
                if right.is_empty() { String::new() } else { format!("int {right}(int n){{return n+4;}}") },
            ]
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
    compile_sources(dir);
}

fn compile_sources(dir: &Path) {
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
    link_command(dir, versions, &["left.o", "right.o"])
}

fn link_command<'a>(dir: &'a Path, versions: bool, files: &[&str]) -> impl Fn(&str) -> Replay + 'a {
    let args = publication_args(dir, versions, files);
    move |route| publish(dir, &args, route)
}

fn publication_args(dir: &Path, versions: bool, files: &[&str]) -> Vec<String> {
    driver_args(dir, "gcc", versions, files)
}

fn driver_args(dir: &Path, cc: &str, versions: bool, files: &[&str]) -> Vec<String> {
    // Obtain the host's CRT paths and library search order once. Run the
    // linker directly so GCC cannot unlink the output after SIGABRT.
    let mut gcc = hosted::compiler(dir, cc, "bfd");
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
        ])
        .args(files)
        .status()
        .unwrap()
        .success()
    );
    fs::read_to_string(dir.join("arguments")).unwrap().split_terminator('\0').map(String::from).collect()
}

fn publish(dir: &Path, args: &[String], route: &str) -> Replay {
    let driver = dir.join("ld.bfd");
    let record =
        Record { cwd: dir.into(), argv: args.to_vec(), environment: [(EDIT_SPACING.into(), "0".into())].into() };
    let mut cmd = Command::new(&driver);
    cmd.current_dir(dir).args(&record.argv).env_clear().envs(&record.environment).envs(user_cache());
    let prepared = record.prepare(&driver).unwrap();
    if route == "abort" {
        cmd.env("BALD_INTERNAL_TEST_COMMIT_CRASH", "1");
    }
    let result = cmd.output().unwrap();
    let log = String::from_utf8_lossy(&result.stderr);
    if route == "abort" {
        assert_eq!(result.status.signal(), Some(6), "{log}");
    } else {
        assert!(
            result.status.success() && route.split('|').any(|r| log.contains(&format!("{r}:"))),
            "expected {route}, got {log}"
        );
    }
    let bundle = dir.join("frozen");
    if bundle.exists() {
        fs::remove_dir_all(&bundle).unwrap();
    }
    let pin = prepared.seal(&bundle).unwrap();
    fs::write(dir.join("pin"), &pin).unwrap();
    let saved = replay(&bundle, &pin).unwrap();
    let out = args.iter().position(|a| a == "-o").unwrap();
    assert_eq!(saved.image, fs::read(dir.join(&args[out + 1])).unwrap());
    saved
}

/// What locates the user's cache directory, which holds the default relink
/// cache of an output outside a build tool's cache directory.
fn user_cache() -> impl Iterator<Item = (std::ffi::OsString, std::ffi::OsString)> {
    std::env::vars_os()
        .filter(|(name, _)| name == "HOME" || name == "XDG_CACHE_HOME" || name == "BALD_INTERNAL_USER_CACHE")
}

const CLIENT: &str = r#"
#include <dlfcn.h>
#include <stdio.h>
extern int answer(int), plus(int);
int main(void) {
    int (*spare)(int) = dlsym(RTLD_DEFAULT, "spare");
    int (*aux)(int) = dlsym(RTLD_DEFAULT, "aux");
    printf("%d %d %d %d\n", answer(34), plus(7), spare ? spare(6) : -1, aux ? aux(4) : -1);
}
"#;

fn client<'a>(dir: &'a Path, cold: &Replay) -> impl Fn(usize, bool) + 'a {
    let run = client_at(cold);
    move |n, optional| run(dir, n, optional, "")
}

fn client_at(cold: &Replay) -> impl Fn(&Path, usize, bool, &str) + use<> {
    let tmp = tempfile::tempdir().unwrap();
    fs::write(tmp.path().join("libdemo.so"), &cold.image).unwrap();
    let app = hosted::capture(tmp.path(), "gcc", "bfd", CLIENT, &["-fPIE", "-pie", "./libdemo.so"]);
    validate_invocation(&app.invocation, &app.image).unwrap();
    move |dir, n, optional, prefix| {
        let result = Command::new(tmp.path().join("app")).env_clear().env("LD_LIBRARY_PATH", dir).output().unwrap();
        assert!(result.status.success(), "{result:?}");
        let expected =
            format!("{prefix}init\n{} {} {}\nfini\n", 99 + 18 * n, 17 + 9 * n, if optional { "9 8" } else { "-1 -1" });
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

// Damage only the rel32 field. IBT forwarding stubs start with ENDBR64,
// and the displacement is relative to the end of the following jmp.
fn redirect(image: &[u8], entry: u64, target: u64) -> (u64, [u8; 4]) {
    let elf = bald_validate_elf::parse_pie(image).unwrap();
    let text = elf.sections.iter().find(|s| s.name == b".text").unwrap();
    let prefix = if bald_validate_elf::properties::ibt(&elf).unwrap() { 4 } else { 0 };
    let jump = entry + prefix;
    let at = text.offset + jump - text.addr;
    assert_eq!(image[at as usize], 0xe9);
    let displacement = i32::try_from(i128::from(target) - i128::from(jump + 5)).unwrap();
    (at + 1, displacement.to_le_bytes())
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
    for n in [4, 14] {
        compile(dir, n, Some(ORIGINAL));
        let mut edit = publish("replace-link");
        for (name, other) in [(b"plus".as_slice(), b"second".as_slice()), (b"second", b"plus")] {
            let entry = slot(&cold.image, name).0;
            let wrong = slot(&edit.image, other).0;
            let (at, rel) = redirect(&edit.image, entry, wrong);
            damage(&mut history, &mut edit, at, &rel, "invalid forwarding jump");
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

fn archive(dir: &Path, thin: bool) {
    for input in ["left", "right"] {
        fs::create_dir_all(dir.join(input)).unwrap();
        fs::copy(dir.join(format!("{input}.o")), dir.join(input).join("part.o")).unwrap();
    }
    let archive = dir.join("pair.a");
    if archive.exists() {
        fs::remove_file(archive).unwrap();
    }
    assert!(
        Command::new("ar")
            .current_dir(dir)
            .args([if thin { "crsDT" } else { "crsD" }, "pair.a", "left/part.o", "right/part.o"])
            .status()
            .unwrap()
            .success()
    );
}

#[test]
#[ignore = "requires GCC, GNU ar, glibc, Bald and link_snapshot"]
fn same_named_archive_members_move_before_renaming_and_removal() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    compile(dir, 0, Some(ORIGINAL));
    archive(dir, false);
    let publish = link_command(dir, false, &["-Wl,--whole-archive", "pair.a", "-Wl,--no-whole-archive"]);
    let cold = publish("startup");
    let mut history = HostedHistory::start(&cold).unwrap();
    let run = client(dir, &cold);
    run(0, true);
    for (n, names) in [(4, Some(ORIGINAL)), (14, Some(ORIGINAL)), (14, Some(RENAMED)), (14, None)] {
        compile(dir, n, names);
        archive(dir, false);
        let mut edit = publish("replace-link");
        if names == Some(RENAMED) {
            // Rebuild the index too, so this is a valid archive with the
            // same two names and reversed physical owners.
            assert!(
                Command::new("ar")
                    .current_dir(dir)
                    .args(["crsD", "reversed.a", "right/part.o", "left/part.o"])
                    .status()
                    .unwrap()
                    .success()
            );
            let pos = edit.invocation.inputs.iter().position(|f| f.path.ends_with("pair.a")).unwrap();
            let reversed = fs::read(dir.join("reversed.a")).unwrap();
            let actual = std::mem::replace(&mut edit.invocation.inputs[pos].bytes, reversed.into());
            assert!(
                matches!(history.validate(&edit),Err(Error::Unsupported(s)) if s.contains("changed object definition set"))
            );
            edit.invocation.inputs[pos].bytes = actual;
            let entry = slot(&cold.image, b"plus").0;
            let target = slot(&edit.image, b"second").0;
            let (at, rel) = redirect(&edit.image, entry, target);
            damage(&mut history, &mut edit, at, &rel, "invalid forwarding jump");
        }
        history.validate(&edit).unwrap();
        run(n, names == Some(ORIGINAL));
        if names == Some(RENAMED) {
            rebuild(dir, &edit, RENAMED);
        }
    }
    history.validate(&publish("null-link")).unwrap();
}

#[test]
#[ignore = "requires GCC, glibc, Bald with test hooks and link_snapshot"]
fn interrupted_resizes_keep_exact_retired_rows() {
    for crash in 0..3 {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        compile(dir, 0, Some(ORIGINAL));
        let publish = publisher(dir, false);
        let cold = publish("startup");
        let mut history = HostedHistory::start(&cold).unwrap();
        let run = client(dir, &cold);
        compile(dir, 14, Some(RENAMED));
        let moved = publish("replace-link");
        history.validate(&moved).unwrap();
        run(14, false);
        let first = section(&moved.image, b".dynsym");
        let mut previous = moved.image.clone();
        for (step, names) in [None, Some(["other", ""]), None].into_iter().enumerate().take(crash + 1) {
            compile(dir, 14, names);
            let mut edit = publish(if step == crash { "abort" } else { "replace-link" });
            let symbols = section(&edit.image, b".dynsym");
            assert_eq!(symbols.offset, first.offset);
            assert_eq!(symbols.size + if step == 1 { 24 } else { 48 }, first.size);
            let retired = symbols.offset + symbols.size;
            let size = symbols.size as usize;
            assert_eq!(edit.image[retired as usize], previous[retired as usize]);
            let wrong = edit.image[retired as usize] ^ 1;
            damage(&mut history, &mut edit, retired, &[wrong], "retired loader rows changed");
            if step == 2 {
                let old = &first.data[size..size + 24];
                damage(&mut history, &mut edit, retired, old, "retired loader rows changed");
            }
            history.validate(&edit).unwrap();
            run(14, false);
            previous = edit.image;
        }
        let recovered = publish("startup");
        history.validate(&recovered).unwrap();
        run(14, false);
        let restart = publish("null-link");
        assert_eq!(restart.image, recovered.image);
        history.validate(&restart).unwrap();
    }
}

// The lazy occurrence shares backing storage with the forced one.
// Only archive selection knows which occurrence supplied the two objects.
#[test]
#[ignore = "requires GCC, GNU ar, glibc, Bald and link_snapshot"]
fn repeated_archive_occurrences_and_duplicate_member_names() {
    for lazy_first in [false, true] {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        compile(dir, 0, Some(ORIGINAL));
        archive(dir, false);
        let mut files = vec!["-Wl,--whole-archive", "pair.a", "-Wl,--no-whole-archive"];
        files.insert(if lazy_first { 0 } else { 3 }, "pair.a");
        let publish = link_command(dir, false, &files);
        let cold = publish("startup");
        HostedHistory::start(&cold).unwrap();
        let selected = bald_validate_invocation::select_dynamic(&cold.invocation).unwrap();
        let positions: Vec<_> = cold
            .invocation
            .inputs
            .iter()
            .enumerate()
            .filter_map(|(i, f)| f.path.ends_with("pair.a").then_some(i))
            .collect();
        assert_eq!(positions.len(), 2);
        let owners: Vec<_> = selected.owners.iter().filter(|o| o.path.ends_with("pair.a")).collect();
        assert_eq!(owners.len(), 2);
        for (ordinal, owner) in owners.iter().enumerate() {
            assert_eq!(owner.position, positions[usize::from(lazy_first)]);
            assert_eq!(owner.member, Some((ordinal, b"part.o".to_vec(), false)));
        }
    }
}

#[test]
#[ignore = "requires GCC, glibc, Bald and link_snapshot"]
fn version_script_only_upgrade_leaves_the_original_client_proof_intact() {
    use bald_validate_provider::upgrade::functions;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    compile(dir, 0, Some(ORIGINAL));
    let publish = publisher(dir, true);
    let cold = publish("startup");
    let mut history = HostedHistory::start(&cold).unwrap();
    let build = |dir: &Path, provider: &Replay| {
        fs::write(dir.join("libdemo.so"), &provider.image).unwrap();
        let source = "extern int answer(int),plus(int); int main(void){return answer(34)!=99 || plus(7)!=17;}";
        let app = hosted::capture(dir, "gcc", "bfd", source, &["-fPIE", "-pie", "./libdemo.so"]);
        validate_invocation(&app.invocation, &app.image).unwrap();
        app
    };
    let run = |path: &Path| {
        Command::new(path.join("app")).env_clear().env("LD_LIBRARY_PATH", dir).env("LD_BIND_NOW", "1").output().unwrap()
    };
    let original = tempfile::tempdir().unwrap();
    let old = build(original.path(), &cold);
    assert!(run(original.path()).status.success());
    let requirements = functions(&old.image, &cold.image).unwrap();
    assert_eq!(requirements.len(), 2);
    assert!(requirements.iter().all(|r| r.definition.is_some()));
    let map = dir.join("exports.map");
    let saved = fs::read(&map).unwrap();
    for script in [
        "DEMO_3 { global: plus; counter; }; DEMO_2 { global: second; answer; };",
        "DEMO_1 { global: counter; }; DEMO_2 { global: second; answer; plus; };",
    ] {
        fs::write(&map, script).unwrap();
        let next = publish("startup");
        assert_eq!(cold.invocation.inputs, next.invocation.inputs);
        assert!(matches!(history.validate(&next), Err(Error::Unsupported(_))));
        HostedHistory::start(&next).unwrap();
        let requirements = functions(&old.image, &next.image).unwrap();
        let missing: Vec<_> = requirements.iter().filter(|r| r.definition.is_none()).collect();
        assert_eq!(missing.len(), 1);
        assert_eq!(missing[0].name, b"plus");
        assert_eq!(missing[0].version, b"DEMO_1");
        let failed = run(original.path());
        assert!(!failed.status.success());
        assert!(String::from_utf8_lossy(&failed.stderr).contains("DEMO_1"), "{failed:?}");
        let rebuilt = tempfile::tempdir().unwrap();
        let new = build(rebuilt.path(), &next);
        let bindings = functions(&new.image, &next.image).unwrap();
        assert_eq!(bindings.len(), 2);
        assert!(bindings.iter().all(|r| r.definition.is_some()));
        assert!(run(rebuilt.path()).status.success());
    }
    // A rollback makes the frozen client usable again.
    fs::write(map, saved).unwrap();
    let restored = publish("startup");
    HostedHistory::start(&restored).unwrap();
    validate_invocation(&old.invocation, &old.image).unwrap();
    assert!(run(original.path()).status.success());
}

#[test]
#[ignore = "requires GCC, GNU ar, glibc, Bald and link_snapshot"]
fn thin_member_edits_survive_removing_the_input_tree() {
    let moved = tempfile::tempdir().unwrap();
    let bundle = moved.path().join("saved");
    let (cold, pin) = {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        compile(dir, 0, Some(ORIGINAL));
        archive(dir, true);
        let publish = link_command(dir, false, &["-Wl,--whole-archive", "pair.a", "-Wl,--no-whole-archive"]);
        let cold = publish("startup");
        let index = fs::read(dir.join("pair.a")).unwrap();
        for (file, old, new) in [("left.c", "counter=9", "counter=8"), ("right.c", "n+3+counter", "n+4+counter")] {
            let path = dir.join(file);
            let source = fs::read_to_string(&path).unwrap();
            fs::write(&path, source.replace(old, new)).unwrap();
        }
        compile_sources(dir);
        for file in ["left", "right"] {
            fs::copy(dir.join(format!("{file}.o")), dir.join(file).join("part.o")).unwrap();
        }
        let patched = publish("patch-link");
        assert_eq!(fs::read(dir.join("pair.a")).unwrap(), index);
        assert_ne!(patched.image, cold.image);
        fs::rename(dir.join("frozen"), &bundle).unwrap();
        (cold, fs::read_to_string(dir.join("pin")).unwrap())
    };
    assert!(!cold.invocation.cwd.exists());
    let mut history = HostedHistory::start(&cold).unwrap();
    let mut edit = replay(&bundle, &pin).unwrap();
    let pos = edit.invocation.inputs.iter().position(|i| i.path.ends_with("pair.a")).unwrap();
    for i in 0..2 {
        let old = &cold.invocation.inputs[pos].thin[i];
        let current = std::mem::replace(&mut edit.invocation.inputs[pos].thin[i], old.clone());
        assert_ne!(old, &current);
        let err = history.validate(&edit).unwrap_err();
        assert!(matches!(&err, Error::Contradiction(s) if s.contains("unrelocated byte")), "{err}");
        edit.invocation.inputs[pos].thin[i] = current;
    }
    history.validate(&edit).unwrap();
}

// Bind the order and roles of all snapshots to a separate history pin.
// The checker never runs a captured program or trusts an ordinal from a link.
#[test]
#[ignore = "requires GCC, GNU ar, glibc, Bald with test hooks and link_snapshot"]
fn archive_upgrade_with_an_interrupted_move_and_abi_rollback() {
    use bald_validate_application::{self as application, Event, Kind};
    use bald_validate_provider::upgrade::functions;
    let saved = tempfile::tempdir().unwrap();
    let mut events = Vec::new();
    let hold = |dir: &Path, name: &str, kind: Kind| {
        let pin = fs::read_to_string(dir.join("pin")).unwrap();
        fs::rename(dir.join("frozen"), saved.path().join(name)).unwrap();
        Event { name: name.to_owned(), pin: pin.trim().to_owned(), kind }
    };
    let build = |events: &mut Vec<Event>, dir: &Path, name: &str, provider: &Replay| {
        fs::write(dir.join("libdemo.so"), &provider.image).unwrap();
        let app = hosted::capture(dir, "gcc", "bfd", CLIENT, &["-fPIE", "-pie", "./libdemo.so"]);
        validate_invocation(&app.invocation, &app.image).unwrap();
        let inputs = bald_validate_invocation::select_dynamic(&app.invocation).unwrap();
        assert!(inputs.dsos.iter().any(|file| file.bytes.as_ref() == provider.image));
        events.push(hold(dir, name, Kind::Client));
        app
    };
    let work = tempfile::tempdir().unwrap();
    let dir = work.path();
    let before = tempfile::tempdir().unwrap();
    let after = tempfile::tempdir().unwrap();
    {
        compile(dir, 0, Some(ORIGINAL));
        archive(dir, false);
        let link = link_command(dir, true, &["-Wl,--whole-archive", "pair.a", "-Wl,--no-whole-archive"]);
        let publish = |events: &mut Vec<Event>, name: &str, route: &str| {
            let saved = link(route);
            let kind = match route {
                "startup" => Kind::Reset,
                "null-link" => Kind::Unchanged,
                "abort" | "replace-link" => Kind::Moved,
                _ => panic!("unexpected route"),
            };
            events.push(hold(dir, name, kind));
            saved
        };
        let run = |app: &Path, expected: Option<&[u8]>| {
            let result = Command::new(app.join("app"))
                .env_clear()
                .env("LD_LIBRARY_PATH", dir)
                .env("LD_BIND_NOW", "1")
                .output()
                .unwrap();
            if let Some(text) = expected {
                assert!(result.status.success(), "{result:?}");
                assert_eq!(result.stdout, text);
            } else {
                assert!(!result.status.success());
                assert!(String::from_utf8_lossy(&result.stderr).contains("DEMO_"), "{result:?}");
            }
        };
        let cold = publish(&mut events, "cold", "startup");
        let mut history = HostedHistory::start(&cold).unwrap();
        let old = build(&mut events, before.path(), "original", &cold);
        run(before.path(), Some(b"init\n99 17 9 8\nfini\n"));
        for (n, name, route, expected) in [
            (4, "move", "replace-link", b"init\n171 53 9 8\nfini\n".as_slice()),
            (14, "interrupted", "abort", b"init\n351 143 9 8\nfini\n"),
        ] {
            compile(dir, n, Some(ORIGINAL));
            archive(dir, false);
            let next = publish(&mut events, name, route);
            assert!(section(&next.image, b".bald.text").size > 0);
            history.validate(&next).unwrap();
            assert!(functions(&old.image, &next.image).unwrap().iter().all(|r| r.definition.is_some()));
            run(before.path(), Some(expected));
        }
        let recovered = publish(&mut events, "recovered", "startup");
        history.validate(&recovered).unwrap();
        run(before.path(), Some(b"init\n351 143 9 8\nfini\n"));
        let restarted = publish(&mut events, "restart", "null-link");
        assert_eq!(recovered.image, restarted.image);
        history.validate(&restarted).unwrap();
        compile(dir, 14, Some(RENAMED));
        archive(dir, false);
        let renamed = publish(&mut events, "renamed", "startup");
        history.validate(&renamed).unwrap();
        run(before.path(), Some(b"init\n351 143 -1 -1\nfini\n"));
        let map = dir.join("exports.map");
        let original = fs::read_to_string(&map).unwrap();
        fs::write(&map, original.replace("DEMO_1", "DEMO_3")).unwrap();
        let broken = publish(&mut events, "new-abi", "startup");
        HostedHistory::start(&broken).unwrap();
        run(before.path(), None);
        build(&mut events, after.path(), "rebuilt", &broken);
        run(after.path(), Some(b"init\n351 143 -1 -1\nfini\n"));
        fs::write(&map, original).unwrap();
        let restored = publish(&mut events, "rollback", "startup");
        HostedHistory::start(&restored).unwrap();
        run(before.path(), Some(b"init\n351 143 -1 -1\nfini\n"));
        run(after.path(), None);
    }
    let root = saved.path();
    let path = root.join("history.json");
    let pin = application::seal(&path, events.clone()).unwrap();
    drop((work, before, after));
    // Even if a reset follows the absent step, the prefix must check.
    fs::rename(root.join("interrupted"), root.join("absent")).unwrap();
    let err = application::replay(&path, &pin).unwrap_err();
    assert!(err.contains("interrupted: missing capture"), "{err}");
    fs::rename(root.join("absent"), root.join("interrupted")).unwrap();
    // Moving the original client to the next, ABI-compatible publication
    // changes its claimed provider. Even a newly pinned plan must fail.
    let bad = |file: &str, events: Vec<Event>| {
        let path = root.join(file);
        let pin = application::seal(&path, events).unwrap();
        application::replay(&path, &pin).unwrap_err()
    };
    let mut wrong = events.clone();
    wrong.swap(1, 2);
    let err = bad("client.json", wrong);
    assert!(err.contains("original: did not link against move"), "{err}");
    let mut wrong = events.clone();
    wrong[2].kind = Kind::Reset;
    let err = bad("reset.json", wrong);
    assert!(err.contains("move: unsupported") && err.contains("initial"), "{err}");
    // Recompute BOTH pins after damaging the interrupted image. The
    // semantic contradiction must abort before the subsequent full reset.
    let changed = root.join("interrupted/manifest.json");
    let original = fs::read(&changed).unwrap();
    let mut manifest: serde_json::Value = serde_json::from_slice(&original).unwrap();
    let image = |name: &str, index: usize| replay(&root.join(name), &events[index].pin).unwrap().image;
    let cold = image("cold", 0);
    let mut bad_image = image("interrupted", 3);
    let from = slot(&cold, b"plus").0;
    let to = slot(&bad_image, b"second").0;
    let (at, rel) = redirect(&bad_image, from, to);
    bad_image[at as usize..at as usize + 4].copy_from_slice(&rel);
    let hash = bald_validate_capture::digest(&bad_image);
    fs::write(root.join("interrupted").join(&hash), bad_image).unwrap();
    manifest["output_sha256"] = hash.into();
    let bytes = serde_json::to_vec(&manifest).unwrap();
    fs::write(&changed, &bytes).unwrap();
    events[3].pin = bald_validate_capture::digest(&bytes);
    let err = bad("wrong.json", events);
    assert!(err.contains("interrupted: contradiction") && err.contains("invalid forwarding jump"), "{err}");
    fs::write(changed, original).unwrap();

    let rows = application::replay(&path, &pin).unwrap();
    assert_eq!(rows.len(), 16);
    for row in rows {
        assert_eq!(row.required, 2);
        let compatible = (row.publication == "new-abi") == (row.client == "rebuilt");
        assert_eq!(row.missing == 0, compatible, "{row:?}");
    }
}

#[test]
#[ignore = "requires GCC, GNU ar, glibc, Bald and link_snapshot"]
fn mixed_archive_shrink_and_removal_with_address_taken_client() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let prepare = |n: usize, remove: bool| {
        let add = "n+=counter;".repeat(n);
        fs::write(
            dir.join("left.c"),
            format!(
                r#"
#include <stdio.h>
__attribute__((constructor)) static void init(void){{puts("init");}}
volatile int counter=9;
int plus(int n){{{add}return n+1+counter;}}
"#
            ),
        )
        .unwrap();
        let second = if remove { String::new() } else { format!("int second(int n){{{add}return n+3+counter;}}") };
        fs::write(
            dir.join("right.c"),
            format!(
                r#"
#include <stdio.h>
__attribute__((destructor)) static void fini(void){{puts("fini");}}
extern volatile int counter;
extern int plus(int);
int answer(int value){{return plus(value)+counter;}}
{second}
"#
            ),
        )
        .unwrap();
        compile_sources(dir);
        archive(dir, false);
    };
    prepare(0, false);
    let publish = link_command(dir, false, &["-Wl,--whole-archive", "pair.a", "-Wl,--no-whole-archive"]);
    let cold = publish("startup");
    let mut history = HostedHistory::start(&cold).unwrap();
    let client = tempfile::tempdir().unwrap();
    fs::write(client.path().join("libdemo.so"), &cold.image).unwrap();
    let source = r#"
#include <dlfcn.h>
#include <stdio.h>
extern int answer(int), plus(int);
int (*volatile saved)(int)=plus;
int main(void) {
    int (*optional)(int)=dlsym(RTLD_DEFAULT,"second");
    printf("%d %d %d\n",answer(34),saved(7),optional?optional(4):0);
    return saved!=dlsym(RTLD_DEFAULT,"plus");
}
"#;
    let app = hosted::capture(
        client.path(),
        "gcc",
        "bfd",
        source,
        &["-fPIE", "-pie", "-Wl,--build-id=0x1234abcd", "./libdemo.so"],
    );
    validate_invocation(&app.invocation, &app.image).unwrap();
    // Retarget the saved client pointer to another valid function.
    let saved = slot(&app.image, b"saved").0;
    let relas = section(&app.image, b".rela.dyn");
    let index = relas.data.as_chunks::<24>().0.iter().position(|r| r[0..8] == saved.to_le_bytes()).unwrap();
    let names = section(&app.image, b".dynstr").data;
    let answer = section(&app.image, b".dynsym")
        .data
        .as_chunks::<24>()
        .0
        .iter()
        .position(|r| {
            let at = u32::from_le_bytes(r[0..4].try_into().unwrap()) as usize;
            names[at..].starts_with(b"answer\0")
        })
        .unwrap();
    let mut bad = app.image.clone();
    let at = relas.offset as usize + 24 * index + 12;
    bad[at..at + 4].copy_from_slice(&(answer as u32).to_le_bytes());
    let err = validate_invocation(&app.invocation, &bad).unwrap_err();
    assert!(matches!(&err, Error::Contradiction(s) if s.contains("wrong imported pointer relocation")), "{err:?}");
    let run = |answer: usize, plus: usize, second: usize| {
        let result = Command::new(client.path().join("app")).env_clear().env("LD_LIBRARY_PATH", dir).output().unwrap();
        assert!(result.status.success(), "{result:?}");
        assert_eq!(result.stdout, format!("init\n{answer} {plus} {second}\nfini\n").as_bytes());
    };
    run(53, 17, 16);
    let mut previous = slot(&cold.image, b"plus").1;
    let rows = section(&cold.image, b".eh_frame_hdr").size;
    for (n, remove) in [(4, false), (14, false), (4, true)] {
        prepare(n, remove);
        let mut edit = publish("replace-link");
        let size = slot(&edit.image, b"plus").1;
        assert!(if remove { size < previous } else { size > previous });
        previous = size;
        if remove {
            let header = section(&edit.image, b".eh_frame_hdr");
            assert_eq!(header.size + 8, rows);
            let at = header.offset + header.size;
            let bad = edit.image[at as usize] ^ 1;
            damage(&mut history, &mut edit, at, &[bad], "retired frame search rows");
        }
        history.validate(&edit).unwrap();
        run(53 + 9 * n, 17 + 9 * n, if remove { 0 } else { 16 + 9 * n });
    }
}
