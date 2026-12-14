#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu", not(kani)))]
#![forbid(unsafe_code)]
use bald_validate_application::build::{Artifact, Build, Status};
use bald_validate_application::{Event, Kind, replay, seal_builds};
use bald_validate_capture::digest;
use std::fs;
use std::io::Read;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::path::Path;
use std::process::{Command, Stdio};

fn observed(dir: &Path, file: &str, capture: &str, status: Status) -> Artifact {
    let output = dir.join(file);
    let sha256 = digest(&fs::read(&output).unwrap());
    let provider = (file != "libdemo.so").then(|| "lib".into());
    Artifact { output, sha256, capture: capture.into(), status, provider }
}

fn stage(dir: &Path, library: Status, a: (&str, Status), b: (&str, Status)) -> Build {
    Build {
        library: observed(dir, "libdemo.so", "lib", library),
        clients: vec![observed(dir, "a", a.0, a.1), observed(dir, "b", b.0, b.1)],
    }
}

fn compile(dir: &Path, saved: &Path, name: &str) -> Command {
    let mut command = Command::new("gcc");
    command
        .current_dir(dir)
        .env("DEST", saved.join(name))
        .env("SNAPSHOT", fs::canonicalize(std::env::var_os("BALD_INTERNAL_TEST_SNAPSHOT").unwrap()).unwrap())
        .args(["-Bshim/", "-fuse-ld=bfd", "-fno-use-linker-plugin", "-O2"]);
    command
}

fn library(dir: &Path, saved: &Path, code: &str) {
    fs::create_dir(dir.join("shim")).unwrap();
    let driver = fs::canonicalize(std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").unwrap()).unwrap();
    symlink(driver, dir.join("ld.bfd")).unwrap();
    let wrapper = dir.join("shim/ld.bfd");
    fs::write(&wrapper, "#!/bin/sh\nexec \"$SNAPSHOT\" run \"$DEST\" \"$PWD/ld.bfd\" \"$@\" >\"$DEST.pin\"\n").unwrap();
    fs::set_permissions(wrapper, fs::Permissions::from_mode(0o755)).unwrap();
    fs::write(dir.join("api.map"), "DEMO_1 { global: answer; };").unwrap();
    publish_library(dir, saved, "lib", code);
}

fn publish_library(dir: &Path, saved: &Path, name: &str, code: &str) {
    fs::write(dir.join("api.c"), code).unwrap();
    assert!(
        Command::new("gcc")
            .current_dir(dir)
            .args([
                "-fPIC",
                "-O2",
                "-fno-reorder-functions",
                "-ffunction-sections",
                "-fsemantic-interposition",
                "-c",
                "api.c"
            ])
            .status()
            .unwrap()
            .success()
    );
    assert!(
        compile(dir, saved, name)
            .args([
                "-fPIC",
                "-shared",
                "api.o",
                "-Wl,--incremental,--no-fork,--build-id=0x1234abcd,-soname,libdemo.so,--version-script=api.map",
                "-o",
                "libdemo.so"
            ])
            .status()
            .unwrap()
            .success()
    );
}

#[test]
#[ignore = "requires GCC, glibc, Bald and link_snapshot"]
fn tiny_library_without_rodata() {
    let source = tempfile::tempdir().unwrap();
    let saved = tempfile::tempdir().unwrap();
    library(source.path(), saved.path(), "int answer(void) { return 41; }");
    let pin = fs::read_to_string(saved.path().join("lib.pin")).unwrap();
    let mut capture = bald_validate_capture::replay(&saved.path().join("lib"), pin.trim()).unwrap();
    let elf = bald_validate_elf::parse_pie(&capture.image).unwrap();
    assert!(!elf.sections.iter().any(|s| s.name == b".rodata"));
    let text = elf.sections.iter().find(|s| s.name == b".text").unwrap();
    let offset = text.offset as usize + text.data.windows(5).position(|bytes| bytes == [0xb8, 41, 0, 0, 0]).unwrap();
    let mut history = bald_validate::HostedHistory::start(&capture).unwrap();
    history.validate(&capture).unwrap();
    capture.image[offset + 1] ^= 1;
    let Err(bald_validate::Error::Contradiction(why)) = bald_validate::HostedHistory::start(&capture) else {
        panic!("a changed function body must contradict its input");
    };
    assert!(why.contains("unrelocated byte"), "{why}");
}

#[test]
#[ignore = "requires GCC, glibc, Bald and link_snapshot"]
fn recover_one_interrupted_client_without_relinking_its_peer() {
    use Status::{Cached, Interrupted, Published};
    let source = tempfile::tempdir().unwrap();
    let storage = tempfile::tempdir().unwrap();
    let (dir, saved) = (source.path(), storage.path());
    library(
        dir,
        saved,
        "extern int puts(const char*); volatile int value=41; int answer(void) { puts(\"demo\"); return value; }",
    );
    let publish = |file: &str, capture: &str| {
        assert!(
            compile(dir, saved, capture)
                .args(["-pie", "-fPIE", "-Wl,--no-incremental,--no-fork", file, "./libdemo.so", "-o", &file[..1]])
                .status()
                .unwrap()
                .success()
        );
    };
    let edit = |file, value| {
        fs::write(dir.join(file), format!("extern int answer(void); int main(void) {{ return answer()+{value}; }}"))
            .unwrap();
    };
    edit("a.c", 1);
    edit("b.c", 2);
    publish("a.c", "a0");
    publish("b.c", "b0");
    let cold = stage(dir, Published, ("a0", Published), ("b0", Published));
    edit("a.c", 3);
    edit("b.c", 4);

    // Stop the second job at the compile/link boundary. Keep it alive
    // while the other consumer publishes, then interrupt it before rename.
    let mut interrupted = Command::new("sh")
        .args(["-ec", "gcc -fPIE -O2 -c b.c; printf R; read token; exec gcc -pie b.o ./libdemo.so -o b"])
        .current_dir(dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut ready = [0];
    interrupted.stdout.take().unwrap().read_exact(&mut ready).unwrap();
    assert_eq!(ready, [b'R']);
    publish("a.c", "a1");
    interrupted.kill().unwrap();
    assert!(!interrupted.wait().unwrap().success());
    let partial = stage(dir, Cached, ("a1", Published), ("b0", Interrupted));
    // Resume from the completed object of the interrupted job.
    publish("b.o", "b1");
    let resumed = stage(dir, Cached, ("a1", Cached), ("b1", Published));
    // An ABI-compatible provider reset leaves this client's executable
    // byte-identical. The captured DSO must still be from this generation.
    fs::rename(dir.join("libdemo.so"), dir.join("previous.so")).unwrap();
    publish_library(
        dir,
        saved,
        "reset",
        "extern int puts(const char*); volatile int value=42; int answer(void) { puts(\"demo\"); return value; }",
    );
    publish("b.o", "b2");
    let mut reset = stage(dir, Published, ("a1", Cached), ("b2", Published));
    reset.library.capture = "reset".into();
    reset.clients[1].provider = Some("reset".into());
    assert_ne!(resumed.library.sha256, reset.library.sha256);
    assert_eq!(resumed.clients[1].sha256, reset.clients[1].sha256);
    source.close().unwrap();

    let mut events: Vec<_> = ["lib", "a0", "b0", "a1", "b1", "reset", "b2"]
        .into_iter()
        .map(|name| Event {
            name: name.to_owned(),
            pin: fs::read_to_string(saved.join(format!("{name}.pin"))).unwrap().trim().to_owned(),
            kind: if matches!(name, "lib" | "reset") { Kind::Reset } else { Kind::Client },
        })
        .collect();
    let builds = vec![cold, partial, resumed, reset];
    let path = saved.join("builds.json");
    let pin = seal_builds(&path, events.clone(), builds.clone()).unwrap();
    let report = bald_validate_application::replay_report(&path, &pin).unwrap();
    assert_eq!(report.verified_links, 7);
    let counts: Vec<_> =
        report.builds.unwrap().iter().map(|c| (c.outputs, c.verified_links, c.cached, c.interrupted)).collect();
    assert_eq!(counts, [(3, 3, 0, 0), (3, 1, 1, 1), (3, 1, 2, 0), (3, 2, 1, 0)]);
    let rows = report.comparisons;
    assert_eq!(rows.len(), 10);
    assert!(rows.iter().all(|row| row.required == 1 && row.missing == 0));

    fs::rename(saved.join("b2"), saved.join("unused2")).unwrap();
    copy_capture(saved, "b1", "b2");
    let mut stale = events.clone();
    stale[6].pin = events[4].pin.clone();
    let wrong = saved.join("stale.json");
    let pin = seal_builds(&wrong, stale, builds.clone()).unwrap();
    assert!(replay(&wrong, &pin).unwrap_err().contains("b2: wrong provider file for reset"));

    // A valid earlier capture, with its correct pin, still contradicts
    // the independently observed executable in the resumed build.
    fs::rename(saved.join("b1"), saved.join("unused")).unwrap();
    copy_capture(saved, "b0", "b1");
    events[4].pin = events[2].pin.clone();
    let wrong = saved.join("wrong.json");
    let pin = seal_builds(&wrong, events, builds).unwrap();
    assert!(replay(&wrong, &pin).unwrap_err().contains("b1: capture disagrees with published output"));
}

fn copy_capture(saved: &Path, from: &str, to: &str) {
    fs::create_dir(saved.join(to)).unwrap();
    for entry in fs::read_dir(saved.join(from)).unwrap() {
        let entry = entry.unwrap();
        fs::hard_link(entry.path(), saved.join(to).join(entry.file_name())).unwrap();
    }
}

#[test]
#[ignore = "requires GCC, glibc, Bald and link_snapshot"]
fn replace_a_retired_client_with_a_fixed_executable() {
    use Status::{Cached, Published, Removed};
    use bald_validate_application::seal_changing_builds;
    let source = tempfile::tempdir().unwrap();
    let storage = tempfile::tempdir().unwrap();
    let (dir, saved) = (source.path(), storage.path());
    library(dir, saved, "int answer(void) { return 12; }");
    fs::write(dir.join("a.c"), "extern int answer(void); int main(void){return answer();}").unwrap();
    for (name, mode, codegen) in [("a", "-pie", "-fPIE"), ("b", "-no-pie", "-fno-pie")] {
        assert!(
            compile(dir, saved, name)
                .args([mode, codegen, "-Wl,--no-incremental,--no-fork", "a.c", "./libdemo.so", "-o", name])
                .status()
                .unwrap()
                .success()
        );
    }
    let events: Vec<_> = ["lib", "a", "b"]
        .into_iter()
        .map(|name| Event {
            name: name.into(),
            pin: fs::read_to_string(saved.join(format!("{name}.pin"))).unwrap().trim().to_owned(),
            kind: if name == "lib" { Kind::Reset } else { Kind::Client },
        })
        .collect();
    let mut builds = vec![
        Build {
            library: observed(dir, "libdemo.so", "lib", Published),
            clients: vec![observed(dir, "a", "a", Published)],
        },
        stage(dir, Cached, ("a", Removed), ("b", Published)),
        Build { library: observed(dir, "libdemo.so", "lib", Cached), clients: vec![observed(dir, "b", "b", Cached)] },
    ];
    fs::remove_file(dir.join("a")).unwrap();
    source.close().unwrap();
    let file = saved.join("history.json");
    assert!(seal_builds(&file, events.clone(), builds.clone()).is_err());
    let pin = seal_changing_builds(&file, events.clone(), builds.clone()).unwrap();
    let report = bald_validate_application::replay_report(&file, &pin).unwrap();
    assert_eq!(report.verified_links, 3);
    assert_eq!(report.comparisons.len(), 2);
    assert!(report.comparisons.iter().all(|c| c.missing == 0 && c.required == 1));
    let totals = report.builds.unwrap();
    assert_eq!((totals[1].outputs, totals[1].removed, totals[2].cached), (2, 1, 2));
    let path = saved.join("bad.json");
    builds[1].clients[0].sha256 = "0".repeat(64);
    assert!(seal_changing_builds(&path, events.clone(), builds.clone()).is_err());
    builds[1].clients.remove(0);
    assert!(seal_changing_builds(&path, events, builds).unwrap_err().contains("missing output"));
}

#[test]
#[ignore = "requires GCC, glibc, Bald and link_snapshot"]
fn interleaved_providers_bind_each_generation_independently() {
    use bald_validate_application::{replay_report, seal_graph};
    let source = tempfile::tempdir().unwrap();
    let storage = tempfile::tempdir().unwrap();
    let (dir, saved) = (source.path(), storage.path());
    library(dir, saved, "int answer(void){ return 1; }");
    fs::write(dir.join("peer.c"), "int peer(void){return 19;}").unwrap();
    fs::write(dir.join("peer.map"), "PEER_1 {global: peer;};").unwrap();
    assert!(
        compile(dir, saved, "peer")
            .args([
                "-fPIC",
                "-shared",
                "peer.c",
                "-Wl,--incremental,--no-fork,--build-id=0x1234abcd,-soname,libpeer.so,--version-script=peer.map",
                "-o",
                "libpeer.so"
            ])
            .status()
            .unwrap()
            .success()
    );
    fs::write(dir.join("a.c"), "extern int answer(void),peer(void); int main(void){return answer()+peer();}").unwrap();
    let publish = |name| {
        assert!(
            compile(dir, saved, name)
                .args([
                    "-fPIE",
                    "-pie",
                    "-Wl,--no-incremental,--no-fork",
                    "a.c",
                    "./libdemo.so",
                    "./libpeer.so",
                    "-o",
                    "a"
                ])
                .status()
                .unwrap()
                .success()
        );
    };
    publish("before");
    fs::rename(dir.join("libdemo.so"), dir.join("saved.so")).unwrap();
    publish_library(dir, saved, "new", "int answer(void){ return 2; }");
    publish("after");
    source.close().unwrap();
    let mut events: Vec<_> = ["lib", "peer", "before", "new", "after"]
        .into_iter()
        .map(|name| Event {
            name: name.into(),
            pin: fs::read_to_string(saved.join(format!("{name}.pin"))).unwrap().trim().to_owned(),
            kind: if matches!(name, "before" | "after") { Kind::Client } else { Kind::Reset },
        })
        .collect();
    let file = saved.join("plan");
    let pin = seal_graph(&file, events.clone()).unwrap();
    let report = replay_report(&file, &pin).unwrap();
    assert_eq!(report.verified_links, 5);
    assert_eq!(report.comparisons.len(), 6);
    assert!(report.comparisons.iter().all(|c| c.missing == 0 && c.required == 1));
    // Same exported names, same versions, same client bytes. Only a check
    // of each captured dependency against the time of its own update fails.
    events.swap(2, 3);
    let file = saved.join("bad");
    let pin = seal_graph(&file, events).unwrap();
    assert!(replay_report(&file, &pin).unwrap_err().contains("before: did not link against new"));
}
