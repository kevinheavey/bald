#![cfg(not(windows))]
use bald_test_support_base::bald_executable;
use bald_test_support_base::elf_core::{TestDir, run};
use bald_test_support_drivers::command_in;

fn entry(status: u8) -> String {
    format!(".text\n.globl _start\n_start: mov ${status},%edi; mov $60,%eax; syscall\n")
}

/// A link that keeps its relink cache unasked (the cache its default, the
/// incremental layout not asked for) prepares none on its
/// output's first link: a
/// build from scratch links most outputs once. The next link of it prepares
/// the cache, and the one after patches, unless the build moved the output
/// away after its last link, which leaves nothing to patch. Asked for, a
/// first link prepares at once.
#[test]
fn a_first_link_defers_an_unasked_cache_to_the_output_s_next_link() {
    let Some(mut t) = TestDir::x86_64() else { return };
    fn link(t: &TestDir, output: &str, flags: &[&str], status: i32) -> String {
        let result = command_in(bald_executable(), t.dir.path())
            .args(["--no-fork", "--stats", "-o", output, "entry.o"])
            .args(flags)
            .env_remove("BALD_CACHE")
            .env_remove("BALD_INCREMENTAL")
            .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL")
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&result.stderr).into_owned();
        assert!(result.status.success(), "{stderr}");
        assert_eq!(run(&t.path(output)).status.code(), Some(status));
        stderr
    }
    fn cache(t: &TestDir, output: &str) -> bool {
        t.cache_dir(output).join(format!("{output}.bald-cache")).exists()
    }
    t.compile("entry.s", &entry(42), &["-g"]);
    let first = link(&t, "out", &[], 42);
    assert!(first.contains("cache preparation deferred (first link)"), "{first}");
    assert!(!cache(&t, "out"));
    // Nothing will patch that output, so it leaves no room: it is what a
    // link without the incremental layout writes.
    link(&t, "plain", &["--no-incremental"], 42);
    assert_eq!(std::fs::read(t.path("out")).unwrap(), std::fs::read(t.path("plain")).unwrap());
    let second = link(&t, "out", &[], 42);
    assert!(!second.contains("deferred"), "{second}");
    assert!(cache(&t, "out"), "the output's next link prepares the cache");
    t.compile("entry.s", &entry(43), &["-g"]);
    link(&t, "out", &[], 43);
    assert!(cache(&t, "out"));
    // A build that moves each output away after linking it leaves nothing
    // to patch: its next link prepares no cache either. One that leaves the
    // output where it was prepares again. (A `<name>.tmp` renamed to
    // `<name>` is the exception; see the test below.)
    link(&t, "moved", &[], 43);
    std::fs::rename(t.path("moved"), t.path("elsewhere")).unwrap();
    let again = link(&t, "moved", &[], 43);
    assert!(again.contains("deferred (its last output was moved or changed)"), "{again}");
    assert!(!cache(&t, "moved"));
    let kept = link(&t, "moved", &[], 43);
    assert!(!kept.contains("deferred") && cache(&t, "moved"), "{kept}");
    // However large: Cargo links a workspace's test binaries at once, and
    // their caches held the build on writeback.
    t.compile("big.s", ".section .debug_big,\"\",@progbits\n.zero 285212672\n", &[]);
    let big = command_in(bald_executable(), t.dir.path())
        .args(["--no-fork", "--stats", "-o", "big", "entry.o", "big.o"])
        .env_remove("BALD_CACHE")
        .env_remove("BALD_INCREMENTAL")
        .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL")
        .output()
        .unwrap();
    let big_err = String::from_utf8_lossy(&big.stderr);
    assert!(big.status.success() && big_err.contains("deferred (first link)"), "{big_err}");
    assert!(!cache(&t, "big"));
    std::fs::remove_file(t.path("big.o")).unwrap();
    // Turning the layout off asks for no cache: a first link defers it too,
    // and the output's next link prepares it for a fast relink.
    let off = link(&t, "off", &["--no-incremental"], 43);
    assert!(off.contains("cache preparation deferred (first link)") && !cache(&t, "off"), "{off}");
    let off_again = link(&t, "off", &["--no-incremental"], 43);
    assert!(!off_again.contains("deferred") && cache(&t, "off"), "{off_again}");
    // So does a layout off by default, as for a release build's -O1.
    let release = link(&t, "release", &["-O1"], 43);
    assert!(release.contains("deferred (first link)") && !cache(&t, "release"), "{release}");
    let release_again = link(&t, "release", &["-O1"], 43);
    assert!(!release_again.contains("deferred") && cache(&t, "release"), "{release_again}");
    // Asked for, by option or variable, a cache is prepared at once.
    let asked = link(&t, "asked", &["--incremental"], 43);
    assert!(!asked.contains("deferred") && cache(&t, "asked"), "{asked}");
    let named = link(&t, "named", &["--cache=named.cache"], 43);
    assert!(!named.contains("deferred") && t.path("named.cache").exists(), "{named}");
}

/// A patch needs a cache, so a link that has none (turned off, no user cache
/// directory, or one that cannot be made) leaves no room for patches by
/// default, in any format. Asked for, the layout does not need a cache.
#[test]
fn a_link_without_a_cache_leaves_no_room_unless_asked() {
    use std::ffi::OsStr;
    let Some(mut t) = TestDir::x86_64() else { return };
    t.compile("entry.s", &entry(42), &["-g"]);
    let clang = |target: &str, source: &str, output: &str, flags: &[&str]| {
        t.write("unit.c", source);
        let compiled = command_in("clang", t.dir.path())
            .args(["-target", target, "-g", "-c", "unit.c", "-o", output])
            .args(flags)
            .status();
        assert!(compiled.unwrap().success());
    };
    clang("arm64-apple-macos13", "int main(void) { return 0; }\n", "macho.o", &[]);
    clang("x86_64-pc-windows-msvc", "int entry(void) { return 0; }\n", "pe.obj", &["-gcodeview"]);
    t.write(
        "libSystem.tbd",
        "--- !tapi-tbd
tbd-version: 4
targets: [ arm64-macos ]
install-name: '/usr/lib/libSystem.B.dylib'
exports:
  - targets: [ arm64-macos ]
    symbols: [ dyld_stub_binder ]
...
",
    );
    let file = t.write("file", "");
    let macho = "--flavor ld64.lld -arch arm64 -platform_version macos 13 13 -o out macho.o libSystem.tbd";
    let pe = "--flavor lld-link /debug /entry:entry /subsystem:console /timestamp:0 /out:out pe.obj";
    for link in ["--flavor ld.lld -o out entry.o", macho, pe] {
        // No variable names a cache directory but those given.
        let output = |variables: &[(&str, &OsStr)]| {
            let _ = std::fs::remove_file(t.path("out"));
            let mut command = command_in(bald_executable(), t.dir.path());
            for name in [
                "BALD_CACHE",
                "BALD_INCREMENTAL",
                "BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL",
                "BALD_INTERNAL_USER_CACHE",
                "XDG_CACHE_HOME",
                "HOME",
            ] {
                command.env_remove(name);
            }
            let result = command.args(link.split(' ')).envs(variables.iter().copied()).output().unwrap();
            assert!(result.status.success(), "{link}: {}", String::from_utf8_lossy(&result.stderr));
            std::fs::read(t.path("out")).unwrap()
        };
        let (off, on) = (OsStr::new("0"), OsStr::new("1"));
        let plain = output(&[("BALD_INCREMENTAL", off)]);
        assert!(output(&[]) == plain, "no cache directory: {link}");
        assert!(output(&[("BALD_CACHE", off)]) == plain, "cache off: {link}");
        assert!(output(&[("XDG_CACHE_HOME", file.as_os_str())]) == plain, "no directory can be made: {link}");
        let asked = output(&[("BALD_INCREMENTAL", on), ("BALD_CACHE", off)]);
        assert!(asked.len() > plain.len(), "asked for, the room stays: {link}");
    }
}

#[test]
fn the_first_default_cache_keeps_the_size_measured_before_it_existed() {
    let Some(mut t) = TestDir::x86_64() else { return };
    // Trigger full pricing without retaining a large output.
    t.compile("entry.s", &(entry(42) + ".section .debug_size,\"\",@progbits\n.zero 17 * 1024 * 1024\n"), &[]);
    t.compile("unit.s", ".data\n.byte 1\n", &[]);
    let inputs: Vec<_> = (0..63).map(|i| format!("part{i}.o")).collect();
    for input in &inputs {
        std::fs::copy(t.path("unit.o"), t.path(input)).unwrap();
    }
    let link = || {
        let result = command_in(bald_executable(), t.dir.path())
            .args(["--no-fork", "--strip-debug", "--stats", "-o", "out", "entry.o"])
            .args(&inputs)
            .env_remove("BALD_CACHE")
            .env_remove("BALD_INCREMENTAL")
            .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL")
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&result.stderr).into_owned();
        assert!(result.status.success(), "{stderr}");
        assert_eq!(run(&t.path("out")).status.code(), Some(42));
        stderr
    };
    let cache = t.cache_dir("out").join("out.bald-cache");
    let price = t.cache_dir("out").join("out.bald-cache.input-bytes");
    assert!(link().contains("deferred"));
    assert!(!cache.exists() && !price.exists());
    link();
    if cache.metadata().unwrap().created().is_err() {
        return;
    }
    let measured = std::fs::read(&price).unwrap();
    assert!(link().contains("null-link"));
    assert_eq!(std::fs::read(&price).unwrap(), measured);
    // Repricing from scratch must give exactly the record already saved.
    std::fs::remove_file(&price).unwrap();
    assert!(link().contains("null-link"));
    assert_eq!(std::fs::read(&price).unwrap(), measured);
}

#[test]
fn a_compact_proof_needs_a_primary_cache() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.compile("entry.s", &entry(42), &["-g"]);
    t.compile("unit.s", ".data\n.byte 1\n", &[]);
    // A compact proof needs at least 129 distinct input paths.
    let inputs: Vec<_> = (0..128).map(|i| format!("part{i}.o")).collect();
    for input in &inputs {
        std::fs::copy(t.path("unit.o"), t.path(input)).unwrap();
    }
    let link = || {
        let result = command_in(bald_executable(), t.dir.path())
            .args(["--no-fork", "--stats", "-o", "out", "entry.o"])
            .args(&inputs)
            .env_remove("BALD_CACHE")
            .env_remove("BALD_INCREMENTAL")
            .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL")
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&result.stderr).into_owned();
        assert!(result.status.success(), "{stderr}");
        assert_eq!(run(&t.path("out")).status.code(), Some(42));
        stderr
    };
    let cache = t.cache_dir("out").join("out.bald-cache");
    let proof = t.cache_dir("out").join("out.bald-cache.null");
    let first = link();
    assert!(first.contains("deferred (first link)"), "{first}");
    assert!(!cache.exists() && !proof.exists());
    let second = link();
    assert!(cache.is_file(), "{second}");
    let unchanged = link();
    assert!(unchanged.contains("null-link"), "{unchanged}");

    // A cold link after a deletion has a primary to disown. Its compact
    // proof is eligible on the next unchanged link.
    std::fs::remove_file(t.path("out")).unwrap();
    let moved = link();
    assert!(moved.contains("deferred") && proof.is_file(), "{moved}");
    let again = link();
    assert!(again.contains("null-link"), "{again}");
}

/// A link that vetoes reuse of its output (a side report such as
/// `--why-extract`) still records the output it left: the next identical
/// link finds it unchanged and prepares again rather than deferring as if a
/// build had moved it, so identical links keep one layout. An output the
/// build did change still defers.
#[test]
fn identical_links_that_veto_reuse_keep_their_layout() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let link = |t: &TestDir| {
        let result = command_in(bald_executable(), t.dir.path())
            .args(["--no-fork", "--stats", "-o", "out", "entry.o", "--why-extract=-"])
            .env_remove("BALD_CACHE")
            .env_remove("BALD_INCREMENTAL")
            .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL")
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&result.stderr).into_owned();
        assert!(result.status.success(), "{stderr}");
        assert_eq!(run(&t.path("out")).status.code(), Some(42));
        (stderr, std::fs::read(t.path("out")).unwrap())
    };
    t.compile("entry.s", &entry(42), &["-g"]);
    let (first, _) = link(&t);
    assert!(first.contains("deferred (first link)"), "{first}");
    let (_, prepared) = link(&t);
    for _ in 0..3 {
        let (again, image) = link(&t);
        assert!(!again.contains("deferred"), "{again}");
        assert!(image == prepared, "identical links wrote different outputs");
    }
    let mut changed = prepared.clone();
    changed.push(0);
    std::fs::write(t.path("out"), &changed).unwrap();
    let (after_change, _) = link(&t);
    assert!(after_change.contains("deferred (its last output was moved or changed)"), "{after_change}");
}

/// A build that links to `<name>.tmp` and renames it to `<name>`
/// (Firedancer's `-o $@.tmp && mv $@.tmp $@`) still relinks incrementally:
/// the renamed file is the output the cache describes, so the next link
/// prepares the cache and the one after patches a copy of it. The build's
/// own file stays as it was until the build renames the new output over it.
#[test]
fn a_build_that_renames_its_tmp_output_still_patches_a_copy() {
    let Some(mut t) = TestDir::x86_64() else { return };
    fn link(t: &TestDir, objects: &[&str]) -> String {
        let result = command_in(bald_executable(), t.dir.path())
            .args(["--no-fork", "--stats", "-o", "app.tmp"])
            .args(objects)
            .env_remove("BALD_CACHE")
            .env_remove("BALD_INCREMENTAL")
            .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL")
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&result.stderr).into_owned();
        assert!(result.status.success(), "{stderr}");
        stderr
    }
    let cache = |t: &TestDir| t.cache_dir("app.tmp").join("app.tmp.bald-cache").exists();
    let rename = |t: &TestDir| std::fs::rename(t.path("app.tmp"), t.path("app")).unwrap();
    let pad = ".data\n.globl pad\npad: .zero 65536\n";
    t.compile("entry.s", &entry(42), &["-g"]);
    t.compile("pad.s", pad, &[]);
    let first = link(&t, &["entry.o", "pad.o"]);
    assert!(first.contains("deferred (first link)") && !cache(&t), "{first}");
    rename(&t);
    let second = link(&t, &["entry.o", "pad.o"]);
    assert!(!second.contains("deferred") && cache(&t), "{second}");
    rename(&t);
    let before = std::fs::read(t.path("app")).unwrap();
    t.compile("entry.s", &entry(43), &["-g"]);
    let edit = link(&t, &["entry.o", "pad.o"]);
    assert!(edit.contains("patch-link"), "{edit}");
    assert_eq!(std::fs::read(t.path("app")).unwrap(), before, "the build's file is untouched until its rename");
    assert_eq!(run(&t.path("app.tmp")).status.code(), Some(43));
    rename(&t);
    assert_eq!(run(&t.path("app")).status.code(), Some(43));
    // A renamed file the build changed afterwards is not the cached output:
    // the link is in full, and still right.
    let mut changed = std::fs::read(t.path("app")).unwrap();
    changed.push(0);
    std::fs::write(t.path("app"), &changed).unwrap();
    t.compile("entry.s", &entry(44), &["-g"]);
    let full = link(&t, &["entry.o", "pad.o"]);
    assert!(!full.contains("patch-link"), "{full}");
    assert_eq!(run(&t.path("app.tmp")).status.code(), Some(44));
    // Past the copy limit the renamed file itself is moved back and patched:
    // the build's name is free while the link runs.
    std::fs::remove_dir_all(t.cache_dir("app.tmp")).unwrap();
    std::fs::remove_file(t.path("app.tmp")).unwrap();
    t.compile("big.s", ".data\n.globl big\nbig: .zero 8388608\n", &[]);
    t.compile("entry.s", &entry(45), &["-g"]);
    link(&t, &["entry.o", "big.o"]);
    rename(&t);
    let prepared = link(&t, &["entry.o", "big.o"]);
    assert!(!prepared.contains("deferred") && cache(&t), "{prepared}");
    rename(&t);
    t.compile("entry.s", &entry(46), &["-g"]);
    let moved = link(&t, &["entry.o", "big.o"]);
    assert!(moved.contains("patch-link"), "{moved}");
    assert!(!t.path("app").exists(), "the renamed file was moved back to be patched");
    assert_eq!(run(&t.path("app.tmp")).status.code(), Some(46));
    rename(&t);
    // A link that fails puts back the file it moved, as it was.
    let before = std::fs::read(t.path("app")).unwrap();
    t.compile("entry.s", &format!("{}call nowhere\n", entry(47)), &["-g"]);
    let failed = command_in(bald_executable(), t.dir.path())
        .args(["--no-fork", "--stats", "-o", "app.tmp", "entry.o", "big.o"])
        .env_remove("BALD_CACHE")
        .env_remove("BALD_INCREMENTAL")
        .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL")
        .output()
        .unwrap();
    assert!(!failed.status.success(), "{}", String::from_utf8_lossy(&failed.stderr));
    assert!(!t.path("app.tmp").exists());
    assert_eq!(std::fs::read(t.path("app")).unwrap(), before, "the failed link put the old output back");
    // Another name for it would see a patch: it is linked in full instead.
    t.compile("entry.s", &entry(47), &["-g"]);
    std::fs::hard_link(t.path("app"), t.path("installed")).unwrap();
    let linked = link(&t, &["entry.o", "big.o"]);
    assert!(!linked.contains("patch-link"), "{linked}");
    assert_eq!(std::fs::read(t.path("installed")).unwrap(), before, "the other name still has the old output");
    assert_eq!(run(&t.path("app.tmp")).status.code(), Some(47));
}
