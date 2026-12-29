use bald_test_support_verdict::Verdict;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn clang_wasm() -> bool {
    static OK: bald_par::Once<bool> = bald_par::Once::new();
    *OK.get_or_init(|| {
        let Ok(probe) = tempfile::tempdir() else {
            return false;
        };
        Command::new("clang")
            .args(["--target=wasm32", "-c", "-x", "c", "-", "-o"])
            .arg(probe.path().join("probe.o"))
            .stdin(std::process::Stdio::null())
            .output()
            .is_ok_and(|output| output.status.success())
    })
}

fn skip() -> bool {
    if !clang_wasm() {
        eprintln!("skipping: clang without the WebAssembly backend");
        return true;
    }
    false
}

struct Relink {
    dir: tempfile::TempDir,
    inputs: Vec<String>,
    flags: Vec<String>,
}

impl Relink {
    fn units(&mut self, a: &str, b: &str) {
        self.inputs.clear();
        self.add("a.rcgu.c", a, &["-O1"]);
        self.add("b.rcgu.c", b, &["-O1"]);
    }

    fn new(flags: &[&str]) -> Self {
        Relink {
            dir: tempfile::tempdir().unwrap(),
            inputs: Vec::new(),
            flags: flags.iter().map(|flag| (*flag).to_owned()).collect(),
        }
    }

    fn with_clang(flags: &[&str]) -> Option<Self> {
        (!skip()).then(|| Self::new(flags))
    }

    fn path(&self, name: &str) -> PathBuf {
        self.dir.path().join(name)
    }

    fn compile(&self, name: &str, source: &str, cflags: &[&str]) -> PathBuf {
        let path = self.path(name);
        std::fs::write(&path, source).unwrap();
        let object = path.with_extension("o");
        let out = Command::new("clang")
            .args(["--target=wasm32", "-c"])
            .args(cflags)
            .arg(&path)
            .arg("-o")
            .arg(&object)
            .output()
            .unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        object
    }

    fn add(&mut self, name: &str, source: &str, cflags: &[&str]) {
        let object = self.compile(name, source, cflags);
        self.inputs.push(object.to_string_lossy().into_owned());
    }

    /// Link to `output`; a scratch output never uses the cache. Scratch
    /// links keep the file name, which names the module. Others name a
    /// cache, which turns caching on without `--incremental`.
    fn link(&self, output: &str, extra: &[&str]) -> Output {
        self.link_with_env(output, extra, &[])
    }

    /// [`Relink::link`] with environment variables `envs` set.
    fn link_with_env(&self, output: &str, extra: &[&str], envs: &[(&str, &str)]) -> Output {
        let mut command = Command::new(bald_test_support_base::bald_executable());
        command.envs(envs.iter().copied());
        if output.starts_with("scratch/") {
            std::fs::create_dir_all(self.path("scratch")).unwrap();
            command.env("BALD_CACHE", "0");
        } else {
            command.env("BALD_CACHE", self.path(&format!("{output}.cache")));
        }
        command
            .args(["-flavor", "wasm", "--stats", "--no-entry", "-o"])
            .arg(self.path(output))
            .args(&self.flags)
            .args(extra)
            .args(&self.inputs)
            .output()
            .unwrap()
    }
}

/// `run()`'s result under Node, when Node is available.
fn run(path: &Path) -> Option<String> {
    let script = "const m = new WebAssembly.Module(require('fs').readFileSync(process.argv[1]));\
        console.log(new WebAssembly.Instance(m, {}).exports.run())";
    let out = Command::new("node").args(["-e", script]).arg(path).output().ok()?;
    out.status.success().then(|| String::from_utf8_lossy(&out.stdout).trim().to_owned())
}

#[track_caller]
fn verdict(out: &Output) -> Verdict {
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{err}");
    if err.contains("replace-link") {
        Verdict::Replace
    } else if err.contains("patch-link") {
        Verdict::Patch
    } else if err.contains("null-link") {
        Verdict::Null
    } else {
        Verdict::Full
    }
}

/// Relink into `out.wasm` expecting `want`, and check the image against a
/// scratch link of the same inputs.
#[track_caller]
fn relink(t: &Relink, extra: &[&str], want: Verdict) {
    let out = t.link("out.wasm", extra);
    // The link's --stats lines say why it chose its strategy; keep them in a failure.
    assert_eq!(verdict(&out), want, "{}", String::from_utf8_lossy(&out.stderr));
    let scratch_map = format!("--Map={}", t.path("scratch/map.txt").display());
    let scratch_args: Vec<_> =
        extra.iter().map(|&arg| if arg.starts_with("--Map=") { scratch_map.as_str() } else { arg }).collect();
    assert_eq!(verdict(&t.link("scratch/out.wasm", &scratch_args)), Verdict::Full);
    let read = |name| std::fs::read(t.path(name)).unwrap();
    assert!(read("out.wasm") == read("scratch/out.wasm"), "relinked output differs from a scratch link");
}

const VALUE_C: &str = "int helper(int x);\nint value(int x) { return helper(x) + VALUE; }\n";
const MAIN_C: &str = "int helper(int x) { return x * 2; }\nint value(int);\n\
    __attribute__((export_name(\"run\"))) int run(void) { return value(5); }\n";

fn two_objects(flags: &[&str]) -> Option<Relink> {
    let mut t = Relink::with_clang(flags)?;
    t.add("value.c", VALUE_C, &["-O1", "-DVALUE=42"]);
    t.add("main.c", MAIN_C, &["-O1"]);
    Some(t)
}

#[test]
fn unchanged_relinks_leave_the_output_alone() {
    let Some(t) = two_objects(&[]) else { return };
    relink(&t, &[], Verdict::Full);
    relink(&t, &[], Verdict::Null);
    // A rebuild to the same bytes is still unchanged.
    t.compile("value.c", VALUE_C, &["-O1", "-DVALUE=42"]);
    relink(&t, &[], Verdict::Null);
    // The next link after a full or patch one proves against the new inputs.
    t.compile("value.c", VALUE_C, &["-O1", "-DVALUE=7"]);
    assert_ne!(verdict(&t.link("out.wasm", &[])), Verdict::Null);
    relink(&t, &[], Verdict::Null);
    t.compile("value.c", VALUE_C, &["-O1", "-DVALUE=1000"]);
    relink(&t, &[], Verdict::Patch);
    relink(&t, &[], Verdict::Null);
}

/// Edits within a slot leave the placement records in their file. The next
/// edit must still find the new output, including after a relocation moves.
#[cfg(unix)]
#[test]
fn in_slot_edits_only_restamp_the_snapshot() {
    use std::os::unix::fs::MetadataExt;
    let Some(t) = two_objects(&["--incremental", "--emit-relocs"]) else { return };
    relink(&t, &[], Verdict::Full);
    let path = t.path("out.wasm.cache.wasm-patch");
    for (index, argument) in ["x", "x * 3", "x"].into_iter().enumerate() {
        let source = VALUE_C.replace("helper(x)", &format!("helper({argument})"));
        if index != 0 {
            t.compile("value.c", &source, &["-O1", "-DVALUE=42"]);
            relink(&t, &[], Verdict::Patch);
        }
        let snapshot = std::fs::File::open(&path).unwrap();
        for value in [43, 42] {
            t.compile("value.c", &source, &["-O1", &format!("-DVALUE={value}")]);
            relink(&t, &[], Verdict::Patch);
            assert_eq!(snapshot.metadata().unwrap().ino(), path.metadata().unwrap().ino());
        }
    }
}

/// Moving a call inside a slot changes its recorded field position. A
/// later patch uses that new position, even after moving it back again.
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn moving_an_in_slot_call_only_updates_its_record() {
    use std::os::unix::fs::MetadataExt;
    let Some(t) = two_objects(&["--incremental", "--no-fork"]) else { return };
    let map = format!("--Map={}", t.path("out.map").display());
    relink(&t, &[&map], Verdict::Full);
    let path = t.path("out.wasm.cache.wasm-patch");
    let snapshot = std::fs::File::open(&path).unwrap();
    let before = std::fs::read(&path).unwrap();
    for argument in ["x * 3", "x"] {
        let source = VALUE_C.replace("helper(x)", &format!("helper({argument})"));
        for value in [42, 43] {
            t.compile("value.c", &source, &["-O1", &format!("-DVALUE={value}")]);
            relink(&t, &[&map], Verdict::Patch);
            assert_eq!(snapshot.metadata().unwrap().ino(), path.metadata().unwrap().ino());
            let current = std::fs::read(&path).unwrap();
            assert_eq!(current[48..] == before[48..], argument == "x");
            assert_eq!(std::fs::read(t.path("out.map")).unwrap(), std::fs::read(t.path("scratch/map.txt")).unwrap());
        }
    }
}

#[test]
#[cfg(target_os = "linux")]
fn restoring_a_large_rust_output_keeps_the_next_patch_proof_in_step() {
    let Some(mut t) = Relink::with_clang(&["--incremental", "--no-fork"]) else { return };
    // Rust unit names enable retention. A dense image can use a spare on
    // a filesystem without reflinks.
    let code = "app.bbbbbbbbbbbbbbbbbbbbbbbbb.zzzzzzz.rcgu.c";
    let body = "extern volatile unsigned char data[];\n\
        __attribute__((export_name(\"run\"))) int run(int i) { return data[i] + VALUE; }";
    t.add(
        "app.aaaaaaaaaaaaaaaaaaaaaaaaa.zzzzzzz.rcgu.c",
        "volatile unsigned char data[5242881] = {4, [5242880]=9};",
        &["-O1"],
    );
    t.add(code, body, &["-O1", "-DVALUE=3"]);
    relink(&t, &[], Verdict::Full);
    for (value, delete) in [(5, true), (7, true), (9, true), (11, false), (13, true), (15, false)] {
        if delete {
            std::fs::remove_file(t.path("out.wasm")).unwrap();
        }
        // Force a full link after restoration. A null link must still
        // update its patch snapshot using the cache's recorded ctime.
        if value == 9 {
            std::fs::remove_file(t.path("out.wasm.cache.wasm-patch")).unwrap();
            let _ = std::fs::remove_file(t.path("out.wasm.cache.wasm-replace"));
        }
        t.compile(code, body, &["-O1", &format!("-DVALUE={value}")]);
        relink(&t, &[], if value == 9 { Verdict::Full } else { Verdict::Patch });
        relink(&t, &[], Verdict::Null);
    }
}

#[test]
fn edited_outputs_relink_and_deleted_maps_are_restored() {
    let Some(t) = two_objects(&[]) else { return };
    relink(&t, &[], Verdict::Full);
    // Someone else wrote the output.
    std::fs::write(t.path("out.wasm"), b"\0asm\x01\0\0\0").unwrap();
    relink(&t, &[], Verdict::Full);
    // A sealed map is restored even when the build system deleted it.
    let map = t.path("map.txt");
    let map = map.to_str().unwrap();
    relink(&t, &[&format!("--Map={map}")], Verdict::Full);
    let expected = std::fs::read(map).unwrap();
    std::fs::remove_file(map).unwrap();
    relink(&t, &[&format!("--Map={map}")], Verdict::Null);
    assert_eq!(std::fs::read(map).unwrap(), expected);
    std::fs::write(map, b"edited by someone else").unwrap();
    relink(&t, &[&format!("--Map={map}")], Verdict::Null);
    assert_eq!(std::fs::read(map).unwrap(), expected);
    // A corrupted retained record cannot vouch for the map.
    let artifact = t.path("out.wasm.cache.relink-map");
    std::fs::write(&artifact, b"invalid map proof").unwrap();
    relink(&t, &[&format!("--Map={map}")], Verdict::Full);
    relink(&t, &[&format!("--Map={map}")], Verdict::Null);
}

/// A small map is recorded before the build goes on, which may delete it.
#[test]
fn a_map_deleted_as_soon_as_the_link_returns_is_restored() {
    let Some(t) = two_objects(&[]) else { return };
    for index in 0..12 {
        let output = format!("out{index}.wasm");
        let map = t.path(&format!("map{index}.txt"));
        let flag = format!("--Map={}", map.display());
        assert_eq!(verdict(&t.link(&output, &[&flag])), Verdict::Full);
        let moved = map.with_extension("moved");
        std::fs::rename(&map, &moved).unwrap();
        let again = t.link(&output, &[&flag]);
        assert_eq!(verdict(&again), Verdict::Null, "{}", String::from_utf8_lossy(&again.stderr));
        assert_eq!(std::fs::read(&map).unwrap(), std::fs::read(&moved).unwrap());
    }
}

#[test]
fn output_edits_that_restore_the_mtime_relink_in_full() {
    let Some(t) = two_objects(&[]) else { return };
    relink(&t, &[], Verdict::Full);
    relink(&t, &[], Verdict::Null);
    // One byte changed in place, the mtime put back (`touch -r`): only the
    // ctime tells (Windows keeps none in the metadata bald reads; see the
    // PE test of the same name).
    let output = t.path("out.wasm");
    let mtime = std::fs::metadata(&output).unwrap().modified().unwrap();
    let mut bytes = bald_test_support_incremental::read_output(&output).unwrap();
    let last = bytes.len() - 1;
    bytes[last] ^= 1;
    std::thread::sleep(std::time::Duration::from_millis(20));
    std::fs::write(&output, &bytes).unwrap();
    let file = std::fs::File::options().write(true).open(&output).unwrap();
    file.set_modified(mtime).unwrap();
    drop(file);
    if cfg!(unix) {
        relink(&t, &[], Verdict::Full);
        relink(&t, &[], Verdict::Null);
    }
}

fn pack_archive<'a>(archive: &Path, members: impl IntoIterator<Item = &'a PathBuf>) -> bool {
    Command::new("llvm-ar").arg("rc").arg(archive).args(members).status().is_ok_and(|s| s.success())
}

#[test]
fn a_library_found_earlier_on_the_search_path_relinks() {
    let Some(mut t) = Relink::with_clang(&[]) else { return };
    t.add("value.c", VALUE_C, &["-O1", "-DVALUE=1"]);
    let main = t.compile("main.c", MAIN_C, &["-O1"]);
    for dir in ["first", "second"] {
        std::fs::create_dir(t.path(dir)).unwrap();
    }
    let archive = t.path("second/libmain.a");
    bald_test_support_host_tools::skip_unless!(pack_archive(&archive, [&main]), "skipping: llvm-ar unavailable");
    let search = [format!("-L{}", t.path("first").display()), format!("-L{}", t.path("second").display())];
    let args = [search[0].as_str(), search[1].as_str(), "-lmain"];
    relink(&t, &args, Verdict::Full);
    relink(&t, &args, Verdict::Null);
    std::fs::copy(&archive, t.path("first/libmain.a")).unwrap();
    relink(&t, &args, Verdict::Full);
    relink(&t, &args, Verdict::Null);
}

/// `calls` is zero-filled BSS, which no data segment holds.
const TABLE_C: &str = "int helper(int x);\nint table[4] = {TABLE};\nstatic int calls;\n\
    int value(int x) { calls += 0; return helper(x) + VALUE + table[x & 3] + calls; }\n";

fn table(value: u32, table: &str) -> Vec<String> {
    vec!["-O1".into(), format!("-DVALUE={value}"), format!("-DTABLE={table}")]
}

/// Function bodies and data payloads that keep their sizes are copied into
/// the output; their relocated fields keep the old output's bytes.
#[test]
fn same_size_code_and_data_edits_patch() {
    if skip() {
        return;
    }
    for flags in [&[][..], &["--gc-sections", "--strip-debug"], &["-g"]] {
        let (link_flags, cflags): (Vec<&str>, Vec<&str>) = flags.iter().partition(|flag| flag.starts_with("--"));
        let compile = |t: &Relink, value, data: &str| {
            let mut options = table(value, data);
            options.extend(cflags.iter().map(|flag| (*flag).to_owned()));
            // Changing a -D value must change only code/data, not a compiler
            // command line embedded in .debug_str. Keep DWARF itself enabled.
            if cflags.contains(&"-g") {
                options.push("-gno-record-command-line".into());
            }
            let options: Vec<&str> = options.iter().map(String::as_str).collect();
            t.compile("value.c", TABLE_C, &options);
        };
        let mut t = Relink::new(&link_flags);
        t.add("main.c", MAIN_C, &["-O1"]);
        compile(&t, 42, "1,2,3,4");
        t.inputs.push(t.path("value.o").to_string_lossy().into_owned());
        relink(&t, &[], Verdict::Full);
        compile(&t, 43, "1,2,3,4");
        relink(&t, &[], Verdict::Patch);
        assert_eq!(run(&t.path("out.wasm")).as_deref().unwrap_or("55"), "55");
        compile(&t, 43, "5,6,7,8");
        relink(&t, &[], Verdict::Patch);
        assert_eq!(run(&t.path("out.wasm")).as_deref().unwrap_or("59"), "59");
        relink(&t, &[], Verdict::Null);
    }
}

/// Archive members patch like loose objects, and a member the link left out
/// may change as long as it defines the same names.
#[test]
fn archive_members_patch() {
    let Some(mut t) = Relink::with_clang(&[]) else { return };
    t.add("main.c", MAIN_C, &["-O1"]);
    let unused = "int unused(int x) { return x + UNUSED; }\n";
    let value = t.compile("value.c", TABLE_C, &["-O1", "-DVALUE=1", "-DTABLE=1,2,3,4"]);
    let other = t.compile("unused.c", unused, &["-O1", "-DUNUSED=1"]);
    let archive = t.path("libvalue.a");
    // `rc` replaces members in place, keeping their order.
    let pack = || pack_archive(&archive, [&value, &other]);
    bald_test_support_host_tools::skip_unless!(pack(), "skipping: llvm-ar unavailable");
    t.inputs.push(archive.to_string_lossy().into_owned());
    relink(&t, &[], Verdict::Full);
    t.compile("value.c", TABLE_C, &["-O1", "-DVALUE=2", "-DTABLE=1,2,3,4"]);
    assert!(pack());
    relink(&t, &[], Verdict::Patch);
    t.compile("unused.c", unused, &["-O1", "-DUNUSED=2"]);
    assert!(pack());
    relink(&t, &[], Verdict::Patch);
    // The first patch must have saved the new member hash. Otherwise a
    // reversion looks unchanged and leaves VALUE=2 in the output.
    t.compile("value.c", TABLE_C, &["-O1", "-DVALUE=1", "-DTABLE=1,2,3,4"]);
    assert!(pack());
    relink(&t, &[], Verdict::Patch);
    // Now it defines another name, which could change what the link selects.
    t.compile("unused.c", "int unused2(int x) { return x; }\n", &["-O1"]);
    assert!(pack());
    relink(&t, &[], Verdict::Full);
}

/// Archive members are known by name and position, not by offset: a member
/// that changes size moves the ones after it without renaming them.
#[test]
fn archive_members_moved_by_an_earlier_member_patch() {
    let Some(mut t) = Relink::with_clang(&[]) else { return };
    t.add("main.c", MAIN_C, &["-O1"]);
    let unused = |body: &str| format!("int unused(int x) {{ {body} }}\n");
    let other = t.compile("unused.c", &unused("return x;"), &["-O1"]);
    let value = t.compile("value.c", TABLE_C, &["-O1", "-DVALUE=1", "-DTABLE=1,2,3,4"]);
    let archive = t.path("libvalue.a");
    let pack = || {
        let _ = std::fs::remove_file(&archive);
        pack_archive(&archive, [&other, &value])
    };
    bald_test_support_host_tools::skip_unless!(pack(), "skipping: llvm-ar unavailable");
    t.inputs.push(archive.to_string_lossy().into_owned());
    relink(&t, &[], Verdict::Full);
    // The unlinked first member grows; the linked one after it moves.
    t.compile("unused.c", &unused("int y = x * 3; return y * y + x / 7;"), &["-O1"]);
    t.compile("value.c", TABLE_C, &["-O1", "-DVALUE=2", "-DTABLE=1,2,3,4"]);
    assert!(pack());
    relink(&t, &[], Verdict::Patch);
}

/// Rehash content-derived IDs over patched output, including chained edits
/// and reversions. Every patch must match the normal writer byte for byte.
#[test]
fn content_build_ids_follow_patches() {
    for id in ["--build-id=fast", "--build-id=sha1", "--build-id=0x1234"] {
        let Some(t) = two_objects(&[id]) else { return };
        relink(&t, &[], Verdict::Full);
        relink(&t, &[], Verdict::Null);
        for value in [43, 44, 42, 43] {
            t.compile("value.c", VALUE_C, &["-O1", &format!("-DVALUE={value}")]);
            relink(&t, &[], Verdict::Patch);
            relink(&t, &[], Verdict::Null);
            if let Some(result) = run(&t.path("out.wasm")) {
                assert_eq!(result, (value + 10).to_string());
            }
        }
    }
}

/// Whether the image is incremental, which `BALD_INCREMENTAL` can decide
/// as well as a flag, keys the cache: a relink never keeps the other layout.
#[test]
fn the_incremental_layout_keys_the_cache() {
    let Some(t) = two_objects(&[]) else { return };
    for (first, second) in [("1", "0"), ("0", "1")] {
        let output = format!("env{first}.wasm");
        let link = |value| t.link_with_env(&output, &[], &[("BALD_INCREMENTAL", value)]);
        assert_eq!(verdict(&link(first)), Verdict::Full);
        assert_eq!(verdict(&link(second)), Verdict::Full);
        // A scratch output of the same name, which names the module.
        let fresh = format!("scratch/{output}");
        assert_eq!(verdict(&t.link_with_env(&fresh, &[], &[("BALD_INCREMENTAL", second)])), Verdict::Full);
        let read = |name: &str| std::fs::read(t.path(name)).unwrap();
        assert!(read(&output) == read(&fresh), "BALD_INCREMENTAL={second} after {first}");
    }
}

/// A PIC module's data sits at `__memory_base`, in one segment.
#[test]
fn pic_code_and_data_patch() {
    if skip() {
        return;
    }
    for output in ["--shared", "-pie"] {
        let mut t = Relink::new(&["--experimental-pic", output]);
        let pic = |value, data: &str| {
            let mut options = table(value, data);
            options.push("-fPIC".into());
            options
        };
        let options = pic(1, "1,2,3,4");
        let options: Vec<&str> = options.iter().map(String::as_str).collect();
        t.add("value.c", TABLE_C, &options);
        t.add("main.c", MAIN_C, &["-O1", "-fPIC"]);
        relink(&t, &[], Verdict::Full);
        let options = pic(2, "5,6,7,8");
        let options: Vec<&str> = options.iter().map(String::as_str).collect();
        t.compile("value.c", TABLE_C, &options);
        relink(&t, &[], Verdict::Patch);
    }
}

const GROW_C: &str = "int helper(int x);\n\
    int value(int x) { int a = helper(x) + 40; GROW return a; }\n";

fn grow(t: &Relink, steps: &str) {
    let source = GROW_C.replace("GROW", steps);
    t.compile("value.c", &source, &["-O1"]);
}

/// Under `--incremental` bodies retain their function indices across both
/// in-slot edits and CODE reflow into a larger canonical slot.
#[test]
fn incremental_bodies_grow_and_shrink_in_place() {
    let Some(mut t) = Relink::with_clang(&["--incremental"]) else { return };
    t.add("main.c", MAIN_C, &["-O1"]);
    grow(&t, "");
    t.inputs.push(t.path("value.o").to_string_lossy().into_owned());
    relink(&t, &[], Verdict::Full);
    grow(&t, "a += x;");
    relink(&t, &[], Verdict::Patch);
    assert_eq!(run(&t.path("out.wasm")).as_deref().unwrap_or("55"), "55");
    grow(&t, "");
    relink(&t, &[], Verdict::Patch);
    // A new canonical slot reframes CODE and moves following data safely.
    grow(&t, &"a = a * 3 + x;".repeat(12));
    relink(&t, &[], Verdict::Patch);
    relink(&t, &[], Verdict::Null);
    // A named cache can also reframe unpadded bodies without --incremental.
    let mut t = Relink::new(&[]);
    t.add("main.c", MAIN_C, &["-O1"]);
    grow(&t, "");
    t.inputs.push(t.path("value.o").to_string_lossy().into_owned());
    relink(&t, &[], Verdict::Full);
    grow(&t, "a += x;");
    relink(&t, &[], Verdict::Patch);
}

/// A plain link of objects with debug information is incremental by default
/// and keeps a cache (in the user cache) from the second link of its output on;
/// one of objects without, or
/// with `--no-incremental`, keeps none, so a one-off link pays nothing and
/// leaves no cache.
#[test]
fn only_incremental_links_keep_a_cache() {
    if skip() {
        return;
    }
    for debug in [false, true] {
        let mut t = Relink::new(&[]);
        let cflags: &[&str] = if debug { &["-O1", "-g"] } else { &["-O1"] };
        t.add("value.c", VALUE_C, &[cflags, &["-DVALUE=42"]].concat());
        t.add("main.c", MAIN_C, cflags);
        let names = |stem: &str, flags: &[&str]| {
            let mut verdicts = Vec::new();
            for _ in 0..3 {
                let out = Command::new(bald_test_support_base::bald_executable())
                    .env_remove("BALD_CACHE")
                    .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL")
                    .args(["-flavor", "wasm", "--stats", "--no-entry", "-o"])
                    .arg(t.path(&format!("{stem}.wasm")))
                    .args(flags)
                    .args(&t.inputs)
                    .output()
                    .unwrap();
                verdicts.push(verdict(&out));
            }
            let mut names: Vec<_> = std::fs::read_dir(t.dir.path())
                .unwrap()
                .map(|entry| entry.unwrap().file_name().into_string().unwrap())
                .filter(|name| name.starts_with(&format!("{stem}.")))
                .collect();
            names.sort();
            (verdicts, names)
        };
        let (verdicts, kept) = names("full", &["--no-incremental"]);
        assert_eq!(verdicts, [Verdict::Full; 3]);
        assert_eq!(kept, ["full.wasm"]);
        let (verdicts, kept) = names("default", &[]);
        assert_eq!(verdicts[..2], [Verdict::Full, Verdict::Full]);
        // Nothing beside the output either way: the cache is in the user's.
        assert_eq!(kept, ["default.wasm"]);
        let cache = bald_test_support_base::elf_core::default_cache_dir(&t.path("default.wasm"))
            .join("default.wasm.bald-cache");
        if debug {
            assert_ne!(verdicts[2], Verdict::Full, "an unchanged default relink reuses its cache");
            assert!(cache.is_file(), "{}", cache.display());
        } else {
            assert_eq!(verdicts[2], Verdict::Full);
            assert!(!cache.exists(), "{}", cache.display());
        }
    }
}

/// An output that no patch can use gets no room for one: its first link writes what `--no-incremental` does, and so
/// does every link of an output that the build rewrites (Emscripten) or that has a new name each time
/// (`wasm-component-ld`). One left alone gets the room at its second link, and its third is patched.
#[test]
fn only_outputs_left_alone_get_room_for_patches() {
    if skip() {
        return;
    }
    let mut t = Relink::new(&[]);
    let value = |value: u32| ["-O1".to_owned(), "-g".to_owned(), format!("-DVALUE={value}")];
    let compile = |t: &Relink, n: u32| {
        let flags = value(n);
        t.compile("value.c", VALUE_C, &flags.each_ref().map(String::as_str));
    };
    t.add("value.c", VALUE_C, &["-O1", "-g", "-DVALUE=1"]);
    t.add("main.c", MAIN_C, &["-O1", "-g"]);
    // Each in a directory of its own, as the module's name is the output's.
    let link = |t: &Relink, directory: &str, flags: &[&str]| {
        let output = t.path(directory).join("out.wasm");
        std::fs::create_dir_all(t.path(directory)).unwrap();
        let out = Command::new(bald_test_support_base::bald_executable())
            .env_remove("BALD_CACHE")
            .env_remove("BALD_INCREMENTAL")
            .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL")
            .args(["-flavor", "wasm", "--stats", "--no-entry", "-o"])
            .arg(&output)
            .args(flags)
            .args(&t.inputs)
            .output()
            .unwrap();
        (verdict(&out), std::fs::read(output).unwrap())
    };
    let plain = |t: &Relink| link(t, "plain", &["--no-incremental"]).1;
    let rewrite = |t: &Relink, directory: &str| {
        let output = t.path(directory).join("out.wasm");
        let bytes = std::fs::read(&output).unwrap();
        std::fs::remove_file(&output).unwrap();
        // The new file can get the old one's inode. Its times tell them apart once the kernel's clock has ticked.
        std::thread::sleep(std::time::Duration::from_millis(20));
        std::fs::write(output, bytes).unwrap();
    };
    for n in 1..4 {
        compile(&t, n);
        let expected = plain(&t);
        assert_eq!(link(&t, "rewritten", &[]), (Verdict::Full, expected.clone()), "link {n}");
        rewrite(&t, "rewritten");
        assert_eq!(link(&t, &format!("new{n}"), &[]), (Verdict::Full, expected.clone()), "link {n}");
        let (how, bytes) = link(&t, "kept", &[]);
        assert_eq!(how, if n < 3 { Verdict::Full } else { Verdict::Patch }, "link {n}");
        assert_eq!(bytes == expected, n == 1, "link {n}");
    }
    // An output rewritten after links that did prepare loses its room again.
    rewrite(&t, "kept");
    assert_eq!(link(&t, "kept", &[]), (Verdict::Full, plain(&t)));
    // Asked for, the first link has it; and with nowhere for a cache, none does.
    assert_ne!(link(&t, "asked", &["--incremental"]).1, plain(&t));
    for _ in 0..2 {
        assert_eq!(link(&t, "uncached", &["--cache=0"]), (Verdict::Full, plain(&t)));
    }
}

/// A patch writes the output in place; another name for the same file
/// would see it change, so such outputs relink in full and are replaced.
#[cfg(unix)]
#[test]
fn shared_outputs_relink_in_full() {
    let Some(t) = two_objects(&[]) else { return };
    relink(&t, &[], Verdict::Full);
    std::fs::hard_link(t.path("out.wasm"), t.path("deployed.wasm")).unwrap();
    let deployed = std::fs::read(t.path("deployed.wasm")).unwrap();
    t.compile("value.c", VALUE_C, &["-O1", "-DVALUE=43"]);
    relink(&t, &[], Verdict::Full);
    assert_eq!(std::fs::read(t.path("deployed.wasm")).unwrap(), deployed);
    // The full link replaced the file, so it is no longer shared.
    t.compile("value.c", VALUE_C, &["-O1", "-DVALUE=44"]);
    relink(&t, &[], Verdict::Patch);
}

/// An object given twice links as two objects with one name; a placement
/// cannot say which copy it belongs to, so a change relinks in full.
#[test]
fn inputs_given_twice_relink_in_full() {
    let Some(mut t) = Relink::with_clang(&["--allow-multiple-definition"]) else { return };
    t.add("main.c", MAIN_C, &["-O1"]);
    t.add("value.c", VALUE_C, &["-O1", "-DVALUE=42"]);
    let value = t.inputs[1].clone();
    t.inputs.push(value);
    relink(&t, &[], Verdict::Full);
    t.compile("value.c", VALUE_C, &["-O1", "-DVALUE=43"]);
    relink(&t, &[], Verdict::Full);
}

/// `--emit-relocs` lists each relocation's output offset, so a body may
/// change only where its relocations stay put.
#[test]
fn emitted_relocations_follow_their_moved_fields() {
    let Some(mut t) = Relink::with_clang(&["--incremental", "--emit-relocs"]) else { return };
    t.add("main.c", MAIN_C, &["-O1"]);
    grow(&t, "");
    t.inputs.push(t.path("value.o").to_string_lossy().into_owned());
    relink(&t, &[], Verdict::Full);
    // Growth before the call moves its relocation.
    let moved = GROW_C.replace("helper(x) + 40", "helper(x * 3) + 40");
    t.compile("value.c", &moved.replace("GROW", "a ^= 5;"), &["-O1"]);
    relink(&t, &[], Verdict::Patch);
    // Growth after it does not.
    t.compile("value.c", &moved.replace("GROW", "a ^= 5; a ^= 7;"), &["-O1"]);
    relink(&t, &[], Verdict::Patch);
}

/// A FIFO output is written through; with the cache on, the link must not
/// reopen it afterwards to prove or snapshot it, which would block forever.
#[cfg(unix)]
#[test]
fn cached_links_to_a_fifo_finish() {
    let Some(t) = two_objects(&[]) else { return };
    let fifo = t.path("out.pipe");
    bald_test_support_host_tools::skip_unless!(
        Command::new("mkfifo").arg(&fifo).status().is_ok_and(|status| status.success()),
        "skipping: mkfifo unavailable"
    );
    for _ in 0..2 {
        let reader = std::thread::spawn({
            let fifo = fifo.clone();
            move || std::fs::read(fifo).unwrap()
        });
        let mut child = Command::new(bald_test_support_base::bald_executable())
            .env("BALD_CACHE", t.path("pipe.cache"))
            .args(["-flavor", "wasm", "--no-entry", "-o"])
            .arg(&fifo)
            .args(&t.inputs)
            .spawn()
            .unwrap();
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(60);
        let status = loop {
            if let Some(status) = child.try_wait().unwrap() {
                break status;
            }
            if std::time::Instant::now() > deadline {
                let _ = child.kill();
                panic!("link to a FIFO hung");
            }
            std::thread::sleep(std::time::Duration::from_millis(20));
        };
        assert!(status.success());
        assert!(reader.join().unwrap().starts_with(b"\0asm"));
    }
}

/// Like wasm-ld, every output is created 0777 less the umask, scratch,
/// cached and relocatable alike, replacing an older mode.
#[cfg(unix)]
#[test]
fn outputs_take_executable_mode_less_umask() {
    use std::os::unix::fs::PermissionsExt;
    let Some(t) = two_objects(&[]) else { return };
    std::fs::write(t.path("old.wasm"), b"").unwrap();
    std::fs::set_permissions(t.path("old.wasm"), std::fs::Permissions::from_mode(0o644)).unwrap();
    for (umask, want) in [("002", 0o775), ("022", 0o755), ("077", 0o700)] {
        for (output, cache, extra) in [
            ("plain", "0", "--no-entry"),
            ("old.wasm", "0", "--no-entry"),
            ("cached.wasm", "mode-cache", "--no-entry"),
            ("partial.o", "0", "-r"),
        ] {
            let out = t.path(output);
            let _ = std::fs::remove_file(t.path("cached"));
            if output != "old.wasm" {
                let _ = std::fs::remove_file(&out);
            }
            let status = Command::new("sh")
                .arg("-c")
                .arg(format!("umask {umask} && exec \"$@\""))
                .arg("sh")
                .arg(bald_test_support_base::bald_executable())
                .args(["-flavor", "wasm", extra, "-o"])
                .arg(&out)
                .args(&t.inputs)
                .env("BALD_CACHE", if cache == "0" { "0".into() } else { t.path(cache) })
                .status()
                .unwrap();
            assert!(status.success());
            let mode = std::fs::metadata(&out).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode, want, "{output} under umask {umask}");
        }
    }
}

/// On a filesystem with coarse times the cache records the output's digest,
/// which full links and patches take from the bytes they wrote rather than
/// read back: the untouched output null-links against it, and an edit
/// within the tick, which moves no time, relinks. Skipped without FUSE.
#[cfg(unix)]
#[test]
fn coarse_times_prove_the_output_by_the_digest_it_was_written_with() {
    if skip() {
        return;
    }
    let Some(mount) = bald_test_support_coarse_mount::CoarseMount::new() else {
        return;
    };
    let mut t = Relink { dir: tempfile::tempdir_in(mount.path()).unwrap(), inputs: Vec::new(), flags: Vec::new() };
    t.add("value.c", VALUE_C, &["-O1", "-DVALUE=42"]);
    t.add("main.c", MAIN_C, &["-O1"]);
    let output = t.path("out.wasm");
    let flip_last_byte = || {
        let bytes = bald_test_support_incremental::read_output(&output).unwrap();
        let last = bytes.len() - 1;
        let file = std::fs::File::options().write(true).open(&output).unwrap();
        std::os::unix::fs::FileExt::write_all_at(&file, &[bytes[last] ^ 1], last as u64).unwrap();
    };
    bald_test_support_coarse_mount::CoarseMount::start_of_second();
    relink(&t, &[], Verdict::Full);
    flip_last_byte();
    relink(&t, &[], Verdict::Full);
    relink(&t, &[], Verdict::Null);
    bald_test_support_coarse_mount::CoarseMount::start_of_second();
    t.compile("value.c", VALUE_C, &["-O1", "-DVALUE=7"]);
    relink(&t, &[], Verdict::Patch);
    relink(&t, &[], Verdict::Null);
    flip_last_byte();
    relink(&t, &[], Verdict::Full);
}

#[test]
fn resized_bodies_refresh_build_ids_and_following_data_offsets() {
    if skip() {
        return;
    }
    for id in ["--build-id=fast", "--build-id=sha1"] {
        let mut t = Relink::new(&["--incremental", id]);
        t.add("value.c", &GROW_C.replace("GROW", ""), &["-O1"]);
        t.add("main.c", MAIN_C, &["-O1"]);
        t.add("data.c", "volatile int table[3] = {1, 2, 3};", &["-O1"]);
        relink(&t, &[], Verdict::Full);
        for count in [12, 40, 1, 0, 20, 0] {
            grow(&t, &"a = a * 3 + x;".repeat(count));
            let helper = format!("int a = x * 2; {} return a;", "a = a * 3 + x;".repeat(count / 2));
            t.compile("main.c", &MAIN_C.replace("return x * 2;", &helper), &["-O1"]);
            t.compile("data.c", &format!("volatile int table[3] = {{{}, 2, 3}};", count + 1), &["-O1"]);
            relink(&t, &[], Verdict::Patch);
            relink(&t, &[], Verdict::Null);
        }
    }
}

#[test]
fn relocatable_wasm_relinks_keep_relocation_records_valid() {
    let Some(t) = two_objects(&["-r"]) else { return };
    relink(&t, &[], Verdict::Full);
    for value in [43, 44, 42] {
        t.compile("value.c", VALUE_C, &["-O1", &format!("-DVALUE={value}")]);
        relink(&t, &[], Verdict::Patch);
        relink(&t, &[], Verdict::Null);
    }
}

// Let the assembler expand the padding. A 12,000-instruction C inline-asm string
// takes seconds for Clang to parse before the assembler sees it.
fn inline_nops(count: usize) -> String {
    format!("__asm__ volatile(\".rept {count}\\nnop\\n.endr\");")
}

#[test]
fn maps_follow_code_reframing_and_are_retained_after_resizing() {
    let Some(mut t) = Relink::with_clang(&["--incremental", "--build-id=sha1", "--export=table"]) else { return };
    // Volatile asm prevents LLVM from folding an arithmetic growth fixture
    // back into a few operations. This crosses body and CODE LEB boundaries.
    t.add("value.c", &GROW_C.replace("GROW", &inline_nops(0)), &["-O1"]);
    t.add("main.c", &MAIN_C.replace("return x * 2;", &format!("{} return x * 2;", inline_nops(0))), &["-O1"]);
    t.add("data.c", "volatile int table[3] = {1, 2, 3};", &["-O1"]);
    let map = t.path("actual.map");
    let flag = format!("--Map={}", map.display());
    let scratch = format!("--Map={}", t.path("scratch.map").display());
    assert_eq!(verdict(&t.link("out.wasm", &[&flag])), Verdict::Full);
    let initial_image = bald_test_support_incremental::read_output(t.path("out.wasm")).unwrap();
    let node = Command::new("node").arg("--version").output().is_ok_and(|o| o.status.success());
    if !node {
        eprintln!("skipping: Node unavailable for the optional Wasm execution check");
    }
    for count in [1, 80, 160, 0, 12_000, 0] {
        grow(&t, &inline_nops(count));
        let helper = format!("{} return x * 2;", inline_nops(count / 2));
        t.compile("main.c", &MAIN_C.replace("return x * 2;", &helper), &["-O1"]);
        t.compile("data.c", &format!("volatile int table[3] = {{{}, 2, 3}};", count + 1), &["-O1"]);
        assert_eq!(verdict(&t.link("out.wasm", &[&flag])), Verdict::Patch);
        let written = std::fs::read(&map).unwrap();
        let image = bald_test_support_incremental::read_output(t.path("out.wasm")).unwrap();
        if count == 12_000 {
            assert!(image.len() > initial_image.len() + 12_000);
        }
        if count == 0 {
            assert_eq!(image, initial_image);
        }
        if node {
            assert_eq!(run(&t.path("out.wasm")).as_deref(), Some("50"));
        }
        assert_eq!(verdict(&t.link("scratch/out.wasm", &[&scratch])), Verdict::Full);
        assert_eq!(
            bald_test_support_incremental::read_output(t.path("out.wasm")).unwrap(),
            bald_test_support_incremental::read_output(t.path("scratch/out.wasm")).unwrap()
        );
        assert_eq!(written, std::fs::read(t.path("scratch.map")).unwrap());
        std::fs::remove_file(&map).unwrap();
        assert_eq!(verdict(&t.link("out.wasm", &[&flag])), Verdict::Null);
        assert_eq!(std::fs::read(&map).unwrap(), written);
    }
}

#[test]
fn emitted_and_partial_relocations_follow_reframed_code_and_moved_fields() {
    if skip() {
        return;
    }
    for options in [vec!["--incremental", "--emit-relocs", "--build-id=sha1"], vec!["-r"], vec![]] {
        let mut t = Relink::new(&options);
        let source =
            |count| format!("int helper(int); int value(int x) {{ {} return helper(x) + 40; }}", inline_nops(count));
        t.add("value.c", &source(0), &["-O1"]);
        t.add("main.c", MAIN_C, &["-O1"]);
        let map = t.path("actual.map");
        let actual = format!("--Map={}", map.display());
        let scratch = format!("--Map={}", t.path("scratch.map").display());
        let check = |count, want| {
            let out = t.link("out.wasm", &[&actual]);
            assert_eq!(verdict(&out), want, "{options:?}, {count} nops: {}", String::from_utf8_lossy(&out.stderr));
        };
        check(0, Verdict::Full);
        for count in [1, 80, 160, 0, 12_000, 0] {
            t.compile("value.c", &source(count), &["-O1"]);
            check(count, Verdict::Patch);
            assert_eq!(verdict(&t.link("scratch/out.wasm", &[&scratch])), Verdict::Full);
            assert_eq!(
                bald_test_support_incremental::read_output(t.path("out.wasm")).unwrap(),
                bald_test_support_incremental::read_output(t.path("scratch/out.wasm")).unwrap()
            );
            let expected = std::fs::read(t.path("scratch.map")).unwrap();
            assert_eq!(std::fs::read(&map).unwrap(), expected);
            std::fs::remove_file(&map).unwrap();
            check(count, Verdict::Null);
            assert_eq!(std::fs::read(&map).unwrap(), expected);
            if options.contains(&"-r") {
                let out = Command::new(bald_test_support_base::bald_executable())
                    .args(["-flavor", "wasm", "--no-entry", "-o"])
                    .arg(t.path("linked.wasm"))
                    .arg(t.path("out.wasm"))
                    .env("BALD_CACHE", "0")
                    .output()
                    .unwrap();
                assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
            }
        }
    }
}

#[test]
fn structural_replans_reuse_bindings_and_rebuild_current_metadata() {
    let Some(mut t) = Relink::with_clang(&["--incremental", "--emit-relocs", "--build-id=sha1"]) else { return };
    t.add("anchor.c", "__attribute__((noinline)) int fixed(int x){return x+1;} __attribute__((export_name(\"anchor\"))) int anchor(int x){return fixed(x)+2;}", &["-O1", "-g"]);
    let source = |added: bool, size: usize, call: bool| {
        format!(
            "int helper(int); volatile int table[{size}]={{1,2}}; {} int value(int x){{return helper(x)+40+table[x&1]{};}}",
            if added { "__attribute__((export_name(\"added\"))) int added(int x){return x+3;}" } else { "" },
            if call { "+added(x)" } else { "" }
        )
    };
    t.add("value.c", &source(false, 2, false), &["-O1", "-g"]);
    t.add("main.c", MAIN_C, &["-O1", "-g"]);
    relink(&t, &[], Verdict::Full);
    for (added, size, call) in [(true, 2, false), (true, 16, true), (false, 16, false), (false, 2, false)] {
        t.compile("value.c", &source(added, size, call), &["-O1", "-g"]);
        let output = t.link("out.wasm", &[]);
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        assert_eq!(verdict(&t.link("scratch/out.wasm", &[])), Verdict::Full);
        assert_eq!(
            bald_test_support_incremental::read_output(t.path("out.wasm")).unwrap(),
            bald_test_support_incremental::read_output(t.path("scratch/out.wasm")).unwrap()
        );
        assert_eq!(
            run(&t.path("out.wasm")).as_deref().unwrap_or(if call { "60" } else { "52" }),
            if call { "60" } else { "52" }
        );
    }
}

fn wasm_section(bytes: &[u8], id: u8) -> &[u8] {
    let mut input = bald_wasm_binary::binary::Reader::new(&bytes[8..]);
    while !input.done() {
        let kind = input.byte().unwrap();
        let len = input.u32().unwrap();
        let payload = input.take(len as usize).unwrap();
        if kind == id {
            return payload;
        }
    }
    panic!("missing Wasm section {id}")
}

fn named_function_offset(bytes: &[u8], name: &str) -> usize {
    use bald_wasm_binary::binary::Reader;
    let mut input = Reader::new(&bytes[8..]);
    while !input.done() {
        let kind = input.byte().unwrap();
        let payload = input.blob().unwrap();
        if kind != 0 {
            continue;
        }
        let mut custom = Reader::new(payload);
        if custom.name_ref().unwrap() != "name" {
            continue;
        }
        while !custom.done() {
            let kind = custom.byte().unwrap();
            let payload = custom.blob().unwrap();
            if kind != 1 {
                continue;
            }
            let mut names = Reader::new(payload);
            for _ in 0..names.u32().unwrap() {
                let index = names.u32().unwrap();
                if names.name_ref().unwrap() != name {
                    continue;
                }
                let mut code = Reader::new(wasm_section(bytes, 10));
                assert!(index < code.u32().unwrap()); // Every fixture function is defined locally.
                for _ in 0..index {
                    code.blob().unwrap();
                }
                code.u32().unwrap(); // Body size precedes the function-offset coordinate.
                return code.pos;
            }
        }
    }
    panic!("missing function name {name}")
}

/// Emit the function-offset form, which LLVM's assembler emits only in custom
/// sections. Other producers may use it in ordinary data too.
fn function_offset_data(path: &Path, wide: bool) {
    use bald_wasm_binary::binary::{Reader, section};
    let bytes = std::fs::read(path).unwrap();
    let mut input = Reader::new(&bytes[8..]);
    let mut output = bytes[..8].to_vec();
    let mut changed = false;
    while !input.done() {
        let kind = input.byte().unwrap();
        let len = input.u32().unwrap();
        let mut payload = input.take(len as usize).unwrap().to_vec();
        if kind == 0 {
            let mut custom = Reader::new(&payload);
            let len = custom.u32().unwrap();
            if custom.take(len as usize).unwrap() == b"reloc.DATA" {
                custom.u32().unwrap(); // target section
                assert_eq!(custom.u32().unwrap(), 1);
                let at = custom.pos;
                assert_eq!(custom.byte().unwrap(), if wide { 19 } else { 2 });
                payload[at] = if wide { 22 } else { 8 };
                payload.push(0); // signed addend
                changed = true;
            }
        }
        section(&mut output, kind, &payload);
    }
    assert!(changed);
    std::fs::write(path, output).unwrap();
}

#[test]
fn resized_code_keeps_function_offsets_in_unchanged_data_current() {
    if skip() {
        return;
    }
    let grow_source = ".functype grow () -> ()\n.section .text.grow,\"\",@\n.globl grow\n.type grow,@function\ngrow:\n.functype grow () -> ()\nGROW\nend_function\n";
    let source = r#"
.functype grow () -> ()
.section .text.target,"",@
.globl target
.type target,@function
target:
.functype target () -> (i32)
i32.const 7
end_function
.section .text.run,"",@
.globl run
.type run,@function
run:
.functype run () -> (i32)
call grow
i32.const ptr
i32.load 0
end_function
.section .data.ptr,"",@
.globl ptr
.type ptr,@object
ptr:
.int32 target
.size ptr,4
"#;
    for (wide, mode, tls) in [false, true].into_iter().flat_map(|wide| {
        ["", "--emit-relocs", "-r", "--shared-memory"]
            .into_iter()
            .flat_map(move |mode| [false, true].map(move |tls| (wide, mode, tls)))
    }) {
        let mut flags = vec!["--incremental", "--export=run", "--no-gc-sections"];
        if !mode.is_empty() {
            flags.push(mode);
        }
        if tls || mode == "--shared-memory" {
            flags.push("--extra-features=atomics,bulk-memory");
        }
        if mode == "--shared-memory" {
            flags.push("--max-memory=131072");
        }
        let mut t = Relink::new(&flags);
        t.add("grow.s", &grow_source.replace("GROW", ""), &[]);
        let source = if tls {
            source.replace(".section .data.ptr,\"\",@", ".section .tdata.ptr,\"T\",@")
        } else {
            source.into()
        };
        t.add(
            "offsets.s",
            &if wide {
                source.replace(".int32 target", ".int64 target").replace(".size ptr,4", ".size ptr,8")
            } else {
                source
            },
            &[],
        );
        function_offset_data(&t.path("offsets.o"), wide);
        relink(&t, &[], Verdict::Full);
        // The reference-bearing object never changes. A small edit fits the
        // same slot and must retain the fast patch path.
        t.compile("grow.s", &grow_source.replace("GROW", "nop"), &[]);
        let small = t.link("out.wasm", &[]);
        assert_eq!(
            verdict(&small),
            Verdict::Patch,
            "mode={mode} wide={wide} tls={tls}: {}",
            String::from_utf8_lossy(&small.stderr)
        );
        relink(&t, &[], Verdict::Null);
        for count in [100, 1, 512, 0] {
            t.compile("grow.s", &grow_source.replace("GROW", &"nop\n".repeat(count)), &[]);
            let linked = t.link("out.wasm", &[]);
            verdict(&linked);
            let image = bald_test_support_incremental::read_output(t.path("out.wasm")).unwrap();
            if !tls
                && mode != "-r"
                && mode != "--shared-memory"
                && Command::new("node").arg("--version").output().is_ok()
            {
                let expected = named_function_offset(&image, "target");
                assert_eq!(run(&t.path("out.wasm")), Some(expected.to_string()));
            }
            relink(&t, &[], Verdict::Null); // compare cached output with a scratch link
            assert_eq!(verdict(&linked), Verdict::Patch, "mode={mode} wide={wide} tls={tls} count={count}");
        }
    }
}

/// A valid reference-types object: the unused first function forces index
/// remapping, and the declarative segment permits ref.func in run's body.
fn reference_types_object(reference: bool) -> Vec<u8> {
    use bald_wasm_binary::binary::{blob, name, section, uint};
    let mut output = b"\0asm\x01\0\0\0".to_vec();
    section(&mut output, 1, &[1, 0x60, 0, 1, 0x7f]);
    section(&mut output, 3, &[3, 0, 0, 0]);
    let mut exports = vec![1];
    name(&mut exports, "run");
    exports.extend([0, 1]);
    section(&mut output, 7, &exports);
    section(&mut output, 9, &[1, 3, 0, 1, 2]);
    let mut code = vec![3];
    blob(&mut code, &[0, 0x41, 1, 0x0b]);
    let mut body = vec![0, if reference { 0xd2 } else { 0x10 }, 0x82, 0x80, 0x80, 0x80, 0];
    if reference {
        body.push(0xd1); // ref.is_null -> 0
    }
    body.push(0x0b);
    uint(&mut code, body.len() as u32);
    let operand = code.len() as u32 + 2;
    code.extend(body);
    blob(&mut code, &[0, 0x41, 42, 0x0b]);
    section(&mut output, 10, &code);
    let mut symbols = vec![3];
    for (i, label) in ["unused", "run", "target"].into_iter().enumerate() {
        symbols.extend([0, 0, i as u8]);
        name(&mut symbols, label);
    }
    let mut linking = Vec::new();
    name(&mut linking, "linking");
    linking.push(2);
    section(&mut linking, 8, &symbols);
    section(&mut output, 0, &linking);
    let mut relocs = Vec::new();
    name(&mut relocs, "reloc.CODE");
    relocs.extend([4, 1, 0]);
    uint(&mut relocs, operand);
    relocs.push(2);
    section(&mut output, 0, &relocs);
    let mut features = Vec::new();
    name(&mut features, "target_features");
    features.extend([1, b'+']);
    name(&mut features, "reference-types");
    section(&mut output, 0, &features);
    output
}

#[test]
fn reference_types_functions_remain_declared_after_final_and_partial_links() {
    if Command::new("node").arg("--version").output().is_err() {
        eprintln!("skipping: Node unavailable for reference-types validation");
        return;
    }
    for partial in [false, true] {
        let mut t = Relink::new(&[]);
        let object = t.path("reference.o");
        std::fs::write(&object, reference_types_object(true)).unwrap();
        assert_eq!(run(&object).as_deref(), Some("0"), "input object must run");
        t.inputs.push(object.to_string_lossy().into_owned());
        if partial {
            let linked = t.link("partial.o", &["-r"]);
            verdict(&linked);
            let path = t.path("partial.o");
            assert_eq!(run(&path).as_deref(), Some("0"));
            t.inputs = vec![path.to_string_lossy().into_owned()];
        }
        relink(&t, &[], Verdict::Full);
        assert_eq!(run(&t.path("out.wasm")).as_deref(), Some("0"));
    }
}

#[test]
fn reference_types_code_edits_refresh_function_declarations() {
    if Command::new("node").arg("--version").output().is_err() {
        eprintln!("skipping: Node unavailable for reference-types validation");
        return;
    }
    let mut t = Relink::new(&["--incremental"]);
    let object = t.path("reference.o");
    std::fs::write(&object, reference_types_object(false)).unwrap();
    t.inputs.push(object.to_string_lossy().into_owned());
    relink(&t, &[], Verdict::Full);
    assert_eq!(run(&t.path("out.wasm")).as_deref(), Some("42"));
    for reference in [true, false, true] {
        std::fs::write(&object, reference_types_object(reference)).unwrap();
        assert_eq!(run(&object).as_deref(), Some(if reference { "0" } else { "42" }));
        let linked = t.link("out.wasm", &[]);
        verdict(&linked);
        assert_eq!(run(&t.path("out.wasm")).as_deref(), Some(if reference { "0" } else { "42" }));
        relink(&t, &[], Verdict::Null);
    }
}

/// Snapshot hash collection must keep linked and unlinked members in order
/// once enough archive bytes activate multiple hash workers.
#[test]
fn large_archive_hashes_keep_member_order_through_edits() {
    let Some(mut t) = Relink::with_clang(&[]) else { return };
    t.add("main.c", MAIN_C, &["-O1"]);
    let value = t.compile("value.c", VALUE_C, &["-O1", "-DVALUE=42"]);
    let source = |index: usize, byte: u8| {
        format!(
            "const unsigned char pad_{index}[1048576] = {{{byte}}};\n\
             int unused_{index}(void) {{ return pad_{index}[0]; }}\n"
        )
    };
    let padding: Vec<_> = (0..17).map(|i| t.compile(&format!("padding{i}.c"), &source(i, 1), &["-O1"])).collect();
    let archive_bytes: u64 = padding.iter().map(|p| std::fs::metadata(p).unwrap().len()).sum();
    assert!(archive_bytes >= 16 << 20);
    let archive = t.path("libvalue.a");
    let pack = || pack_archive(&archive, std::iter::once(&value).chain(&padding));
    bald_test_support_host_tools::skip_unless!(pack(), "skipping: llvm-ar unavailable");
    t.inputs.push(archive.to_string_lossy().into_owned());
    relink(&t, &[], Verdict::Full);
    relink(&t, &[], Verdict::Null);
    t.compile("value.c", VALUE_C, &["-O1", "-DVALUE=43"]);
    assert!(pack());
    relink(&t, &[], Verdict::Patch);
    if let Some(value) = run(&t.path("out.wasm")) {
        assert_eq!(value, "53");
    }
    t.compile("padding0.c", &source(0, 2), &["-O1"]);
    assert!(pack());
    relink(&t, &[], Verdict::Patch);
}

/// A crash after a patch wrote everything but the final output identity
/// (`BALD_INTERNAL_TEST_COMMIT_CRASH`) must leave a cache no relink trusts:
/// the next link is full and matches a scratch link.
#[cfg(unix)]
#[test]
fn a_crash_before_the_commit_marker_forces_a_full_link() {
    let Some(t) = two_objects(&[]) else { return };
    relink(&t, &[], Verdict::Full);
    t.compile("value.c", VALUE_C, &["-O1", "-DVALUE=7"]);
    relink(&t, &[], Verdict::Patch);
    t.compile("value.c", VALUE_C, &["-O1", "-DVALUE=1000"]);
    let crashed = t.link_with_env("out.wasm", &[], &[("BALD_INTERNAL_TEST_COMMIT_CRASH", "1")]);
    assert_eq!(
        crashed.status.code(),
        Some(128 + libc::SIGABRT),
        "the patch did not reach its commit: {}",
        String::from_utf8_lossy(&crashed.stderr)
    );
    relink(&t, &[], Verdict::Full);
    relink(&t, &[], Verdict::Null);
}

/// An `--incremental` image keeps room for a re-placing patch after CODE,
/// DATA and each debug section, in custom sections that hold zeros: the
/// module runs as one without them, and patches leave it as a full link
/// of their objects writes it.
#[test]
fn incremental_images_reserve_room_after_code_data_and_debug_sections() {
    let Some(mut t) = Relink::with_clang(&["--incremental"]) else { return };
    t.add("value.c", &VALUE_C.replace("VALUE", "8"), &["-O1", "-g"]);
    t.add("main.c", MAIN_C, &["-O1", "-g"]);
    relink(&t, &[], Verdict::Full);
    let image = bald_test_support_incremental::read_output(t.path("out.wasm")).unwrap();
    let mut at = 8;
    let mut order = Vec::new();
    let uleb = |at: &mut usize| {
        let (mut value, mut shift) = (0usize, 0);
        loop {
            let byte = image[*at];
            *at += 1;
            value |= usize::from(byte & 0x7f) << shift;
            if byte & 0x80 == 0 {
                return value;
            }
            shift += 7;
        }
    };
    while at < image.len() {
        let id = image[at];
        at += 1;
        let size = uleb(&mut at);
        let end = at + size;
        let label = match id {
            0 => {
                let len = uleb(&mut at);
                let name = String::from_utf8(image[at..at + len].to_vec()).unwrap();
                if name == "bald.room" {
                    assert!(image[at + len..end].iter().all(|&byte| byte == 0), "room holds zeros");
                }
                name
            }
            id => id.to_string(),
        };
        order.push(label);
        at = end;
    }
    let after = |label: &str| order.iter().position(|l| l == label).map(|i| order[i + 1].as_str());
    assert_eq!(after("10"), Some("bald.room"), "{order:?}");
    if order.iter().any(|l| l == "11") {
        assert_eq!(after("11"), Some("bald.room"), "{order:?}");
    }
    assert_eq!(after(".debug_info"), Some("bald.room"), "{order:?}");
    assert_eq!(order[order.iter().position(|l| l == "10").unwrap() - 1], "bald.room", "{order:?}");
    assert_eq!(verdict(&t.link("scratch/out.wasm", &[])), Verdict::Full);
    assert_eq!(run(&t.path("out.wasm")), run(&t.path("scratch/out.wasm")));
    // A patch leaves the image a full link of its objects writes.
    t.compile("value.c", &VALUE_C.replace("VALUE", "9"), &["-O1", "-g"]);
    relink(&t, &[], Verdict::Patch);
    let patched = bald_test_support_incremental::read_output(t.path("out.wasm")).unwrap();
    assert_eq!(verdict(&t.link("scratch/out.wasm", &[])), Verdict::Full);
    assert_eq!(patched, bald_test_support_incremental::read_output(t.path("scratch/out.wasm")).unwrap());
}

/// rustc repartitions a crate's codegen units as an edit changes its
/// functions' sizes, renaming the units: a re-placing patch keeps every
/// function and datum where it was, by its name, and the module runs as a
/// full link of the same units does, with debug information.
#[test]
fn moved_codegen_units_re_place() {
    let Some(mut t) = Relink::with_clang(&["--incremental"]) else { return };
    let run_c = "int value(int);\n__attribute__((export_name(\"run\"))) int run(void) { return value(5); }\n";
    let helper =
        |k: i32| format!("static const char tag[] = \"tag {k}\";\nint helper(int x) {{ return x * 2 + tag[4]; }}\n");
    let value =
        |k: i32, extra: &str| format!("int helper(int);\n{extra}int value(int x) {{ return helper(x) + {k}; }}\n");
    let flags = ["-O1", "-g"];
    let units = |t: &mut Relink, sources: &[(&str, String)]| {
        t.inputs = vec![t.compile("run.rcgu.c", run_c, &flags).to_string_lossy().into_owned()];
        for (name, source) in sources {
            t.inputs.push(t.compile(name, source, &flags).to_string_lossy().into_owned());
        }
    };
    units(&mut t, &[("a1.rcgu.c", format!("{}{}", helper(1), value(1, "")))]);
    assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
    let edits = [
        // The unit is renamed and grows a function.
        vec![("a2.rcgu.c", format!("{}{}", helper(1), value(2, "int spare(int y) { return y * 3; }\n")))],
        // A function moves to a new unit, its constant changing.
        vec![("b3.rcgu.c", helper(7)), ("c3.rcgu.c", value(3, ""))],
        // And back.
        vec![("a4.rcgu.c", format!("{}{}", helper(1), value(4, "")))],
        // A function of a new type, called through the table.
        vec![(
            "a5.rcgu.c",
            format!(
                "{}{}",
                helper(1),
                value(5, "typedef double (*half_fn)(double);\n__attribute__((noinline)) double half(double d) { return d / 2; }\n\
                 volatile half_fn pick = half;\nint halved(int x) { return (int)pick((double)x); }\n")
                    .replace("helper(x) + 5", "helper(x) + halved(10)")
            ),
        )],
    ];
    for edit in edits {
        units(&mut t, &edit);
        runs_as_scratch(&t, Verdict::Replace);
    }
    assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Null);
}

/// An in-place patch leaves every body at its ordinal and all data at its
/// address, so the re-place state still describes the image it patched: an
/// edit right after it that only a re-place takes re-places, rather than
/// first linking in full because the output's stamp moved. So does one
/// after a null link, which moves the stamp too.
#[test]
fn re_places_right_after_in_place_patches_and_null_links_re_place() {
    let Some(mut t) = Relink::with_clang(&["--incremental"]) else { return };
    let run_c = "int value(int);\n__attribute__((export_name(\"run\"))) int run(void) { return value(5); }\n";
    let value = |k: i32, extra: &str| format!("{extra}int value(int x) {{ return x * 2 + {k}; }}\n");
    let units = |t: &mut Relink, name: &str, source: String| {
        t.inputs = vec![t.compile("run.rcgu.c", run_c, &["-O1"]).to_string_lossy().into_owned()];
        t.inputs.push(t.compile(name, &source, &["-O1"]).to_string_lossy().into_owned());
    };
    units(&mut t, "a1.rcgu.c", value(1, ""));
    assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
    // A constant edit patches in place; then the unit is renamed and grows
    // a function, which only a re-place takes; and back.
    units(&mut t, "a1.rcgu.c", value(2, ""));
    runs_as_scratch(&t, Verdict::Patch);
    units(&mut t, "a2.rcgu.c", value(3, "int spare(int y) { return y * 3; }\n"));
    runs_as_scratch(&t, Verdict::Replace);
    units(&mut t, "a1.rcgu.c", value(4, ""));
    runs_as_scratch(&t, Verdict::Replace);
    runs_as_scratch(&t, Verdict::Null);
    units(&mut t, "a5.rcgu.c", value(5, "int spare(int y) { return y * 5; }\n"));
    runs_as_scratch(&t, Verdict::Replace);
}

/// C and C++ objects, loose or in an archive, re-place as rustc's units do
/// once an edit outgrows a patch in place, and keep doing so over a history
/// with reverts. An edit whose effects a re-place would leave out, here a new
/// constructor, still links in full.
#[test]
fn edited_c_and_cpp_objects_re_place() {
    let Some(mut t) = Relink::with_clang(&["--incremental"]) else { return };
    let main = "int table(int);\nint shape(int);\nint order = 1;\nvoid __wasm_call_ctors(void);\n\
                __attribute__((export_name(\"run\"))) int run(void) {\n\
                __wasm_call_ctors(); return table(5) * 1000 + shape(3) * 10 + order; }\n";
    let table = |k: i32, extra: &str| {
        format!(
            "static const char name[] = \"table {k}\";\nstatic int twice(int x) {{ return x * 2; }}\n{extra}\
             int (*volatile pick)(int) = {};\nint table(int x) {{ return pick(x) + name[6]; }}\n",
            if extra.is_empty() { "twice" } else { "thrice" }
        )
    };
    let shape = |k: i32, extra: &str| {
        format!(
            "struct Shape {{ virtual int sides(int x) {{ return x + {k}; }} }};\n{extra}\
             struct Square : Shape {{ int sides(int x) override {{ return x * 4 + {k}; }} }};\n\
             template <class T> __attribute__((noinline)) int count(T &t, int x) {{ return t.sides(x); }}\n\
             extern \"C\" int shape(int x) {{ Shape a; Square b; return count(a, x) + count(b, x); }}\n"
        )
    };
    let thrice = "static int thrice(int x) { return x * 3; }\n";
    let spare = "extern \"C\" int spare(int x) { return x * x * 7; }\n";
    let constructor = "extern \"C\" int order;\n__attribute__((constructor)) static void init() { order = 7; }\n";
    let archive = t.path("libshape.a");
    let inputs = |t: &mut Relink, table: &str, shape: &str| {
        let member = t.compile("shape.cpp", shape, &["-O1", "-fno-rtti"]);
        let _ = std::fs::remove_file(&archive);
        let packed = pack_archive(&archive, [&member]);
        t.inputs = [t.compile("main.c", main, &["-O1"]), t.compile("table.c", table, &["-O1"]), archive.clone()]
            .map(|path| path.to_string_lossy().into_owned())
            .into();
        packed
    };
    if !inputs(&mut t, &table(1, ""), &shape(1, "")) {
        eprintln!("skipping: llvm-ar unavailable");
        return;
    }
    assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
    let steps = [
        (table(1, thrice), shape(1, ""), Verdict::Replace),
        (table(1, thrice), shape(2, spare), Verdict::Replace),
        (table(1, ""), shape(1, ""), Verdict::Replace),
        (table(2, thrice), shape(3, spare), Verdict::Replace),
        (table(2, thrice), shape(3, constructor), Verdict::Full),
        (table(3, ""), shape(3, constructor), Verdict::Replace),
    ];
    for (table, shape, expected) in steps {
        inputs(&mut t, &table, &shape);
        runs_as_scratch(&t, expected);
    }
}

/// A re-place names the bodies it places as a full link does: demangled,
/// and the bodies it keeps stay so.
#[test]
fn re_places_name_functions_as_full_links_do() {
    let Some(mut t) = Relink::with_clang(&["--incremental", "--no-gc-sections"]) else { return };
    let run_c = "int value(int);\n__attribute__((export_name(\"run\"))) int run(void) { return value(5); }\n";
    let value = |k: i32, extra: &str| {
        format!(
            "namespace ns {{ __attribute__((noinline)) int twice(int x) {{ return x * 2 + {k}; }} }}\n{extra}\
             extern \"C\" int value(int x) {{ return ns::twice(x) + 1; }}\n"
        )
    };
    let units = |t: &mut Relink, name: &str, source: String| {
        t.inputs = vec![t.compile("run.rcgu.c", run_c, &["-O1"]).to_string_lossy().into_owned()];
        t.inputs.push(t.compile(name, &source, &["-O1"]).to_string_lossy().into_owned());
    };
    units(&mut t, "a1.rcgu.cpp", value(1, ""));
    assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
    units(&mut t, "a2.rcgu.cpp", value(2, "__attribute__((noinline)) int spare(int y) { return y * 3; }\n"));
    runs_as_scratch(&t, Verdict::Replace);
    let sorted = |path: PathBuf| {
        let mut names: Vec<String> = function_names(&path).into_iter().map(|(_, name)| name).collect();
        names.sort();
        names
    };
    let names = sorted(t.path("out.wasm"));
    assert_eq!(names, sorted(t.path("scratch/out.wasm")));
    assert!(names.iter().any(|name| name == "ns::twice(int)"), "{names:?}");
}

/// A re-place leaves a unit that uses a feature `--features` leaves out to
/// a full link, which rejects it, rather than write code the module forbids.
#[test]
fn re_places_check_units_against_the_feature_list() {
    let Some(mut t) = Relink::with_clang(&["--incremental", "--features=mutable-globals"]) else { return };
    let run_c = "int f(int);\n__attribute__((export_name(\"run\"))) int run(void) { return f(300); }\n";
    // Newer LLVM turns more features on by default.
    let least = ["-O1", "-mcpu=mvp", "-mmutable-globals"];
    let units = |t: &mut Relink, source: &str, flag: &str| {
        t.inputs = vec![t.compile("run.rcgu.c", run_c, &least).to_string_lossy().into_owned()];
        let flags = [&least[..], &[flag]].concat();
        t.inputs.push(t.compile("a.rcgu.c", source, &flags).to_string_lossy().into_owned());
    };
    units(&mut t, "int f(int x) { return x + 1; }\n", "-mno-sign-ext");
    assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
    units(&mut t, "int f(int x) { return (signed char)x; }\n", "-msign-ext");
    let relinked = t.link("out.wasm", &[]);
    assert!(!relinked.status.success(), "{}", String::from_utf8_lossy(&relinked.stderr));
    assert!(String::from_utf8_lossy(&relinked.stderr).contains("sign-ext"));
}

/// A unit that no longer defines the entry goes to a full link, which
/// rejects it: a re-place would leave the old entry exported.
#[test]
fn re_places_leave_a_lost_entry_to_a_full_link() {
    let Some(t) = Relink::with_clang(&[]) else { return };
    let object = t.path("a.rcgu.o");
    let link = || {
        Command::new(bald_test_support_base::bald_executable())
            .args(["-flavor", "wasm", "--stats", "--incremental", "--entry=begin", "-o"])
            .args([&t.path("out.wasm"), &object])
            .env("BALD_CACHE", t.path("out.wasm.cache"))
            .output()
            .unwrap()
    };
    let unit = |entry: &str, k: i32| {
        let source = format!(
            "__attribute__((noinline)) int run(int x) {{ return x * 3 + {k}; }}\n\
             volatile int seen;\nvoid {entry}(void) {{ seen = run({k}); }}\n"
        );
        t.compile("a.rcgu.c", &source, &["-O1"]);
    };
    unit("begin", 1);
    assert_eq!(verdict(&link()), Verdict::Full);
    unit("began", 1);
    let relinked = link();
    let stderr = String::from_utf8_lossy(&relinked.stderr);
    assert!(!relinked.status.success(), "{stderr}");
    assert!(stderr.contains("entry symbol not defined"), "{stderr}");
}

/// Relinks `main.rcgu.c` and `a.rcgu.c` from `a1` to `a2`; however the
/// relink goes, `run()` must agree with a scratch link's.
fn relinks_unit(flags: &[&str], main: &str, a1: &str, a2: &str) -> Option<Relink> {
    let mut t = Relink::with_clang(flags)?;
    let units = |t: &mut Relink, a: &str| {
        t.inputs = vec![t.compile("main.rcgu.c", main, &["-O1"]).to_string_lossy().into_owned()];
        t.inputs.push(t.compile("a.rcgu.c", a, &["-O1"]).to_string_lossy().into_owned());
    };
    units(&mut t, a1);
    assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
    units(&mut t, a2);
    let log = t.link("out.wasm", &[]);
    assert_ne!(verdict(&log), Verdict::Replace, "{}", String::from_utf8_lossy(&log.stderr));
    assert_eq!(verdict(&t.link("scratch/out.wasm", &[])), Verdict::Full);
    if let Some(ran) = run(&t.path("scratch/out.wasm")) {
        assert_eq!(run(&t.path("out.wasm")).as_deref(), Some(ran.as_str()));
    }
    Some(t)
}

/// The ctor dispatcher names a constructor's body by index: one that turns
/// static keeps no slot, so a re-place would leave the dispatcher on its
/// old body. It links in full.
#[test]
fn re_places_leave_constructors_that_change_linkage_to_full_links() {
    let main = "int ctr; extern void __wasm_call_ctors(void); static int done;\n\
        __attribute__((export_name(\"run\"))) int run(void) { if (!done) { done = 1; __wasm_call_ctors(); } return ctr; }\n";
    let a1 = "extern int ctr;\n__attribute__((constructor(300))) void k(void) { ctr = ctr * 7 + 5; }\n";
    let a2 = "extern int ctr;\n__attribute__((constructor(300))) static void k(void) { ctr = ctr * 7 + 6; }\n";
    relinks_unit(&["--incremental"], main, a1, a2);
}

/// A re-place does not rewrite relocated non-debug custom sections, so a
/// unit with one links in full.
#[test]
fn re_places_leave_relocated_custom_sections_to_full_links() {
    let main = "int f(int);\n__attribute__((export_name(\"run\"))) int run(void) { return f(1); }\n";
    let a = |n: u32| {
        format!(
            "int X[{n}] = {{1, 2, 3, 4}};\nint Y[64] = {{9}};\n\
             __asm__(\".section .custom_section.myinfo,\\\"\\\",@\\n.int32 X\\n\");\n\
             int f(int x) {{ return X[x & 3] + Y[x & 1]; }}\n"
        )
    };
    let Some(t) = relinks_unit(&["--incremental"], main, &a(4), &a(80)) else { return };
    let section = |path: PathBuf| {
        let script = "const m=new WebAssembly.Module(require('fs').readFileSync(process.argv[1]));\
            console.log(Buffer.from(WebAssembly.Module.customSections(m,'myinfo')[0]).toString('hex'))";
        Command::new("node").args(["-e", script]).arg(path).output().ok().map(|out| out.stdout)
    };
    assert_eq!(section(t.path("out.wasm")), section(t.path("scratch/out.wasm")));
}

/// Data `__start_`/`__stop_` bound never moves into room another datum left
/// free: the bounds of an unchanged unit would miss it.
#[test]
fn re_places_keep_bounded_data_within_its_bounds() {
    let main = "extern int __start_bsec[] __attribute__((weak)), __stop_bsec[] __attribute__((weak));\nint f(int);\n\
        __attribute__((export_name(\"run\"))) int run(void) {\n  f(1);\n  int acc = 0;\n\
        for (int *p = __start_bsec; p < __stop_bsec; p++) acc = acc * 31 + *p;\n  return acc;\n}\n";
    let bounded = "__attribute__((section(\"bsec\"), used)) int b1[1] = {100};\n\
        __attribute__((section(\"bsec\"), used)) int b2[2] = {200, 300};\n";
    let a1 = format!("int G[4] = {{7, 7, 7, 7}};\n{bounded}int f(int x) {{ b1[0] += x; return G[x & 3]; }}\n");
    let a2 = format!("{bounded}int f(int x) {{ b1[0] += x + 1; return x; }}\n");
    relinks_unit(&["--incremental"], main, &a1, &a2);
}

/// Data that keeps its address across a re-place takes its new initial
/// bytes there: a global's value, a static's, and a pointer to a constant
/// of the same length that moved. One that grows past its place goes
/// elsewhere or the patch is declined, never over its neighbours.
#[test]
fn re_placed_data_keeps_its_address_and_takes_its_new_bytes() {
    let Some(mut t) = Relink::with_clang(&["--incremental"]) else { return };
    let unit = |g: &str, h: &str, tag: &str, extra: &str| {
        format!(
            "{g} G = 60;\nint H = 1;\nstatic int S = 4;\nconst char *P = \"{tag}\";\nint after = 7;\n\
             __attribute__((export_name(\"run\"))) int run(void) {{ return (int)G * 1000 + S * 100 + P[2] + after{h}{extra}; }}\n"
        )
    };
    let edits = [
        unit("int", "", "ab6", "").replace("G = 60", "G = 61"),
        unit("int", " + H", "ab6", "").replace("G = 60", "G = 85").replace("S = 4", "S = 9"),
        unit("int", " + H", "ab2", " + 1"),
        unit("long long", " + H", "ab2", " + 2").replace("G = 60", "G = 123456789012"),
    ];
    t.inputs = vec![t.compile("u1.rcgu.c", &unit("int", "", "ab6", ""), &["-O1"]).to_string_lossy().into_owned()];
    assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
    for (i, source) in edits.iter().enumerate() {
        let name = format!("u{}.rcgu.c", i + 2);
        t.inputs = vec![t.compile(&name, source, &["-O1"]).to_string_lossy().into_owned()];
        let log = t.link("out.wasm", &[]);
        verdict(&log);
        assert_eq!(verdict(&t.link("scratch/out.wasm", &[])), Verdict::Full);
        let Some(ran) = run(&t.path("scratch/out.wasm")) else { return };
        assert_eq!(run(&t.path("out.wasm")).as_deref(), Some(ran.as_str()), "edit {i}: {source}");
    }
}

/// An edit that comes to use what an unchanged unit or an archive member
/// defines but the link left out places it, with the data it uses, and
/// leaves the rest out; a renumbered function of another type takes a new
/// slot.
#[test]
fn re_places_pull_in_what_the_link_left_out() {
    let Some(mut t) = Relink::with_clang(&["--incremental"]) else { return };
    let run_c = "int value(int);\n__attribute__((export_name(\"run\"))) int run(void) { return value(5); }\n";
    let lib = "int bump = 3;\nint helper(int x) { return x * 2; }\n\
               int spare(int y) { bump += y; return bump * 5; }\nint other(int z) { return z - 1; }\n";
    let flags = ["-O1", "-g"];
    // An archive with a member the link loads and one it does not.
    let loaded =
        t.compile("loaded.c", "int loaded(int z) { return z + 7; }\nint tripled(int z) { return z * 3; }\n", &flags);
    let fresh =
        t.compile("fresh.c", "static int calls;\nint fresh(int z) { calls += 1; return z * 11 + calls; }\n", &flags);
    let archive = t.path("libx.a");
    bald_test_support_host_tools::skip_unless!(
        pack_archive(&archive, [&loaded, &fresh]),
        "skipping: llvm-ar unavailable"
    );
    let archive = archive.to_string_lossy().into_owned();
    let units = |t: &mut Relink, name: &str, source: &str| {
        t.inputs = vec![t.compile("run.rcgu.c", run_c, &flags).to_string_lossy().into_owned()];
        t.inputs.push(t.compile("lib.rcgu.c", lib, &flags).to_string_lossy().into_owned());
        t.inputs.push(t.compile(name, source, &flags).to_string_lossy().into_owned());
        t.inputs.push(archive.clone());
    };
    let value = "int helper(int);\nint loaded(int);\nint value(int x) { return helper(x) + loaded(x); }\n";
    units(&mut t, "a1.rcgu.c", &format!("__attribute__((noinline)) int f(int x) {{ return x + 1; }}\n{value}"));
    assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
    let edits = [
        // `spare` and `bump` were left out; `other` stays out.
        (
            "a2.rcgu.c",
            "__attribute__((noinline)) int f(int x) { return x + 1; }\nint helper(int);\nint spare(int);\n\
          int value(int x) { return helper(x) + spare(x) + spare(f(1)); }\n"
                .to_owned(),
        ),
        // `f` comes back with another type.
        (
            "a3.rcgu.c",
            "__attribute__((noinline)) double f(double x) { return x / 4; }\n\
          int helper(int);\nint spare(int);\nint value(int x) { return helper(x) + spare(x) + (int)f(x); }\n"
                .to_string(),
        ),
        // What the loaded member left out, and the member the link did not load.
        (
            "a4.rcgu.c",
            "int helper(int);\nint tripled(int);\nint fresh(int);\n\
          int value(int x) { return helper(x) + tripled(x) + fresh(x) + fresh(2); }\n"
                .to_owned(),
        ),
    ];
    for (name, source) in edits {
        units(&mut t, name, &source);
        runs_as_scratch(&t, Verdict::Replace);
    }
}

/// rustc reorders its rlibs as a crate's uses of them change. A re-place
/// follows the reorder when the moved rlibs define no name alike, since
/// each name then resolves as before; otherwise the link runs in full.
#[test]
fn reordered_rlibs_re_place_unless_they_define_a_name_alike() {
    let Some(mut t) = Relink::with_clang(&["--incremental"]) else { return };
    let flags = ["-O1"];
    let rlib = |t: &Relink, name: &str, source: &str| -> Option<String> {
        let object = t.compile(&format!("{name}.c"), source, &flags);
        let archive = t.path(&format!("lib{name}.rlib"));
        pack_archive(&archive, [&object]).then(|| archive.to_string_lossy().into_owned())
    };
    let (Some(a), Some(b), Some(c)) = (
        rlib(&t, "a", "int from_a(int x) { return x + 1; }\n"),
        rlib(&t, "b", "int from_b(int x) { return x * 2; }\n"),
        rlib(&t, "c", "int from_b(int x) { return x * 3; }\n"),
    ) else {
        eprintln!("skipping: llvm-ar unavailable");
        return;
    };
    let run_c = "int value(int);\n__attribute__((export_name(\"run\"))) int run(void) { return value(5); }\n";
    let value = |k: i32| {
        format!("int from_a(int);\nint from_b(int);\nint value(int x) {{ return from_a(x) + from_b(x) + {k}; }}\n")
    };
    let units = |t: &mut Relink, name: &str, k: i32, archives: &[&String]| {
        t.inputs = vec![t.compile("run.rcgu.c", run_c, &flags).to_string_lossy().into_owned()];
        t.inputs.push(t.compile(name, &value(k), &flags).to_string_lossy().into_owned());
        t.inputs.extend(archives.iter().map(|a| (*a).clone()));
    };
    units(&mut t, "value.rcgu.c", 1, &[&a, &b, &c]);
    assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
    // a and b define nothing alike.
    units(&mut t, "value.rcgu.c", 2, &[&b, &a, &c]);
    let log = t.link("out.wasm", &[]);
    assert_eq!(verdict(&log), Verdict::Replace, "{}", String::from_utf8_lossy(&log.stderr));
    assert_eq!(verdict(&t.link("scratch/out.wasm", &[])), Verdict::Full);
    if let Some(ran) = run(&t.path("scratch/out.wasm")) {
        assert_eq!(run(&t.path("out.wasm")).as_deref(), Some(ran.as_str()));
    }
    // b and c both define from_b: which one a link takes follows the order.
    units(&mut t, "value.rcgu.c", 3, &[&c, &a, &b]);
    let log = t.link("out.wasm", &[]);
    assert_eq!(verdict(&log), Verdict::Full, "{}", String::from_utf8_lossy(&log.stderr));
    assert!(String::from_utf8_lossy(&log.stderr).contains("define a name alike"));
}

/// Reordered rlibs whose initializers both run change the order they run
/// in: such a relink runs in full.
#[test]
fn reordered_rlibs_with_initializers_link_in_full() {
    let Some(mut t) = Relink::with_clang(&["--incremental"]) else { return };
    let flags = ["-O1"];
    let rlib = |t: &Relink, name: &str, digit: i32| -> Option<String> {
        let source = format!(
            "extern int order;\n__attribute__((constructor)) static void init(void) {{ order = order * 10 + {digit}; }}\n\
             int from_{name}(int x) {{ return x + {digit}; }}\n"
        );
        let object = t.compile(&format!("{name}.c"), &source, &flags);
        let archive = t.path(&format!("lib{name}.rlib"));
        pack_archive(&archive, [&object]).then(|| archive.to_string_lossy().into_owned())
    };
    let (Some(a), Some(b)) = (rlib(&t, "a", 1), rlib(&t, "b", 2)) else {
        eprintln!("skipping: llvm-ar unavailable");
        return;
    };
    let run_c = |k: i32| {
        format!(
            "void __wasm_call_ctors(void);\nint from_a(int);\nint from_b(int);\nint order;\n\
             __attribute__((export_name(\"run\"))) int run(void) {{ __wasm_call_ctors(); \
             return order * 1000 + from_a({k}) + from_b({k}); }}\n"
        )
    };
    let units = |t: &mut Relink, k: i32, archives: [&String; 2]| {
        t.inputs = vec![t.compile("run.rcgu.c", &run_c(k), &flags).to_string_lossy().into_owned()];
        t.inputs.extend(archives.iter().map(|a| (*a).clone()));
    };
    units(&mut t, 1, [&a, &b]);
    assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
    units(&mut t, 2, [&b, &a]);
    let log = t.link("out.wasm", &[]);
    assert_eq!(verdict(&log), Verdict::Full, "{}", String::from_utf8_lossy(&log.stderr));
    assert!(String::from_utf8_lossy(&log.stderr).contains("add to one ordered section"));
    assert_eq!(verdict(&t.link("scratch/out.wasm", &[])), Verdict::Full);
    if let Some(ran) = run(&t.path("scratch/out.wasm")) {
        assert_eq!(run(&t.path("out.wasm")).as_deref(), Some(ran.as_str()));
    }
}

/// Every export of the module at `path` called with 5 and 3, under Node.
fn run_exports(path: &Path) -> Option<String> {
    let script = "const m = new WebAssembly.Instance(new WebAssembly.Module(require('fs').readFileSync(process.argv[1])), {});\
        const out = []; for (const x of [5, 3]) for (const [k, v] of Object.entries(m.exports).sort())\
        if (typeof v === 'function') { try { out.push(k + '=' + v(x)); } catch (e) { out.push(k + '=trap'); } }\
        console.log(out.join(' '))";
    let out = Command::new("node").args(["-e", script]).arg(path).output().ok()?;
    out.status.success().then(|| String::from_utf8_lossy(&out.stdout).trim().to_owned())
}

/// A re-placing patch places a unit's functions and data and nothing else
/// the link makes of it: an edit that adds or drops constructors or exports,
/// turns a weak definition another unit has into the strong one, drops a
/// name another unit uses or defines, or moves an exported function, links
/// in full, and the module runs as a full link of the same units does.
#[test]
fn re_places_follow_what_the_link_makes_of_a_unit() {
    if skip() {
        return;
    }
    let cases: &[(&str, &str, &[&str], &[&str])] = &[
        (
            "c",
            "int ctr; extern void __wasm_call_ctors(void); static int done;\nint f(int);\n\
             __attribute__((export_name(\"run\"))) int run(int x){ if(!done){done=1; __wasm_call_ctors();} return ctr*1000+f(x); }\n",
            &[
                "extern int ctr;\nint f(int x){ return x+1; }\n",
                "extern int ctr;\nint f(int x){ return x+1; }\n__attribute__((constructor)) static void ct0(void){ ctr = ctr*7 + 5; }\n",
                "extern int ctr;\nint f(int x){ return x+1; }\n",
            ],
            &[],
        ),
        (
            "c",
            "int f(int);\n__attribute__((export_name(\"run\"))) int run(int x){ return f(x); }\n",
            &[
                "int f(int x){ return x+1; }\n",
                "int f(int x){ return x+1; }\n__attribute__((export_name(\"g\"))) int g(int x){ return x*100; }\n",
                "int f(int x){ return x+2; }\n",
            ],
            &[],
        ),
        (
            "c",
            "int h(int); __attribute__((weak)) int f(int x){ return x+1; } __attribute__((weak)) int wd[2] = {1,2};\n\
             __attribute__((export_name(\"run\"))) int run(int x){ return wd[1]*100000+f(x)*10+h(x); }\n",
            &[
                "int h(int x){ return x*2; }\n",
                "int h(int x){ return x*2; }\nint f(int x){ return x+500; }\nint wd[2] = {7,9};\n",
                "int h(int x){ return x*3; }\n",
            ],
            &[],
        ),
        (
            "c",
            "int h(int); extern int dd;\n__attribute__((export_name(\"run\"))) int run(int x){ return h(x)+dd; }\n",
            &["int h(int x){ return x*2; } int dd=5; int k(int x){return x;}\n", "int k(int x){return x+1;}\n"],
            &[],
        ),
        (
            "c",
            "__attribute__((export_name(\"run\"))) int run(int x){ return x; }\n",
            &["int f(int x){ return x*2; }\n", "long long f(int x, int y){ return x*3+y; }\n"],
            &["--export=f"],
        ),
        (
            "cc",
            "__attribute__((noinline)) inline int g(int x){ return x*7+1; }\nint ha(int);\n\
             extern \"C\" __attribute__((export_name(\"run\"))) int run(int x){ return ha(x)*1000+g(x); }\n",
            &[
                "__attribute__((noinline)) inline int g(int x){ return x*7+1; }\nint ha(int x){ return g(x+1); }\n",
                "__attribute__((noinline)) static int k(int x){ return x*100+50; }\nint ha(int x){ return k(x+1); }\n",
            ],
            &[],
        ),
        (
            "cc",
            "inline int cv[4] = {5,6,7,8};\nint ha(int);\n\
             extern \"C\" __attribute__((export_name(\"run\"))) int run(int x){ cv[x&3] += 1; return ha(x)*1000+cv[x&3]; }\n",
            &[
                "inline int cv[4] = {5,6,7,8};\nint ha(int x){ return cv[x&3]; }\n",
                "static int arr[4] = {100,200,300,400};\nint ha(int x){ return arr[x&3]; }\n",
            ],
            &[],
        ),
    ];
    for (case, &(ext, main, edits, extra)) in cases.iter().enumerate() {
        let mut t = Relink::new(&["--incremental"]);
        let main = t.compile(&format!("main{case}.rcgu.{ext}"), main, &["-O1"]).to_string_lossy().into_owned();
        for (edit, source) in edits.iter().enumerate() {
            let unit =
                t.compile(&format!("a{case}_{edit}.rcgu.{ext}"), source, &["-O1"]).to_string_lossy().into_owned();
            t.inputs = vec![main.clone(), unit];
            let live = t.link("out.wasm", extra);
            let fresh = t.link("scratch/out.wasm", extra);
            assert_eq!(live.status.success(), fresh.status.success(), "case {case} edit {edit}: {live:?}");
            if fresh.status.success() {
                let ran = run_exports(&t.path("scratch/out.wasm"));
                assert_eq!(run_exports(&t.path("out.wasm")), ran, "case {case} edit {edit}");
            }
        }
    }
}

/// Relink `steps` of re-placed units (`*.rcgu.o`, each a list of a unit's
/// name and source) into `out.wasm`, each against a scratch link of the
/// same inputs: both link or neither does, and `run()` agrees.
fn replaced_steps(flags: &[&str], cflags: &[&str], steps: &[&[(&str, &str)]]) {
    if skip() {
        return;
    }
    let mut t = Relink::new(&[flags, &["--incremental"]].concat());
    for (step, units) in steps.iter().enumerate() {
        t.inputs =
            units.iter().map(|(name, source)| t.compile(name, source, cflags).to_string_lossy().into_owned()).collect();
        let (out, scratch) = (t.link("out.wasm", &[]), t.link("scratch/out.wasm", &[]));
        let log = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.success(), scratch.status.success(), "step {step}: {log}");
        if scratch.status.success() {
            let fresh = run(&t.path("scratch/out.wasm"));
            assert_eq!(run(&t.path("out.wasm")), fresh, "step {step}: {log}");
        }
    }
}

/// A patch that adds a function rewrites the name section, moving what
/// follows it: a debug section an earlier patch appended there takes its
/// writes where it went, and the module stays valid.
#[test]
fn a_debug_section_appended_after_the_names_moves_with_them() {
    let main = "int f(int);\n__attribute__((export_name(\"run\"))) int run(void) { return f(5); }\n";
    let g = "volatile int v;\n__attribute__((noinline)) int g(int y) { int z = y * v; v = z; return z + y; }\n";
    let h = "__attribute__((noinline)) int h(int y) { int q = y - v; v = q; return q * 2; }\n";
    let first = "int f(int x) { return x + 1; }\n".to_owned();
    let second = format!("{g}int f(int x) {{ int t = g(x) * 3; v = t; return g(t) + 2; }}\n");
    let third = format!("{g}{h}int f(int x) {{ int t = g(x) * 3; v = t; return g(t) + h(t); }}\n");
    let steps: Vec<Vec<(&str, &str)>> =
        [&first, &second, &third].map(|a| vec![("main.rcgu.c", main), ("a.rcgu.c", a.as_str())]).into();
    let steps: Vec<&[(&str, &str)]> = steps.iter().map(Vec::as_slice).collect();
    replaced_steps(&["--export=run"], &["-O1", "-g"], &steps);
}

/// A datum keeps its address by name; another of the unit is placed where
/// an old body's field says, unless that address is the first one's.
#[test]
fn a_datum_takes_no_address_another_keeps() {
    let source = |y: u32, f: &str, g: &str| {
        format!(
            "int G = 5; static volatile int y = {y};\n__attribute__((noinline)) int f(void) {{ return {f}; }}\n\
             __attribute__((noinline)) int g(void) {{ return {g}; }}\n\
             __attribute__((export_name(\"run\"))) int run(void) {{ return f() + g() * 100; }}\n"
        )
    };
    let (first, second) = (source(7, "G", "y"), source(9, "y", "G"));
    replaced_steps(&["--export=run"], &["-O1"], &[&[("a.rcgu.c", &first)], &[("a.rcgu.c", &second)]]);
}

/// A definition one replaced unit drops while another still uses it is
/// not taken from its old copy: the relink fails as a fresh link does.
#[test]
fn a_definition_a_replaced_unit_drops_is_gone() {
    let user = |extra: &str| {
        format!(
            "int foo(void); int bar(void);\n__attribute__((export_name(\"run\"))) int run(void) {{ return foo() + bar(){extra}; }}\n"
        )
    };
    let (both, one) = (
        "__attribute__((noinline)) int foo(void) { return 1; } __attribute__((noinline)) int bar(void) { return 2; }\n",
        "__attribute__((noinline)) int bar(void) { return 3; }\n",
    );
    let (b1, b2) = (user(""), user(" + 10"));
    replaced_steps(
        &["--export=run"],
        &["-O1"],
        &[&[("a.rcgu.c", both), ("b.rcgu.c", &b1)], &[("a.rcgu.c", one), ("b.rcgu.c", &b2)]],
    );
}

/// The command line's exports follow the definitions a patch adds and
/// drops, as a fresh link's do.
#[test]
fn command_line_exports_follow_added_and_removed_definitions() {
    if skip() {
        return;
    }
    let steps: [&[(&str, &str)]; 3] = [
        &[("a.rcgu.c", "int run(void) { return 1; }\n")],
        &[("a.rcgu.c", "int run(void) { return 2; } int foo(void) { return 3; }\n")],
        &[("a.rcgu.c", "int run(void) { return 2; }\n")],
    ];
    for flag in ["--export-all", "--export-if-defined=foo"] {
        let t = Relink::new(&["--export=run", "--incremental", flag]);
        let mut t = t;
        for (step, units) in steps.iter().enumerate() {
            t.inputs = units.iter().map(|(n, s)| t.compile(n, s, &["-O1"]).to_string_lossy().into_owned()).collect();
            t.link("out.wasm", &[]);
            t.link("scratch/out.wasm", &[]);
            let exports = |name: &str| {
                let script = "const m = new WebAssembly.Module(require('fs').readFileSync(process.argv[1]));\
                    console.log(WebAssembly.Module.exports(m).map(e => e.name).sort().join(','))";
                let out = Command::new("node").args(["-e", script]).arg(t.path(name)).output().ok()?;
                Some(String::from_utf8_lossy(&out.stdout).into_owned())
            };
            assert_eq!(exports("out.wasm"), exports("scratch/out.wasm"), "{flag} step {step}");
        }
    }
}

/// Relink `t` into `out.wasm` expecting `want`, and check that `run()`
/// returns what it does in a scratch link of the same inputs.
#[track_caller]
fn runs_as_scratch(t: &Relink, want: Verdict) {
    let log = t.link("out.wasm", &[]);
    assert_eq!(verdict(&log), want, "{}", String::from_utf8_lossy(&log.stderr));
    assert_eq!(verdict(&t.link("scratch/out.wasm", &[])), Verdict::Full);
    if let Some(ran) = run(&t.path("scratch/out.wasm")) {
        assert_eq!(run(&t.path("out.wasm")).as_deref(), Some(ran.as_str()));
    }
}

/// A re-place keeps the image's tables: an edit that needs the function
/// table where the image has none, or where its tables are not that one
/// table, links in full rather than write a second table section, an
/// indirect call through a table the module lacks, or entries into a table
/// of an input's own.
#[test]
fn re_places_that_need_a_function_table_the_image_lacks_link_in_full() {
    let flags = ["--incremental", "--export=run", "--export=call", "--export-if-defined=tsize"];
    let Some(mut t) = Relink::with_clang(&flags) else { return };
    // No export_name: with it, clang 18 imports the function table.
    let run_c = "int value(int);\nint run(void) { return value(1); }\n";
    let tables = |element: &str| {
        format!(
            "\
        .tabletype ext_table, {element}\n.globl ext_table\next_table:\n\
        .globl tsize\n.type tsize,@function\ntsize:\n.functype tsize () -> (i32)\n\
        table.size ext_table\nend_function\n"
        )
    };
    let base = "int call(int x) { return x; }\nint value(int x) { return x + 41; }\n";
    // An indirect call names table 0, whatever table that is.
    let indirect = "int call(int (*fp)(int)) { return fp(1); }\nint value(int x) { return x + 41; }\n";
    // A function's address needs the function table.
    let address = "static int h(int x) { return x * 2; }\nint (*volatile p)(int) = h;\n\
        int call(int x) { return x; }\nint value(int x) { return p(x) + 40; }\n";
    // Without other tables, a re-place may make the function table for an
    // address it takes.
    for (element, edit) in [
        (None, indirect),
        (Some("externref"), indirect),
        (Some("externref"), address),
        (Some("funcref"), indirect),
        (Some("funcref"), address),
    ] {
        let units = |t: &mut Relink, unit: &str| {
            t.inputs = vec![t.compile("run.rcgu.c", run_c, &["-O1"]).to_string_lossy().into_owned()];
            if let Some(element) = element {
                let tab = t.compile("tab.rcgu.s", &tables(element), &["-mreference-types"]);
                t.inputs.push(tab.to_string_lossy().into_owned());
            }
            t.inputs.push(t.compile("u1.rcgu.c", unit, &["-O1"]).to_string_lossy().into_owned());
        };
        let cache = t.path("out.wasm.cache");
        let _ = std::fs::remove_dir_all(&cache).or_else(|_| std::fs::remove_file(&cache));
        units(&mut t, base);
        assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
        units(&mut t, edit);
        runs_as_scratch(&t, Verdict::Full);
    }
}

/// A re-place binds by name what the edit's units name: an edit it cannot
/// see through links in full, and the output is a full link's. Here a wasm
/// global's type changes in the units that define and use it, `--wrap`
/// renames what an unchanged unit calls, and an archive member the edit no
/// longer requests stops being exported.
#[test]
fn re_places_decline_global_types_wraps_and_exported_members() {
    let Some(mut t) = Relink::with_clang(&["--incremental", "--export=run"]) else { return };
    let run_c = "int f(int), h(int);\nint run(void) { return f(3) * 1000 + h(3); }\n";
    let wide = |ty: &str, op: &str| if ty == "i64" { op.to_owned() } else { String::new() };
    for ty in ["i32", "i64"] {
        let define = format!(
            ".globaltype gv, {ty}\n.globl gv\ngv:\n.section .text.f,\"\",@\n.globl f\n.type f,@function\nf:\n\
             .functype f (i32) -> (i32)\nlocal.get 0\nglobal.get gv\n{}\ni32.add\nend_function\n",
            wide(ty, "i32.wrap_i64")
        );
        let set = format!(
            ".globaltype gv, {ty}\n.section .text.h,\"\",@\n.globl h\n.type h,@function\nh:\n\
             .functype h (i32) -> (i32)\nlocal.get 0\n{}\nglobal.set gv\nglobal.get gv\n{}\nend_function\n",
            wide(ty, "i64.extend_i32_s"),
            wide(ty, "i32.wrap_i64")
        );
        t.inputs = vec![t.compile("run.rcgu.c", run_c, &["-O1"]).to_string_lossy().into_owned()];
        for (name, source) in [("u0.rcgu.s", define), ("u1.rcgu.s", set)] {
            t.inputs.push(t.compile(name, &source, &[]).to_string_lossy().into_owned());
        }
        relink(&t, &[], Verdict::Full);
    }

    let mut t = Relink::new(&["--incremental", "--export=run", "--wrap=f"]);
    let call = "int f(int);\nint g(int x) { return f(x) * 100 + x; }\n";
    let main = "int g(int);\nint run(void) { return g(1); }\n";
    for body in ["return __real_f(x) + 5;", "return 9;"] {
        let lib = format!("int f(int x) {{ return x * 10; }}\nint __real_f(int);\nint __wrap_f(int x) {{ {body} }}\n");
        t.inputs.clear();
        t.add("main.rcgu.c", main, &["-O1"]);
        t.add("u.rcgu.c", call, &["-O1"]);
        t.add("lib.rcgu.c", &lib, &["-O1"]);
        relink(&t, &[], Verdict::Full);
    }

    for exports in [&["--export-dynamic"][..], &["--export-all"]] {
        let mut t = Relink::new(&[&["--incremental", "--export=run"][..], exports].concat());
        let member = t.compile(
            "m2.c",
            "__attribute__((visibility(\"default\"))) int m2f(int x) { return x + 200; }\n",
            &["-O1"],
        );
        let archive = t.path("libm.a");
        bald_test_support_host_tools::skip_unless!(pack_archive(&archive, [&member]), "skipping: llvm-ar unavailable");
        for body in ["int m2f(int);\nint g(int x) { return m2f(x); }\n", "int g(int x) { return x + 1; }\n"] {
            t.inputs.clear();
            t.add("main.rcgu.c", main, &["-O1"]);
            t.add("u.rcgu.c", body, &["-O1"]);
            t.inputs.push(archive.to_string_lossy().into_owned());
            relink(&t, &[], Verdict::Full);
        }
    }
}

/// An edit binds names as the link does: an edited unit's weak definitions
/// lose to another unit's strong ones (a choice the link makes, so the edit
/// links in full), and a definition it adds for a name an unchanged unit
/// left undefined (here weak) links in full.
#[test]
fn re_places_bind_weak_and_new_definitions_as_the_link_does() {
    let Some(mut t) = Relink::with_clang(&["--incremental"]) else { return };
    let strong = "int w(void) { return 100; }\nint cfg = 1000;\nint bw(void);\n\
                  __attribute__((weak)) int hook(void);\n\
                  __attribute__((export_name(\"run\"))) int run(void) { return bw() + (hook ? hook() : 7); }\n";
    let weak = |k: i32, extra: &str| {
        format!(
            "__attribute__((weak)) int w(void) {{ return 1; }}\n__attribute__((weak)) int cfg = 2;\n\
             int bw(void) {{ return w() + cfg + {k}; }}\n{extra}"
        )
    };
    let units = |t: &mut Relink, k: i32, extra: &str| t.units(strong, &weak(k, extra));
    units(&mut t, 1, "");
    assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
    // A new function beside weak definitions another unit overrides.
    units(&mut t, 2, "int spare(int x) { return x * 3; }\n");
    runs_as_scratch(&t, Verdict::Full);
    units(&mut t, 2, "int spare(int x) { return x * 3; }\nint hook(void) { return 40000; }\n");
    runs_as_scratch(&t, Verdict::Full);
}

/// An image of little code and much data, which a link streams to disk
/// otherwise, keeps room for a re-placing patch all the same.
#[test]
fn images_of_much_data_keep_room_for_re_places() {
    let Some(mut t) = Relink::with_clang(&["--incremental"]) else { return };
    let a = "int b(int);\nunsigned char big[1200000] = {[0 ... 1199999] = 7};\nvolatile int at = 1199999;\n\
             __attribute__((export_name(\"t_a\"))) int t_a(void) { return big[at] + b(2); }\n";
    t.units(a, "int b(int x) { return x * 3; }\n");
    assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
    t.units(a, "static int tb[3] = {4, 5, 6};\nint b(int x) { return tb[x % 3] * x; }\n");
    runs_as_scratch(&t, Verdict::Replace);
}

/// With `--export-dynamic` an edit that adds or drops a visible definition
/// changes the exports, which a re-place leaves alone: it links in full.
#[test]
fn export_dynamic_re_places_only_edits_that_keep_the_exports() {
    let Some(mut t) = Relink::with_clang(&["--incremental", "--export-dynamic"]) else { return };
    let a = "int b(void);\n__attribute__((export_name(\"run\"))) int run(void) { return b(); }\n";
    let shown = "__attribute__((visibility(\"default\")))";
    t.units(a, &format!("{shown} int b(void) {{ return 1; }}\n"));
    assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
    // A new hidden function: the object's symbols change, the exports do not.
    t.units(a,
        &format!(
            "{shown} int b(void) {{ return 2; }}\nstatic int spare(int x) {{ return x; }}\nint (*volatile keep)(int) = spare;\n"
        ),
    );
    runs_as_scratch(&t, Verdict::Replace);
    t.units(a, &format!("{shown} int b(void) {{ return 3; }}\n{shown} int added(void) {{ return 4; }}\n"));
    runs_as_scratch(&t, Verdict::Full);
    t.units(a, &format!("{shown} int b(void) {{ return 3; }}\n"));
    runs_as_scratch(&t, Verdict::Full);
}

/// Data in a section `__start_` and `__stop_` bound keeps its place across
/// a re-place; an edit that adds some, which would fall outside the
/// bounds, links in full.
#[test]
fn re_places_keep_data_inside_its_section_bounds() {
    let Some(mut t) = Relink::with_clang(&["--incremental"]) else { return };
    let a = "extern int __start_mysec[], __stop_mysec[];\n\
             __attribute__((used, section(\"mysec\"))) static int ea = 1;\nint b(void);\n\
             __attribute__((export_name(\"run\"))) int run(void) {\n\
             int s = 0; for (int *p = __start_mysec; p < __stop_mysec; p++) s += *p; return s * 10 + b(); }\n";
    let b = |values: &[i32], k: i32| {
        let data: String = (values.iter().enumerate())
            .map(|(i, v)| format!("__attribute__((used, section(\"mysec\"))) static int e{i} = {v};\n"))
            .collect();
        // Each edit adds a function: the object's symbols change.
        let spares: String = (0..k).map(|i| format!("int spare{i}(int x) {{ return x + {i}; }}\n")).collect();
        format!("{data}{spares}int b(void) {{ return {k}; }}\n")
    };
    t.units(a, &b(&[10], 1));
    assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
    t.units(a, &b(&[20], 2));
    runs_as_scratch(&t, Verdict::Replace);
    t.units(a, &b(&[20, 300], 3));
    runs_as_scratch(&t, Verdict::Full);
}

/// What the module at `path` does under Node: its imports, then each `t_`
/// export's result or `trap` (function imports return 0); or that it does
/// not compile or instantiate.
fn behaviour(path: &Path) -> Option<String> {
    let script = "const fs = require('fs'); let m;\
        try { m = new WebAssembly.Module(fs.readFileSync(process.argv[1])); } catch (e) { console.log('invalid'); process.exit(0); }\
        const imports = {};\
        for (const i of WebAssembly.Module.imports(m)) { console.log('import', i.module, i.name, i.kind);\
          if (i.kind === 'function') { (imports[i.module] ??= {})[i.name] = () => 0; } }\
        console.log(WebAssembly.Module.exports(m).map(e => `export ${e.name} ${e.kind}`).sort().join('\\n'));\
        let inst; try { inst = new WebAssembly.Instance(m, imports); } catch (e) { console.log('instantiate', String(e)); process.exit(0); }\
        for (const [n, f] of Object.entries(inst.exports)) { if (n.startsWith('t_')) {\
          try { console.log(n, f()); } catch (e) { console.log(n, 'trap'); } } }";
    let out = Command::new("node").args(["-e", script]).arg(path).output().ok()?;
    out.status.success().then(|| String::from_utf8_lossy(&out.stdout).into_owned())
}

/// Link `units` (name, source before, source after; each `<name>.rcgu.c`, or
/// `.s` where it starts with a directive, in this order) and then an archive of each list of `archives`' members,
/// with `flags`; edit every unit whose source changes and relink. The
/// relink must do what a scratch link of the edited inputs does: fail where
/// it fails, else give a module that behaves the same, with the same custom
/// sections.
#[track_caller]
fn relinks_as_scratch(flags: &[&str], units: &[(&str, &str, &str)], archives: &[&[&str]]) {
    if skip() {
        return;
    }
    let mut all = vec!["--incremental"];
    all.extend_from_slice(flags);
    let mut t = Relink::new(&all);
    let mut archive = Vec::new();
    for (i, members) in archives.iter().enumerate() {
        let objects: Vec<_> = (members.iter().enumerate())
            .map(|(j, source)| t.compile(&format!("member{i}_{j}.c"), source, &["-O1", "-fwasm-exceptions"]))
            .collect();
        let path = t.path(&format!("lib{i}.a"));
        if !pack_archive(&path, &objects) {
            eprintln!("skipping: llvm-ar unavailable");
            return;
        }
        archive.push(path.to_string_lossy().into_owned());
    }
    let build = |t: &mut Relink, after: bool| {
        t.inputs = (units.iter())
            .map(|&(name, before, edited)| {
                let source = if after { edited } else { before };
                let (extension, flags) = match source.starts_with('.') {
                    // Clang 18 miscounts the values after a `throw`.
                    true => ("s", &["-mexception-handling", "-Wa,--no-type-check"][..]),
                    false => ("c", &["-O1", "-fwasm-exceptions"][..]),
                };
                let object = t.compile(&format!("{name}.rcgu.{extension}"), source, flags);
                object.to_string_lossy().into_owned()
            })
            .collect();
        t.inputs.extend(archive.iter().cloned());
    };
    build(&mut t, false);
    assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
    build(&mut t, true);
    let relinked = t.link("out.wasm", &[]);
    let scratch = t.link("scratch/out.wasm", &[]);
    let log = String::from_utf8_lossy(&relinked.stderr).into_owned();
    if !scratch.status.success() {
        assert!(!relinked.status.success(), "a scratch link fails, the relink does not: {log}");
        return;
    }
    assert!(relinked.status.success(), "{log}");
    let (Some(ran), Some(fresh)) = (behaviour(&t.path("out.wasm")), behaviour(&t.path("scratch/out.wasm"))) else {
        return;
    };
    assert_eq!(ran, fresh, "the relinked module behaves unlike a scratch link: {log}");
    let custom = |name| custom_section_bytes(&std::fs::read(t.path(name)).unwrap());
    assert_eq!(custom("out.wasm"), custom("scratch/out.wasm"), "custom sections differ from a scratch link: {log}");
}

/// A member with a constructor that an edit stops asking for goes, though an
/// unchanged unit still refers to it weakly: that reference is then null.
#[test]
fn weak_references_keep_no_member_an_edit_stops_requesting() {
    let hub = "int f(void); __attribute__((weak)) int part(void); int order;
        __attribute__((export_name(\"t_run\"))) int t_run(void) { return f() + (part ? part() : 1000) + order; }";
    let member = "extern int order; __attribute__((constructor)) static void start(void) { order += 10; }
        int part(void) { return 7; }";
    let uses = "int part(void); int f(void) { return part() * 100; }";
    relinks_as_scratch(&[], &[("hub", hub, hub), ("f", uses, "int f(void) { return 3; }")], &[&[member]]);
}

/// The same goes for a member that only such a member asks for.
#[test]
fn members_go_with_the_only_member_that_requests_them() {
    let hub = "int f(void); __attribute__((weak)) int part(void);
        __attribute__((export_name(\"t_run\"))) int t_run(void) { return f() + (part ? part() : 1000); }";
    let whole = "int part(void); int whole(void) { return part() + 1; }";
    let part = "int part(void) { return 7; }";
    let uses = "int whole(void); int f(void) { return whole() * 100; }";
    let units = [("hub", hub, hub), ("f", uses, "int f(void) { return 3; }")];
    relinks_as_scratch(&[], &units, &[&[whole, part]]);
    let alone = "int f(void); __attribute__((export_name(\"t_run\"))) int t_run(void) { return f(); }";
    let units = [("hub", alone, alone), ("f", uses, "int f(void) { return 3; }")];
    let hidden = "int part(void); __attribute__((visibility(\"hidden\"))) int whole(void) { return part() + 1; }";
    relinks_as_scratch(&["--export-dynamic"], &units, &[&[hidden, part]]);
}

/// `__rodata_start` and `__rodata_end` keep their values, so constants that an
/// edit adds or makes writable stay on their side of them.
#[test]
fn read_only_data_stays_between_its_bounds() {
    let hub = "extern const char __rodata_start[], __rodata_end[]; const int *p(void); const int first[2] = {1, 2};
        __attribute__((export_name(\"t_run\"))) int t_run(void) {
            const char *at = (const char *)p(); return first[1] + 10 * (__rodata_start <= at && at < __rodata_end); }";
    let constant = "const int table[4] = {1, 2, 3, 4}; const int *p(void) { return table; }";
    let variable = "int table[4] = {1, 2, 3, 4}; const int *p(void) { return table; }";
    let larger = "const int more[40] = {5, 6}; const int *p(void) { return more; }";
    for (before, after) in [(variable, constant), (constant, variable), (constant, larger)] {
        relinks_as_scratch(&[], &[("hub", hub, hub), ("p", before, after)], &[]);
        relinks_as_scratch(&["--export-all"], &[("hub", hub, hub), ("p", before, after)], &[]);
    }
}

/// An edit that takes out the last definition of an exception tag takes its export out too.
#[test]
fn a_tag_an_edit_stops_defining_is_no_longer_exported() {
    let hub = "int f(int); __attribute__((export_name(\"t_run\"))) int t_run(void) { return f(1); }";
    // In assembly, as whether C defines the tag it throws depends on Clang's version.
    let throws = ".tagtype __cpp_exception i32\n.globl __cpp_exception\n.weak __cpp_exception\n\
        .section .text.f,\"\",@\n.globl f\nf:\n.functype f (i32) -> (i32)\n\
        local.get 0\ni32.const 1\ni32.gt_s\nif\nlocal.get 0\nthrow __cpp_exception\nend_if\n\
        local.get 0\ni32.const 1\ni32.add\nend_function\n.section .text.tag,\"\",@\n__cpp_exception:\n";
    relinks_as_scratch(&["--export-dynamic"], &[("hub", hub, hub), ("f", throws, "int f(int x) { return x; }")], &[]);
}

/// A member that an edit comes to need brings its custom sections, and those of
/// several members keep the order in which a full link loads them.
#[test]
fn a_member_an_edit_loads_brings_its_custom_sections() {
    let member = "__asm__(\".section .custom_section.notes,\\\"\\\",@\\n.ascii \\\"member\\\"\\n.text\\n\");
        int part(void) { return 7; }";
    let before = "__attribute__((export_name(\"t_run\"))) int t_run(void) { return 1; }";
    let after = "int part(void); __attribute__((export_name(\"t_run\"))) int t_run(void) { return part(); }";
    relinks_as_scratch(&[], &[("hub", before, after)], &[&[member]]);
    let other = &member.replace("\\\"member", "\\\"other").replace("part", "rest");
    let rest = "int rest(void); __attribute__((export_name(\"t_run\"))) int t_run(void) { return rest(); }";
    let both = "int part(void), rest(void); __attribute__((export_name(\"t_run\"))) int t_run(void) {
        return part() + rest(); }";
    relinks_as_scratch(&[], &[("hub", rest, both)], &[&[member, other]]);
}

/// Constructors run in the order in which a full link loads the archive members
/// that have them, though an edit to the archive or an object changes it.
#[test]
fn constructors_run_in_the_order_members_load() {
    if skip() {
        return;
    }
    let hub = |declared: &str, more: &str| {
        format!(
            "unsigned order; {declared} int k(void) {{ return f2() + 3; }} {more}
             __attribute__((export_name(\"t_run\"))) unsigned t_run(void) {{ return order + f1() + f2(); }}"
        )
    };
    let member = |i: u32, more: &str| {
        format!(
            "extern unsigned order; int f3(void); {more} int f{i}(void) {{ return 0; }}
             __attribute__((constructor)) static void start(void) {{ order = order * 10 + {i}; }}"
        )
    };
    let (up, down) = ("int f1(void), f2(void), f3(void);", "int f2(void), f1(void), f3(void);");
    let first = "int f3(void); int j(void) { return f3(); }";
    // Before and after: the hub, the archive's members, whether it comes first.
    let cases = [
        ((hub(up, ""), [1, 2, 3], ""), (hub(up, ""), [2, 1, 3], ""), false),
        ((hub(up, first), [1, 2, 3], ""), (hub(up, first), [3, 1, 2], ""), false),
        ((hub(up, ""), [1, 2, 3], ""), (hub(down, ""), [1, 2, 3], ""), true),
        // The first member asks for the last, and then the hub does or the member stops.
        ((hub(up, ""), [1, 2, 3], "int g(void) { return f3(); }"), (hub(up, first), [1, 2, 3], ""), false),
        ((hub(up, first), [1, 2, 3], ""), (hub(up, first), [1, 2, 3], "int g(void) { return f3(); }"), false),
    ];
    for (i, (before, after, archive_first)) in cases.into_iter().enumerate() {
        let mut t = Relink::new(&["--incremental"]);
        let build = |t: &mut Relink, (hub, members, more): &(String, [u32; 3], &str)| {
            let flags = ["-O1", "-ffunction-sections"];
            let object = t.compile("hub.rcgu.c", hub, &flags).to_string_lossy().into_owned();
            let mut compile =
                |&i: &u32| t.compile(&format!("m{i}.rcgu.c"), &member(i, if i == 1 { more } else { "" }), &flags);
            let objects: Vec<_> = members.iter().map(&mut compile).collect();
            let archive = t.path("libm.rlib");
            let _ = std::fs::remove_file(&archive);
            assert!(pack_archive(&archive, &objects), "llvm-ar");
            t.inputs = vec![object, archive.to_string_lossy().into_owned()];
            if archive_first {
                t.inputs.reverse();
            }
        };
        build(&mut t, &before);
        assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
        build(&mut t, &after);
        let relinked = t.link("out.wasm", &[]);
        let scratch = t.link("scratch/out.wasm", &[]);
        let log = String::from_utf8_lossy(&relinked.stderr).into_owned();
        assert!(relinked.status.success() && scratch.status.success(), "{log}");
        let ran = (behaviour(&t.path("out.wasm")), behaviour(&t.path("scratch/out.wasm")));
        assert_eq!(ran.0, ran.1, "case {i}: {log}");
    }
}

/// A function kept only by `used` is a root like an export: an edit that
/// makes it one no more, or drops its way to an import, drops the import.
#[test]
fn imports_only_a_used_function_reaches_go_with_it() {
    let main = "__attribute__((export_name(\"t_run\"))) int t_run(void) { return 1; }\n";
    let unit = |attribute: &str, body: &str| {
        format!(
            "__attribute__((import_module(\"env\"), import_name(\"host\"))) extern int host(int);\n\
             __attribute__((noinline)) int inner(int x) {{ return host(x) + 1; }}\n\
             {attribute} int kept(int x) {{ return {body}; }}\n"
        )
    };
    let (used, calls) = ("__attribute__((used))", "inner(x) * 3");
    for (before, after) in [
        (unit(used, calls), unit("", calls)),
        (unit(used, calls), unit(used, "x * 3")),
        (unit("__attribute__((used)) static", calls), unit("__attribute__((used)) static", "x * 3")),
    ] {
        relinks_as_scratch(&["--no-entry"], &[("main", main, main), ("unit", &before, &after)], &[]);
    }
    let data = |attribute: &str| {
        unit("", &format!("x; }}\n{attribute} int (*way)(int) = inner;\nint other(void) {{ return 0"))
    };
    relinks_as_scratch(&["--no-entry"], &[("main", main, main), ("unit", &data(used), &data(""))], &[]);
}

/// The module's custom sections, but for debug information, names and
/// the incremental image's own.
fn custom_section_bytes(bytes: &[u8]) -> Vec<(String, Vec<u8>)> {
    let mut input = bald_wasm_binary::binary::Reader::new(&bytes[8..]);
    let mut sections = Vec::new();
    while !input.done() {
        let kind = input.byte().unwrap();
        let len = input.u32().unwrap();
        let mut payload = bald_wasm_binary::binary::Reader::new(input.take(len as usize).unwrap());
        if kind != 0 {
            continue;
        }
        let name_len = payload.u32().unwrap();
        let name = String::from_utf8(payload.take(name_len as usize).unwrap().to_vec()).unwrap();
        let skipped = ["name", "producers", "target_features", "bald.room"];
        if name.starts_with(".debug") || skipped.contains(&name.as_str()) {
            continue;
        }
        let mut rest = Vec::new();
        while !payload.done() {
            rest.push(payload.byte().unwrap());
        }
        sections.push((name, rest));
    }
    sections
}

/// Data kept at its address by name whose alignment the edit raised moves
/// to an address with that alignment.
#[test]
fn re_placed_data_takes_a_raised_alignment() {
    let a = "extern int g[8];\nint adata[3] = {5, 6, 7};\nint bf(void);\n\
             __attribute__((export_name(\"t_a\"))) int t_a(void) { return ((unsigned long)g % 64) + bf() + adata[1]; }\n";
    let b1 = "int g[8] = {1};\nint pad[3] = {1, 2, 3};\nint bf(void) { return pad[1]; }\n";
    let b2 = "int pad[3] = {1, 2, 3};\n_Alignas(64) int g[8] = {1};\nint h(void) { return 0; }\n\
              int bf(void) { return h() + ((unsigned long)g % 64) * 100; }\n";
    relinks_as_scratch(&[], &[("a", a, a), ("b", b1, b2)], &[]);
}

/// A function whose type an edit changes, which an unchanged unit calls
/// with the old one: a full link makes that call trap.
#[test]
fn a_function_changing_type_under_an_unchanged_caller_links_as_in_full() {
    let a = "int f(int);\n__attribute__((export_name(\"t_a\"))) int t_a(void) { return f(5); }\n";
    let b1 = "int f(int x) { return x + 1; }\n";
    let b2 = "volatile int s;\nint g(void) { return s; }\nfloat f(float x) { return x + 2 + g(); }\n";
    relinks_as_scratch(&[], &[("a", a, a), ("b", b1, b2)], &[]);
}

/// An edited unit calling another unit's function with another type: a
/// full link makes the call trap; the module must stay valid.
#[test]
fn a_call_of_another_type_links_as_in_full() {
    let a = "int f(int x) { return x + 1; }\nint bf(void);\n\
             __attribute__((export_name(\"t_a\"))) int t_a(void) { return bf() + f(1); }\n";
    let b1 = "int bf(void) { return 0; }\n";
    let b2 = "float f(float);\nint h(void) { return 7; }\nint bf(void) { return h() + (int)f(2.0f); }\n";
    relinks_as_scratch(&[], &[("a", a, a), ("b", b1, b2)], &[]);
}

/// An edited unit importing a name another unit imports with another
/// type: a full link refuses it.
#[test]
fn an_import_of_another_type_links_as_in_full() {
    let a = "int ext(int);\nint bf(void);\n\
             __attribute__((export_name(\"t_a\"))) int t_a(void) { return ext(1) + bf(); }\n";
    let b1 = "int bf(void) { return 0; }\n";
    let b2 = "double ext(double);\nint h(void) { return 3; }\nint bf(void) { return (int)ext(2.0) + h(); }\n";
    relinks_as_scratch(&["--allow-undefined"], &[("a", a, a), ("b", b1, b2)], &[]);
}

/// Two edited units newly defining one strong name: a full link refuses
/// the duplicate.
#[test]
fn a_duplicate_two_edits_define_is_refused() {
    let a1 = "int bf(void);\n__attribute__((export_name(\"t_a\"))) int t_a(void) { return bf(); }\n";
    let a2 = "int bf(void);\nint dup(void) { return 1; }\n\
              __attribute__((export_name(\"t_a\"))) int t_a(void) { return bf(); }\n";
    let b1 = "int bf(void) { return 0; }\n";
    let b2 = "int dup(void) { return 2; }\nint bf(void) { return dup(); }\n";
    relinks_as_scratch(&[], &[("a", a1, a2), ("b", b1, b2)], &[]);
}

const CTOR_ORDER: &str = "int order[8], n;\nvoid __wasm_call_ctors(void);\n\
    __attribute__((export_name(\"t_a\"))) int t_a(void) {\n\
    __wasm_call_ctors(); int r = 0; for (int i = 0; i < n; i++) r = r * 10 + order[i]; return r; }\n";

/// Constructors of one priority run in the order the link meets them: an
/// edit that reorders them in a unit changes the order.
#[test]
fn constructors_reordered_in_a_unit_run_in_their_new_order() {
    let b1 = "extern int order[8], n;\n__attribute__((constructor)) static void x(void) { order[n++] = 1; }\n\
              __attribute__((constructor)) static void y(void) { order[n++] = 2; }\n";
    let b2 = "extern int order[8], n;\nint h(void) { return 3; }\n\
              __attribute__((constructor)) static void y(void) { order[n++] = 2; }\n\
              __attribute__((constructor)) static void x(void) { order[n++] = 1 + h() - 3; }\n";
    relinks_as_scratch(&[], &[("a", CTOR_ORDER, CTOR_ORDER), ("b", b1, b2)], &[]);
}

/// Two edited units trading their constructors change the order they run in.
#[test]
fn constructors_traded_between_units_run_in_their_new_order() {
    let one = "extern int order[8], n;\n__attribute__((constructor)) static void ia(void) { order[n++] = 1; }\n";
    let two = "extern int order[8], n;\n__attribute__((constructor)) static void ib(void) { order[n++] = 2; }\n";
    relinks_as_scratch(&[], &[("a", one, two), ("b", two, one), ("c", CTOR_ORDER, CTOR_ORDER)], &[]);
}

const WEAK_USER: &str = "__attribute__((weak)) int cfg = 1;\n__attribute__((weak)) int wf(void) { return 1; }\n\
    int bf(void);\n__attribute__((export_name(\"t_a\"))) int t_a(void) { return cfg * 10 + wf() + bf() * 100; }\n";
const STRONG_MEMBER: &str = "int cfg = 2;\nint wf(void) { return 2; }\nint mfunc(void) { return 5; }\n";

/// An archive member an edit comes to use overrides the weak definitions
/// it has strong ones of.
#[test]
fn a_member_an_edit_loads_overrides_weak_definitions() {
    let b1 = "int bf(void) { return 0; }\n";
    let b2 = "int mfunc(void);\nint bf(void) { return mfunc(); }\n";
    relinks_as_scratch(&[], &[("a", WEAK_USER, WEAK_USER), ("b", b1, b2)], &[&[STRONG_MEMBER]]);
}

/// Two units' copies of `g`, a weak and a strong one, both left out as
/// unused. An edit comes to use another definition of the weak copy's unit:
/// pulling that unit in must not bind `g` to its weak copy, as a full link
/// loads the strong one.
#[test]
fn a_pulled_units_weak_copy_does_not_win_over_a_strong_one_left_out() {
    let a = "int ga = -66551;\nint g __attribute__((weak)) = -35417;\nint *g_p = &g;\n";
    let b = "int gb = 92230;\nint g = 1122;\n";
    let c1 = "__attribute__((export_name(\"t_c\"))) int t_c(void) { return 0; }\n";
    // `q`, whose first name is `ga`, is the data the re-place looks at first.
    let c2 = "extern int ga, g, gb;\nint *p[] = {&g, &ga};\nint *q[] = {&ga, &gb};\n\
              __attribute__((export_name(\"t_c\"))) int t_c(void) { int r = *p[0]; *p[0] += 7; *q[1] += 7; return r * 10 + g; }\n";
    relinks_as_scratch(&[], &[("a", a, a), ("b", b, b), ("c", c1, c2)], &[]);
}

/// A unit's weak `g` loses to another unit's strong one, which an unchanged
/// unit uses. The edit drops the strong one: the weak one takes its place,
/// so the unchanged unit reads it, as a fresh link binds it.
#[test]
fn a_weak_copy_that_takes_over_a_dropped_strong_one_keeps_its_place() {
    let weak =
        |k: i32| format!("int g __attribute__((weak)) = 39447;\nint *g_p = &g;\nint fa(int x) {{ return x * {k}; }}\n");
    let (a1, a2) = (weak(62), weak(68));
    let b1 = "int g = 4141;\nint fb(int x) { return x * 81 + 87; }\n";
    let b2 = "int fb(int x) { return x * 81 + 87; }\n";
    let user = "extern int g;\nstatic int *const p[] = {&g};\n\
                __attribute__((export_name(\"t_a\"))) int t_a(void) { int r = g; *p[0] += 7; return r * 10 + g; }\n";
    relinks_as_scratch(&["--no-gc-sections"], &[("a", &a1, &a2), ("b", b1, b2), ("c", user, user)], &[]);
}

/// A loaded member's weak definition that lost to a unit's strong one wins
/// once an edit drops the strong one, for the member's own calls too.
#[test]
fn a_members_losing_weak_definition_wins_once_an_edit_drops_the_strong_one() {
    let a = "int mentry(int);\nint bf(void);\n\
             __attribute__((export_name(\"t_a\"))) int t_a(void) { return mentry(3) * 100 + bf(); }\n";
    let b1 = "int f(int x) { return x * 7 + 1; }\nint bf(void) { return 4; }\n";
    let b2 = "int bf(void) { return 4; }\n";
    let member = "__attribute__((weak)) int f(int x) { return x * 5 + 2; }\nint mentry(int x) { return f(x); }\n";
    relinks_as_scratch(&[], &[("a", a, a), ("b", b1, b2)], &[&[member]]);
}

/// A member whose last use an edit removes is no longer loaded: its
/// overrides go.
#[test]
fn a_member_an_edit_stops_using_no_longer_overrides() {
    let b1 = "int mfunc(void);\nint bf(void) { return mfunc(); }\n";
    let b2 = "int h(void) { return 7; }\nint bf(void) { return h(); }\n";
    relinks_as_scratch(&[], &[("a", WEAK_USER, WEAK_USER), ("b", b1, b2)], &[&[STRONG_MEMBER]]);
}

/// A member whose last use an edit removes is no longer loaded: its
/// constructor no longer runs.
#[test]
fn a_member_an_edit_stops_using_runs_no_constructor() {
    let a = "void __wasm_call_ctors(void);\nint flag;\nint bf(void);\n\
             __attribute__((export_name(\"t_a\"))) int t_a(void) { __wasm_call_ctors(); return flag * 10 + bf(); }\n";
    let b1 = "int mfunc(void);\nint bf(void) { return mfunc(); }\n";
    let b2 = "int h(void) { return 7; }\nint bf(void) { return h(); }\n";
    let member = "extern int flag;\n__attribute__((constructor)) static void init(void) { flag = 9; }\n\
                  int mfunc(void) { return 5; }\n";
    relinks_as_scratch(&[], &[("a", a, a), ("b", b1, b2)], &[&[member]]);
}

/// A member can list a constructor of which a unit has the copy that the link
/// uses. It runs for the member while the link uses the member, or else while
/// something else keeps the function.
#[test]
fn a_constructor_a_member_shares_runs_as_often_as_in_a_full_link() {
    let shared = |attribute: &str| {
        format!("extern int count; __attribute__(({attribute}weak)) void shared(void) {{ count++; }}\n")
    };
    let hub = "void __wasm_call_ctors(void); int count; int f(int);
        __attribute__((export_name(\"t_run\"))) int t_run(void) { __wasm_call_ctors(); return count * 10 + f(1); }";
    let copy = &format!("{} int plain(int x) {{ return x; }}", shared(""));
    let member = &format!("{} int part(int x) {{ return x + 1; }}", shared("constructor,"));
    // Dead code that loads the member.
    let loads = "int part(int); int dead(int x) { return part(x); }\n";
    let uses = &format!("{loads} int f(int x) {{ return part(x); }}");
    let unused = &format!("{loads} int plain(int); int f(int x) {{ return plain(x); }}");
    relinks_as_scratch(&[], &[("hub", hub, hub), ("copy", copy, copy), ("f", uses, unused)], &[&[member]]);
    relinks_as_scratch(&[], &[("hub", hub, hub), ("copy", copy, copy), ("f", unused, uses)], &[&[member]]);

    // Another unit loads the member, and the edit changes what calls the function.
    let calls = "int plain(int); void shared(void); int f(int x) { if (x > 5) shared(); return plain(x); }";
    let does_not = "int plain(int); int f(int x) { return plain(x); }";
    let keeps = &format!("{copy} int more(int x) {{ if (x) shared(); return x; }}");
    let through = "int plain(int), more(int); int f(int x) { return x > 5 ? more(x) : plain(x); }";
    for (before, after) in [(calls, does_not), (does_not, calls), (does_not, through), (through, does_not)] {
        let units = [("hub", hub, hub), ("copy", keeps, keeps), ("loads", loads, loads), ("f", before, after)];
        relinks_as_scratch(&[], &units, &[&[member]]);
    }
}

/// A weak undefined reference loads no archive member: it stays null.
#[test]
fn a_weak_reference_an_edit_adds_loads_no_member() {
    let a = "int bf(void);\n__attribute__((export_name(\"t_a\"))) int t_a(void) { return bf(); }\n";
    let b1 = "int bf(void) { return 0; }\n";
    let b2 = "__attribute__((weak)) int opt(void);\nint h(void) { return 7; }\n\
              int bf(void) { return h() + (opt ? opt() * 100 : 1000); }\n";
    relinks_as_scratch(&[], &[("a", a, a), ("b", b1, b2)], &[&["int opt(void) { return 5; }\n"]]);
}

/// Units' local wasm globals of one name stay each unit's own.
#[test]
fn local_globals_of_one_name_stay_their_units() {
    let global = "__asm__(\".globaltype myg, i32\\nmyg:\\n\");\n";
    let a = format!(
        "{global}int getg(void) {{ int r; __asm__ volatile(\"global.get myg\\nlocal.set %0\" : \"=r\"(r)); return r; }}\n\
         void setg(int v) {{ __asm__ volatile(\"local.get %0\\nglobal.set myg\" :: \"r\"(v)); }}\nint bf(void);\n\
         __attribute__((export_name(\"t_a\"))) int t_a(void) {{ setg(5); return bf() * 10 + getg(); }}\n"
    );
    let b = |k: i32, extra: &str, plus: &str| {
        format!(
            "{global}{extra}int bf(void) {{ int r; __asm__ volatile(\"i32.const {k}\\nglobal.set myg\\nglobal.get myg\\n\
             local.set %0\" : \"=r\"(r)); return r{plus}; }}\n"
        )
    };
    let (b1, b2) = (b(3, "", ""), b(4, "int h(void) { return 1; }\n", " + h()"));
    relinks_as_scratch(&[], &[("b", &b1, &b2), ("a", &a, &a)], &[]);
}

/// An import an edit stops using is no longer imported.
#[test]
fn an_import_nothing_uses_any_more_goes() {
    let a = "int bf(void);\n__attribute__((export_name(\"t_a\"))) int t_a(void) { return bf(); }\n";
    let b1 = "int ext(int);\nint bf(void) { return ext(1); }\n";
    let b2 = "int h(void) { return 7; }\nint bf(void) { return h(); }\n";
    relinks_as_scratch(&["--allow-undefined"], &[("a", a, a), ("b", b1, b2)], &[]);
}

/// Link `units` (name, source before, source after; compiled with `cflags`
/// in this order) with `flags`, edit every unit whose source changes and
/// relink into `out.wasm`, which must re-place; then link the edited inputs
/// to `scratch/out.wasm`. Returns the inputs and the relink's log.
#[track_caller]
fn re_placed(flags: &[&str], cflags: &[&str], units: &[(&str, &str, &str)]) -> (Relink, String) {
    let mut t = Relink::new(&[&["--incremental"], flags].concat());
    let build = |t: &mut Relink, after: bool| {
        t.inputs = (units.iter())
            .map(|&(name, before, edited)| {
                if let Some(parent) = Path::new(name).parent() {
                    std::fs::create_dir_all(t.path(&parent.to_string_lossy())).unwrap();
                }
                t.compile(name, if after { edited } else { before }, cflags).to_string_lossy().into_owned()
            })
            .collect();
    };
    build(&mut t, false);
    assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
    build(&mut t, true);
    let relinked = t.link("out.wasm", &[]);
    let log = String::from_utf8_lossy(&relinked.stderr).into_owned();
    assert_eq!(verdict(&relinked), Verdict::Replace, "{log}");
    assert_eq!(verdict(&t.link("scratch/out.wasm", &[])), Verdict::Full);
    (t, log)
}

/// [`re_placed`], then the relinked module must behave as the scratch link.
#[track_caller]
fn re_places_behave_as_scratch(flags: &[&str], cflags: &[&str], units: &[(&str, &str, &str)]) {
    if skip() {
        return;
    }
    let (t, log) = re_placed(flags, cflags, units);
    let (Some(ran), Some(fresh)) = (behaviour(&t.path("out.wasm")), behaviour(&t.path("scratch/out.wasm"))) else {
        return;
    };
    assert_eq!(ran, fresh, "the re-placed module behaves unlike a scratch link: {log}");
}

/// A unit with a static constructor `init`, setting `v<name>` to `value`.
fn ctor_unit(name: &str, value: i32, extra: &str) -> String {
    format!(
        "int v{name};\n__attribute__((noinline)) int get{name}(int x) {{ volatile int v = x; return v; }}\n\
         __attribute__((constructor)) static void init(void) {{ v{name} = get{name}({value}); }}\n\
         __attribute__((export_name(\"t_{name}\"))) int t_{name}(void) {{ return v{name}; }}\n{extra}"
    )
}

/// Each re-placed unit's static constructor is the one the constructors
/// call, even where two units' constructors share a local name.
#[test]
fn re_placed_constructors_of_one_local_name_run_their_new_bodies() {
    let (a1, a2) = (ctor_unit("a", 10, ""), ctor_unit("a", 11, "int spare_a(int x) { return x * 3; }\n"));
    let (b1, b2) = (ctor_unit("b", 20, ""), ctor_unit("b", 21, "int spare_b(int x) { return x * 5; }\n"));
    re_places_behave_as_scratch(&[], &["-O1"], &[("a.rcgu.c", &a1, &a2), ("b.rcgu.c", &b1, &b2)]);
}

/// C++ dynamic initialisers of two units with one file name share the
/// local name `_GLOBAL__sub_I_<file>`; each re-placed unit's initialiser
/// is the one the constructors call.
#[test]
fn re_placed_cxx_initialisers_of_one_file_name_run_their_new_bodies() {
    let unit = |name: &str, value: i32, extra: &str| {
        format!(
            "extern \"C\" __attribute__((noinline)) int get_{name}(int x) {{ volatile int v = x; return v; }}\n\
             struct S{name} {{ int v; S{name}() : v(get_{name}({value})) {{}} }};\nS{name} s{name};\n\
             extern \"C\" __attribute__((export_name(\"t_{name}\"))) int t_{name}() {{ return s{name}.v; }}\n{extra}"
        )
    };
    let (x1, x2) = (unit("x", 10, ""), unit("x", 11, "extern \"C\" int spare_x(int a) { return a * 3; }\n"));
    let (y1, y2) = (unit("y", 20, ""), unit("y", 21, "extern \"C\" int spare_y(int a) { return a * 5; }\n"));
    re_places_behave_as_scratch(
        &[],
        &["-O1", "-fno-exceptions"],
        &[("x/util.rcgu.cpp", &x1, &x2), ("y/util.rcgu.cpp", &y1, &y2)],
    );
}

/// A constructor whose type an edit changes is still the one the
/// constructors call.
#[test]
fn a_re_placed_constructor_changing_type_runs_its_new_body() {
    let unit = |ty: &str, value: i32, tail: &str| {
        format!(
            "int va;\n__attribute__((noinline)) int geta(int x) {{ volatile int v = x; return v; }}\n\
             __attribute__((constructor)) static {ty} init(void) {{ va = geta({value}); {tail} }}\n\
             __attribute__((export_name(\"t_a\"))) int t_a(void) {{ return va; }}\n"
        )
    };
    let (a1, a2) = (unit("int", 10, "return 0;"), unit("void", 11, ""));
    let b = "__attribute__((export_name(\"t_other\"))) int t_other(void) { return 4; }\n";
    re_places_behave_as_scratch(&[], &["-O1"], &[("a.rcgu.c", &a1, &a2), ("b.rcgu.c", b, b)]);
}

/// A static function an edit adds with the local name of a later unit's
/// constructor is not called as that constructor.
#[test]
fn a_new_function_named_as_another_units_constructor_is_not_run_as_it() {
    let z = |value: i32| {
        format!(
            "int va, hits;\n__attribute__((noinline)) int geta(int x) {{ volatile int v = x; return v; }}\n\
             __attribute__((constructor)) static void init(void) {{ va = geta({value}); }}\n\
             __attribute__((export_name(\"t_a\"))) int t_a(void) {{ return va * 1000 + hits; }}\n"
        )
    };
    let b1 = "extern int hits;\n__attribute__((export_name(\"t_b\"))) int t_b(void) { return 5; }\n";
    let b2 = "extern int hits;\n__attribute__((noinline)) static void init(void) { hits += 7; }\n\
              __attribute__((export_name(\"t_b\"))) int t_b(void) { init(); return 5; }\n";
    let (z1, z2) = (z(10), z(11));
    re_places_behave_as_scratch(&[], &["-O1"], &[("b.rcgu.c", b1, b2), ("z.rcgu.c", &z1, &z2)]);
}

/// In a module with constructors an export runs through a wrapper that
/// calls them first; an exported function whose type an edit changes is
/// exported with its new type and body.
#[test]
fn an_export_changing_type_beside_constructors_runs_its_new_body() {
    let a = "int counter;\n__attribute__((noinline)) int get(int x) { volatile int v = x; return v; }\n\
             __attribute__((constructor)) static void init(void) { counter = get(10); }\n";
    let b1 = "extern int counter;\n__attribute__((export_name(\"t_run\"))) int run(void) { return counter + 1; }\n";
    let b2 = "extern int counter;\n\
              __attribute__((export_name(\"t_run\"))) long long run(void) { return counter + 2; }\n";
    re_places_behave_as_scratch(&[], &["-O1"], &[("a.rcgu.c", a, a), ("b.rcgu.c", b1, b2)]);
}

/// Each re-placed unit's exported static function is the one exported,
/// even where two units' functions share a local name.
#[test]
fn re_placed_static_exports_of_one_local_name_export_their_new_bodies() {
    let unit = |name: &str, value: i32, extra: &str| {
        format!("__attribute__((export_name(\"t_{name}\"))) static int helper(void) {{ return {value}; }}\n{extra}")
    };
    let (a1, a2) = (unit("a", 10, ""), unit("a", 11, "int spare_a(int x) { return x * 3; }\n"));
    let (b1, b2) = (unit("b", 20, ""), unit("b", 21, "int spare_b(int x) { return x * 5; }\n"));
    re_places_behave_as_scratch(&[], &["-O1"], &[("a.rcgu.c", &a1, &a2), ("b.rcgu.c", &b1, &b2)]);
}

const DEBUG_RUN_C: &str =
    "int helper(int *x);\n__attribute__((export_name(\"run\"))) int run(void) { int v = 5; return helper(&v); }\n";
const DEBUG_HELPER_C: &str = "int helper(int *x) { return *x + 1; }\n";
const DEBUG_HELPER_EXTRA_C: &str = "int helper(int *x) { return *x + 1; }\nint extra(int z) { return z * 7; }\n";

/// The `DW_AT_frame_base` lines llvm-dwarfdump prints for the module at
/// `path`, when it is available.
fn frame_bases(path: &Path) -> Option<Vec<String>> {
    let out = ["llvm-dwarfdump-22", "llvm-dwarfdump"].iter().find_map(|tool| {
        let out = Command::new(tool).arg("--debug-info").arg(path).output().ok()?;
        out.status.success().then_some(out)
    })?;
    let text = String::from_utf8_lossy(&out.stdout);
    Some(text.lines().filter(|line| line.contains("DW_AT_frame_base")).map(|line| line.trim().to_owned()).collect())
}

/// A re-placed function's frame base names the stack pointer global, as a
/// full link's does.
#[test]
fn re_placed_frame_bases_name_the_stack_pointer() {
    if skip() {
        return;
    }
    let (t, log) = re_placed(
        &["--stack-first"],
        &["-O1", "-g"],
        &[("a.rcgu.c", DEBUG_RUN_C, DEBUG_RUN_C), ("b.rcgu.c", DEBUG_HELPER_C, DEBUG_HELPER_EXTRA_C)],
    );
    let (Some(ran), Some(fresh)) = (frame_bases(&t.path("out.wasm")), frame_bases(&t.path("scratch/out.wasm"))) else {
        eprintln!("skipping: llvm-dwarfdump unavailable");
        return;
    };
    assert!(!fresh.is_empty());
    assert!(!ran.iter().any(|line| line.contains("0xffffffff")), "{ran:#?}\n{log}");
    assert_eq!(ran, fresh, "{log}");
}

/// The `DW_AT_low_pc` lines llvm-dwarfdump prints for the module at
/// `path`, when it is available.
fn low_pcs(path: &Path) -> Option<Vec<String>> {
    let out = ["llvm-dwarfdump-22", "llvm-dwarfdump"].iter().find_map(|tool| {
        let out = Command::new(tool).arg("--debug-info").arg(path).output().ok()?;
        out.status.success().then_some(out)
    })?;
    let text = String::from_utf8_lossy(&out.stdout);
    Some(text.lines().filter(|line| line.contains("DW_AT_low_pc")).map(|line| line.trim().to_owned()).collect())
}

/// A function of an unchanged unit the link left out, which an edit comes
/// to call, has debug information describing where the re-place put it.
#[test]
fn re_placed_functions_of_unchanged_units_keep_their_debug_information() {
    if skip() {
        return;
    }
    let run = |extra: &str| {
        format!(
            "int helper(int *x);\nint spare(int y);\n\
             __attribute__((export_name(\"run\"))) int run(void) {{ int v = 5; return helper(&v){extra}; }}\n"
        )
    };
    let b = "int helper(int *x) { return *x + 1; }\n\
             int spare(int y) { volatile int v = y; return v * 5 + 3; }\n";
    let (a1, a2) = (run(""), run(" + spare(v)"));
    let (t, log) = re_placed(&["--stack-first"], &["-O1", "-g"], &[("a.rcgu.c", &a1, &a2), ("b.rcgu.c", b, b)]);
    let (Some(ran), Some(fresh)) = (low_pcs(&t.path("out.wasm")), low_pcs(&t.path("scratch/out.wasm"))) else {
        eprintln!("skipping: llvm-dwarfdump unavailable");
        return;
    };
    let dead = |lines: &[String]| lines.iter().filter(|line| line.contains("dead code")).count();
    assert_eq!(dead(&fresh), 0, "{fresh:#?}");
    assert_eq!(dead(&ran), 0, "{ran:#?}\n{log}");
    assert_eq!(ran.len(), fresh.len(), "{log}");
}

/// The lines llvm-dwarfdump prints for `section` of the module at `path`
/// that `keep` selects, when it is available.
fn dwarf_lines(path: &Path, section: &str, keep: impl Fn(&str) -> bool) -> Option<Vec<String>> {
    let out = ["llvm-dwarfdump-22", "llvm-dwarfdump"].iter().find_map(|tool| {
        let out = Command::new(tool).arg(section).arg(path).output().ok()?;
        out.status.success().then_some(out)
    })?;
    let text = String::from_utf8_lossy(&out.stdout);
    Some(text.lines().filter(|line| keep(line)).map(|line| line.trim().to_owned()).collect())
}

/// Room in a function's body belongs to the function in its debug
/// information: Binaryen, which rewrites DWARF 4 after its passes, knows a
/// function's end by its body's, and made every other end 0x100000000.
#[test]
fn debug_ranges_of_functions_with_room_end_with_their_bodies() {
    if skip() {
        return;
    }
    let a = "int f(int);\nint spare(int);\n__attribute__((export_name(\"run\"))) int run(void) { return f(3); }\n";
    let a2 = a.replace("f(3)", "f(3) + spare(1)");
    let b1 = "int f(int x) { return x * 5; }\n";
    let grow: String = (0..60).map(|i| format!("  x = x * {} + (x >> 3);\n", i % 7 + 2)).collect();
    let b2 = format!(
        "__attribute__((noinline)) static int h(int x) {{ return x - 1; }}\nint f(int x) {{\n{grow}  return h(x);\n}}\n"
    );
    let spare = "int spare(int x) { return x * 9; }\n";
    let units = [("a.rcgu.c", a, a2.as_str()), ("b.rcgu.c", b1, &b2), ("c.rcgu.c", spare, spare)];
    for cflags in [&["-O0", "-gdwarf-4", "-gdwarf-aranges"][..], &["-O1", "-gdwarf-4", "-ffunction-sections"]] {
        let (t, log) = re_placed(&[], cflags, &units);
        for name in ["out.wasm", "scratch/out.wasm"] {
            let pc = |line: &str| line.contains("DW_AT_low_pc") || line.contains("DW_AT_high_pc");
            let Some(lines) = dwarf_lines(&t.path(name), "--debug-info", pc) else {
                eprintln!("skipping: llvm-dwarfdump unavailable");
                return;
            };
            let value = |line: &str| {
                let hex = &line[line.find("(0x").unwrap() + 3..];
                u64::from_str_radix(&hex[..hex.find(|c: char| !c.is_ascii_hexdigit()).unwrap()], 16).unwrap()
            };
            let bytes = std::fs::read(t.path(name)).unwrap();
            let bodies = body_ranges(&bytes);
            let mut ranges = 0;
            for pair in lines.windows(2).filter(|p| p[1].contains("high_pc")) {
                let (low, high) = (value(&pair[0]), value(&pair[1]));
                if low != 0xffff_ffff && low != 0 {
                    assert!(bodies.contains(&(low, high)), "{name}: {pair:?} is no body: {bodies:x?}\n{log}");
                    ranges += 1;
                }
            }
            assert!(ranges >= 4, "{name}: {lines:#?}");
        }
    }
}

/// Where each body starts and ends among CODE's contents, as debug
/// information counts.
fn body_ranges(module: &[u8]) -> Vec<(u64, u64)> {
    let mut code = bald_wasm_binary::binary::Reader::new(wasm_section(module, 10));
    (0..code.u32().unwrap())
        .map(|_| {
            let len = code.blob().unwrap().len();
            ((code.pos - len) as u64, code.pos as u64)
        })
        .collect()
}

/// Neither the code, the names nor the data an edit removed stay in the
/// output, nor the bodies outgrown functions had before.
#[test]
fn re_places_leave_nothing_of_what_an_edit_removed() {
    if skip() {
        return;
    }
    let main = "int f(int);\n__attribute__((export_name(\"run\"))) int run(void) { return f(3); }\n";
    let grown = |marker: u32| -> String {
        (0..40).map(|i| format!("  x = x * {} + {marker} + (x >> 3);\n", i % 7 + 2)).collect()
    };
    // LEB128 makes each marker recognizable in code.
    let marker = |value: i32| {
        let mut leb = vec![0x41];
        bald_wasm_binary::binary::sint(&mut leb, value);
        leb
    };
    let source = |secret: &str, extra: &str, body: &str, result: &str| {
        format!(
            "char secret[] = \"{secret}\";\nint kept = 77;\n{extra}\
             int f(int x) {{\n{body}  return x + secret[1] + kept{result};\n}}\n"
        )
    };
    let removed = "static const int removed_table[4] = {0x53434552, 0x4c424154, 0x44524f57, 1};\n\
                   int removed_data[2] = {0x41544144, 0x4b41454c};\n\
                   __attribute__((noinline)) int removed_function(int x) { return removed_table[x & 3] + removed_data[x & 1] + 11223344; }\n";
    // More calls each time: with the same ones, a patch in place does.
    let steps = [
        source("SECRETPASSWORD-0123456789", removed, "", " + removed_function(x)"),
        source(
            "SECRETPASSWORD-0123456789",
            removed,
            &grown(22334455),
            " + removed_function(x) * removed_function(x + 1)",
        ),
        source(
            "SECRETPASSWORD-0123456789",
            removed,
            &grown(33445566),
            " + removed_function(x) * removed_function(x + 1) * removed_function(x + 2)",
        ),
        source("hi", "", "", ""),
    ];
    let stale: [(usize, &[u8]); 6] = [
        (3, b"PASSWORD"),
        (3, b"RECS"),
        (3, b"DATALEAK"),
        (3, b"removed_function"),
        (3, &marker(11223344)),
        (2, &marker(22334455)),
    ];
    let mut t = Relink::new(&["--incremental"]);
    t.add("a.rcgu.c", main, &["-O0"]);
    t.inputs.push(t.path("b.rcgu.o").to_string_lossy().into_owned());
    for (step, source) in steps.iter().enumerate() {
        t.compile("b.rcgu.c", source, &["-O0"]);
        let relinked = t.link("out.wasm", &[]);
        let log = String::from_utf8_lossy(&relinked.stderr).into_owned();
        assert_eq!(verdict(&relinked), if step == 0 { Verdict::Full } else { Verdict::Replace }, "{step}: {log}");
        assert_eq!(verdict(&t.link("scratch/out.wasm", &[])), Verdict::Full);
        let bytes = std::fs::read(t.path("out.wasm")).unwrap();
        for (gone, what) in stale {
            let found = bytes.windows(what.len()).any(|w| w == what);
            assert!(step < gone || !found, "step {step}: {} stays\n{log}", what.escape_ascii());
        }
        if step == 3 {
            assert!(bytes.windows(marker(33445566).len()).all(|w| w != marker(33445566)), "{log}");
        }
        if let (Some(ran), Some(fresh)) = (run(&t.path("out.wasm")), run(&t.path("scratch/out.wasm"))) {
            assert_eq!(ran, fresh, "step {step}: {log}");
        }
    }
}

/// A replaced unit's address ranges and line programs stop naming the
/// code now there: symbolizers found its blanked unit for a live function.
#[test]
fn re_places_retire_replaced_address_ranges_and_line_programs() {
    if skip() {
        return;
    }
    let main = "int f(int);\n__attribute__((export_name(\"m\"))) int m(void) { return f(10); }\n";
    let x1 = "int g = 5;\nint f(int x) { return x * 3 + g + 1; }\n";
    let x2 = "int g = 9;\nstatic int h(int x) { return x * x; }\nint f(int x) { return h(x) * 3 + g + 1; }\n";
    let (t, log) =
        re_placed(&[], &["-O1", "-g", "-gdwarf-aranges"], &[("main.rcgu.c", main, main), ("x.rcgu.c", x1, x2)]);
    let live = |line: &str| !line.contains("0xffffffff");
    for (section, keep) in [
        ("--debug-aranges", &(|line: &str| line.starts_with('[') && live(line)) as &dyn Fn(&str) -> bool),
        ("--debug-line", &|line: &str| line.contains("end_sequence") && live(line)),
    ] {
        let (Some(ran), Some(fresh)) =
            (dwarf_lines(&t.path("out.wasm"), section, keep), dwarf_lines(&t.path("scratch/out.wasm"), section, keep))
        else {
            eprintln!("skipping: llvm-dwarfdump unavailable");
            return;
        };
        assert!(!fresh.is_empty(), "{section}");
        assert_eq!(ran, fresh, "{section}\n{log}");
    }
}

/// A content build ID hashes the image a re-place leaves, as it would a
/// fresh link's.
#[test]
fn re_places_refresh_content_build_ids() {
    use bald_wasm_binary::build_id::BuildId;
    if skip() {
        return;
    }
    let a = "int f(int);\n__attribute__((export_name(\"run\"))) int run(void) { return f(3); }\n";
    let b2 = "__attribute__((noinline)) int h(int x) { return x + 1; }\nint f(int x) { return h(x) * 7; }\n";
    for (flag, id) in [("--build-id=fast", BuildId::Fast), ("--build-id=sha1", BuildId::Sha1)] {
        let (t, log) =
            re_placed(&[flag], &["-O1"], &[("a.rcgu.c", a, a), ("b.rcgu.c", "int f(int x) { return x * 5; }\n", b2)]);
        let bytes = std::fs::read(t.path("out.wasm")).unwrap();
        let mut section = Vec::new();
        id.append(&mut section).unwrap();
        let mut fresh = bytes[..bytes.len() - section.len()].to_vec();
        id.append(&mut fresh).unwrap();
        assert!(bytes == fresh, "{flag}: the build ID does not hash the re-placed image\n{log}");
        if let Some(result) = run(&t.path("out.wasm")) {
            assert_eq!(result, "28");
        }
    }
}

/// The function names of the module at `path`, by index.
fn function_names(path: &Path) -> Vec<(u32, String)> {
    use bald_wasm_binary::binary::Reader;
    let bytes = std::fs::read(path).unwrap();
    let mut input = Reader::new(&bytes[8..]);
    while !input.done() {
        let kind = input.byte().unwrap();
        let mut payload = Reader::new(input.blob().unwrap());
        if kind != 0 || payload.name_ref().unwrap() != "name" {
            continue;
        }
        while !payload.done() {
            let id = payload.byte().unwrap();
            let mut sub = Reader::new(payload.blob().unwrap());
            if id != 1 {
                continue;
            }
            let count = sub.u32().unwrap();
            return (0..count).map(|_| (sub.u32().unwrap(), sub.name_ref().unwrap().to_owned())).collect();
        }
    }
    Vec::new()
}

/// The number of functions the module at `path` defines; it imports none.
fn function_count(path: &Path) -> u32 {
    use bald_wasm_binary::binary::Reader;
    let bytes = std::fs::read(path).unwrap();
    let mut input = Reader::new(&bytes[8..]);
    while !input.done() {
        let kind = input.byte().unwrap();
        let payload = input.blob().unwrap();
        assert_ne!(kind, 2, "the module imports");
        if kind == 3 {
            return Reader::new(payload).u32().unwrap();
        }
    }
    0
}

/// A function that outgrew its slot is named where its body went.
#[test]
fn re_placed_functions_that_outgrow_their_slots_keep_their_names() {
    if skip() {
        return;
    }
    let a = "int grow(int);\n__attribute__((export_name(\"run\"))) int run(void) { return grow(3); }\n";
    let body = |steps: usize| {
        let mut source = String::from("int helper(int x) { return x + 1; }\nint grow(int x) {\n  int s = x;\n");
        for i in 0..steps {
            source += &format!("  s = s * {} + helper(s >> 3);\n", i % 7 + 2);
        }
        source + "  return s;\n}\nint spare(int x) { return x * 9; }\n"
    };
    let (b1, b2) = (body(2).replace("int spare(int x) { return x * 9; }\n", ""), body(40));
    let (t, log) = re_placed(&[], &["-O0"], &[("a.rcgu.c", a, a), ("b.rcgu.c", &b1, &b2)]);
    // The body went last; the slot it left calls it.
    let names = function_names(&t.path("out.wasm"));
    let last = function_count(&t.path("out.wasm")) - 1;
    assert!(names.contains(&(last, "grow".to_owned())), "{names:?}\n{log}");
    if let (Some(ran), Some(fresh)) = (run(&t.path("out.wasm")), run(&t.path("scratch/out.wasm"))) {
        assert_eq!(ran, fresh);
    }
}

/// The names of the custom sections of the module at `path`.
fn custom_sections(path: &Path) -> Vec<String> {
    use bald_wasm_binary::binary::Reader;
    let bytes = std::fs::read(path).unwrap();
    let mut input = Reader::new(&bytes[8..]);
    let mut names = Vec::new();
    while !input.done() {
        let kind = input.byte().unwrap();
        let payload = input.blob().unwrap();
        if kind == 0 {
            names.push(Reader::new(payload).name_ref().unwrap().to_owned());
        }
    }
    names
}

/// `--strip-debug` keeps debug sections out of a re-placed module.
#[test]
fn re_places_with_strip_debug_add_no_debug_sections() {
    if skip() {
        return;
    }
    let (t, log) = re_placed(
        &["--stack-first", "--strip-debug"],
        &["-O1", "-g"],
        &[("a.rcgu.c", DEBUG_RUN_C, DEBUG_RUN_C), ("b.rcgu.c", DEBUG_HELPER_C, DEBUG_HELPER_EXTRA_C)],
    );
    assert!(!custom_sections(&t.path("scratch/out.wasm")).iter().any(|name| name.starts_with(".debug")));
    let sections = custom_sections(&t.path("out.wasm"));
    assert!(!sections.iter().any(|name| name.starts_with(".debug")), "{sections:?}\n{log}");
}

/// The `target_features` entries (prefix and name) of the module at
/// `path`, sorted.
fn target_features(path: &Path) -> Vec<String> {
    use bald_wasm_binary::binary::Reader;
    let bytes = std::fs::read(path).unwrap();
    let mut input = Reader::new(&bytes[8..]);
    while !input.done() {
        let kind = input.byte().unwrap();
        let payload = input.blob().unwrap();
        let mut custom = Reader::new(payload);
        if kind != 0 || custom.name_ref().unwrap() != "target_features" {
            continue;
        }
        let mut features: Vec<_> = (0..custom.u32().unwrap())
            .map(|_| {
                let prefix = custom.byte().unwrap() as char;
                format!("{prefix}{}", custom.name_ref().unwrap())
            })
            .collect();
        features.sort();
        return features;
    }
    Vec::new()
}

/// A re-placed unit's target features join the module's, as in a full link.
#[test]
fn re_placed_units_add_their_target_features() {
    if skip() {
        return;
    }
    let a = "int k = 3;\n__attribute__((export_name(\"run\"))) int run(void) { return k; }\n";
    let b1 = "int b(int x) { return x + 1; }\n";
    let b2 = "typedef int v4 __attribute__((vector_size(16)));\nv4 V = {1, 2, 3, 4};\n\
              int b(int x) { v4 w = V * x; return w[0] + w[3]; }\n";
    let mut t = Relink::new(&["--incremental", "--stack-first", "--export=b"]);
    t.units(a, b1);
    assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
    t.compile("b.rcgu.c", b2, &["-O1", "-msimd128"]);
    let relinked = t.link("out.wasm", &[]);
    let log = String::from_utf8_lossy(&relinked.stderr);
    assert_eq!(verdict(&relinked), Verdict::Replace, "{log}");
    assert_eq!(verdict(&t.link("scratch/out.wasm", &[])), Verdict::Full);
    let fresh = target_features(&t.path("scratch/out.wasm"));
    assert!(fresh.contains(&"+simd128".to_owned()), "{fresh:?}");
    assert_eq!(target_features(&t.path("out.wasm")), fresh, "{log}");
}

/// A rebuilt unit that stops using a target feature no other unit uses
/// takes it out of the module's, as in a full link.
#[test]
fn re_placed_units_drop_target_features_nothing_else_uses() {
    if skip() {
        return;
    }
    let a = "int k = 3;\n__attribute__((export_name(\"run\"))) int run(void) { return k; }\n";
    let b1 = "typedef int v4 __attribute__((vector_size(16)));\nv4 V = {1, 2, 3, 4};\n\
              int b(int x) { v4 w = V * x; return w[0] + w[3]; }\n";
    let b2 = "int V[4] = {1, 2, 3, 4};\nint b(int x) { return V[0] * x + V[3] * x; }\n";
    let mut t = Relink::new(&["--incremental", "--stack-first", "--export=b"]);
    t.units(a, "");
    t.compile("b.rcgu.c", b1, &["-O1", "-msimd128"]);
    assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
    assert!(target_features(&t.path("out.wasm")).contains(&"+simd128".to_owned()));
    t.compile("b.rcgu.c", b2, &["-O1"]);
    let relinked = t.link("out.wasm", &[]);
    let log = String::from_utf8_lossy(&relinked.stderr);
    assert_eq!(verdict(&t.link("scratch/out.wasm", &[])), Verdict::Full);
    let fresh = target_features(&t.path("scratch/out.wasm"));
    assert!(!fresh.contains(&"+simd128".to_owned()), "{fresh:?}");
    assert_eq!(target_features(&t.path("out.wasm")), fresh, "{log}");
}

/// A rebuilt unit whose producers name a tool no other unit does adds it
/// to the module's, as in a full link.
#[test]
fn re_placed_units_add_their_producers() {
    if skip() {
        return;
    }
    let a = "int k = 3;\n__attribute__((export_name(\"run\"))) int run(void) { return k; }\n";
    let b2 = "int V[4] = {1, 2, 3, 4};\nint b(int x) { return V[0] * x + V[3] * x; }\n";
    let mut t = Relink::new(&["--incremental", "--stack-first", "--export=b"]);
    t.units(a, "int b(int x) { return x + 1; }\n");
    assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
    // The same unit, as another tool would have built it.
    let object = t.compile("b.rcgu.c", b2, &["-O1"]);
    let mut renamed = std::fs::read(&object).unwrap();
    let at = renamed.windows(13).position(|w| w == b"processed-by\x01").expect("clang's producers") + 13;
    let len = renamed[at] as usize;
    renamed[at + len] ^= 0x20;
    std::fs::write(&object, renamed).unwrap();
    let relinked = t.link("out.wasm", &[]);
    let log = String::from_utf8_lossy(&relinked.stderr);
    assert_eq!(verdict(&t.link("scratch/out.wasm", &[])), Verdict::Full);
    // Two tools processed the output's inputs.
    let tools = |path: &Path| std::fs::read(path).unwrap().windows(13).any(|w| w == b"processed-by\x02");
    assert!(tools(&t.path("scratch/out.wasm")));
    assert!(tools(&t.path("out.wasm")), "{log}");
}

/// The names `path` exports, sorted, when Node is available.
fn export_names(path: &Path) -> Option<String> {
    let script = "const m = new WebAssembly.Module(require('fs').readFileSync(process.argv[1]));\
        console.log(WebAssembly.Module.exports(m).map(e => e.name).sort().join(','))";
    let out = Command::new("node").args(["-e", script]).arg(path).output().ok()?;
    out.status.success().then(|| String::from_utf8_lossy(&out.stdout).trim().to_owned())
}

/// Memory from `__data_end` up is free: a re-place that adds data must
/// keep it below `__data_end`, without giving up the re-place.
/// `run` clears the bytes after `__data_end` before it reads the data.
#[test]
fn re_places_keep_new_data_below_data_end() {
    let Some(mut t) = Relink::with_clang(&["--incremental", "--stack-first"]) else { return };
    let a = "extern char __data_end;\nint g(int);\n\
             __attribute__((export_name(\"run\"))) int run(void) {\n\
             char *p = &__data_end; for (int i = 0; i < 64; i++) p[i] = 0x77; return g(1); }\n";
    t.units(a, "int t[4] = {1, 2, 3, 4};\nint g(int x) { return x * 3 + t[x & 3]; }\n");
    assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
    t.units(
        a,
        "int t[4] = {1, 2, 3, 4};\nstatic int u[4] = {9, 9, 9, 9};\n\
         int g(int x) { return x * 3 + t[x & 3] + u[x & 3]++; }\n",
    );
    let log = t.link("out.wasm", &[]);
    assert_eq!(verdict(&log), Verdict::Replace, "{}", String::from_utf8_lossy(&log.stderr));
    assert_eq!(verdict(&t.link("scratch/out.wasm", &[])), Verdict::Full);
    if let Some(ran) = run(&t.path("scratch/out.wasm")) {
        assert_eq!(ran, "14");
        assert_eq!(run(&t.path("out.wasm")).as_deref(), Some("14"), "{}", String::from_utf8_lossy(&log.stderr));
    }
}

/// An edit that drops a thread-local variable drops its export as well, and
/// a link that names it with `--export` fails.
#[test]
fn a_dropped_thread_local_is_no_longer_exported() {
    let unit = |more: &str| {
        format!(
            ".globl run\n.type run,@function\n.section .text.run,\"\",@\nrun:\n.functype run () -> (i32)\n\
             i32.const 3\nend_function\n.export_name run, run\n\
             .section .custom_section.target_features,\"\",@\n.int8 2\n.int8 43\n.int8 7\n.ascii \"atomics\"\n\
             .int8 43\n.int8 11\n.ascii \"bulk-memory\"\n{more}"
        )
    };
    let variable = unit(".globl t\n.type t,@object\n.section .tdata.t,\"T\",@\n.p2align 2\nt:\n.int32 5\n.size t, 4\n");
    let other = "int other(void) { return 1; }";
    for flag in ["--export-all", "--export-dynamic", "--export-if-defined=t", "--export=t"] {
        relinks_as_scratch(&[flag], &[("a", other, other), ("b", &variable, &unit(""))], &[]);
    }
}

/// A re-place that comes to use an archive member the link left out
/// must export what `--export-all` or `--export-dynamic` exports from it,
/// as a scratch link does, or link in full.
#[test]
fn re_places_export_pulled_members_like_the_link() {
    if skip() {
        return;
    }
    for flag in ["--export-all", "--export-dynamic"] {
        let mut t = Relink::new(&["--incremental", flag]);
        let member = t.compile(
            "l1.c",
            "__attribute__((visibility(\"default\"))) int l1(int x) { return x + 40; }\n\
             int l1b(int x) { return x - 3; }\nint l1data = 5;\n",
            &["-O1"],
        );
        let archive = t.path("libx.a");
        if !pack_archive(&archive, [&member]) {
            eprintln!("skipping: llvm-ar unavailable");
            return;
        }
        let archive = archive.to_string_lossy().into_owned();
        let a = "int g(int);\n__attribute__((export_name(\"run\"))) int run(void) { return g(2); }\n";
        let units = |t: &mut Relink, b: &str| {
            t.units(a, b);
            t.inputs.push(archive.clone());
        };
        units(&mut t, "int g(int x) { return x * 3; }\n");
        assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
        units(&mut t, "int l1(int);\nint g(int x) { return x * 3 + l1(x); }\n");
        let log = t.link("out.wasm", &[]);
        assert!(log.status.success(), "{}", String::from_utf8_lossy(&log.stderr));
        assert_eq!(verdict(&t.link("scratch/out.wasm", &[])), Verdict::Full);
        if let Some(fresh) = export_names(&t.path("scratch/out.wasm")) {
            assert!(fresh.split(',').any(|name| name == "l1"), "{flag}: {fresh}");
            assert_eq!(
                export_names(&t.path("out.wasm")).as_deref(),
                Some(fresh.as_str()),
                "{flag}: {}",
                String::from_utf8_lossy(&log.stderr)
            );
            assert_eq!(run(&t.path("out.wasm")), run(&t.path("scratch/out.wasm")), "{flag}");
        }
    }
}

/// An edit that changes a unit's custom section (and adds a function, so
/// the image would be re-placed) carries the section's new bytes.
#[test]
fn re_places_carry_edited_custom_sections() {
    let b = "int other(int x) { return x + 1; }\n";
    let a = |text: &str, k: i32, extra: &str| {
        format!(
            "int other(int);\n__asm__(\".section .custom_section.mysec,\\\"\\\",@\\n.ascii \\\"{text}\\\"\\n\");\n{extra}\
             __attribute__((export_name(\"t_a\"))) int t_a(void) {{ return other({k}); }}\n"
        )
    };
    let edits = [a("WORLD", 2, "int spare(int y) { return y * 3; }\n"), a("WORLD!!", 2, ""), a("HELLO", 1, "")];
    for edit in &edits {
        relinks_as_scratch(&[], &[("a", &a("HELLO", 1, ""), edit), ("b", b, b)], &[]);
    }
}

/// An edit that gives an imported function another import name or module,
/// or takes it back, alone or with a new function, imports it by that name.
#[test]
fn re_places_import_functions_by_their_edited_names() {
    let b = "int other(int x) { return x + 1; }\n";
    let a = |attributes: &str, extra: &str| {
        format!(
            "int other(int);\nint print(int);\n__attribute__(({attributes})) int ext(int);\n{extra}\
             __attribute__((export_name(\"t_a\"))) int t_a(void) {{ return other(1) + print(3) + ext(2); }}\n"
        )
    };
    let before = a("import_name(\"print\")", "");
    let spare = "int spare(int y) { return y * 3; }\n";
    for attributes in ["import_name(\"nope\")", "import_module(\"env2\"), import_name(\"print\")"] {
        for extra in ["", spare] {
            let edited = a(attributes, extra);
            relinks_as_scratch(&["--allow-undefined"], &[("a", &before, &edited), ("b", b, b)], &[]);
            relinks_as_scratch(&["--allow-undefined"], &[("a", &edited, &before), ("b", b, b)], &[]);
        }
    }
}

/// A weak definition an edit adds to an earlier unit wins over a later
/// unit's, as in a scratch link.
#[test]
fn a_weak_definition_an_edit_adds_to_an_earlier_unit_wins() {
    let main = "int fa(int);\nint w(int);\n\
                __attribute__((export_name(\"t_a\"))) int t_a(void) { return fa(0) * 100 + w(0); }\n";
    let a1 = "int fa(int x) { return x + 10; }\n";
    let a2 = "__attribute__((weak)) int w(int x) { return 1; }\nint fa(int x) { return x + 10; }\n";
    let b = "__attribute__((weak)) int w(int x) { return 2; }\nint fb(int x) { return x + 20; }\n";
    relinks_as_scratch(&[], &[("main", main, main), ("a", a1, a2), ("b", b, b)], &[]);
}

/// An edit that comes to use a definition two loaded members left out, a
/// weak one and a strong one, binds it as a scratch link does.
#[test]
fn a_definition_several_inputs_left_out_binds_as_in_full() {
    let main1 = "int xl(int);\nint yl(int);\n\
                 __attribute__((export_name(\"t_a\"))) int t_a(void) { return xl(0) + yl(0); }\n";
    let main2 = "int g(int);\nint xl(int);\nint yl(int);\n\
                 __attribute__((export_name(\"t_a\"))) int t_a(void) { return xl(0) + yl(0) + g(0) * 100; }\n";
    let x = "__attribute__((weak)) int g(int x) { return 1; }\nint xl(int x) { return 7; }\n";
    let y = "int g(int x) { return 2; }\nint yl(int x) { return 8; }\n";
    relinks_as_scratch(&[], &[("main", main1, main2)], &[&[x], &[y]]);
    relinks_as_scratch(&[], &[("main", main1, main2)], &[&[x, y]]);
}

/// An edit that comes to use two names an archive's members define loads
/// the member a scratch link loads for each, and binds a weak definition
/// to the member it loads first.
#[test]
fn members_an_edit_loads_bind_as_in_full() {
    let main1 = "__attribute__((export_name(\"t_a\"))) int t_a(void) { return 0; }\n";
    let main2 = "int a(int);\nint w(int);\n\
                 __attribute__((export_name(\"t_a\"))) int t_a(void) { return a(0) * 100 + w(0); }\n";
    let m1 = "__attribute__((weak)) int w(int x) { return 1; }\n";
    let m2 = "int a(int x) { return 2; }\n__attribute__((weak)) int w(int x) { return 3; }\n";
    relinks_as_scratch(&[], &[("main", main1, main2)], &[&[m1, m2]]);
}

/// A shared library's file name is its dylink.0 NEEDED entry, so renaming
/// it, bytes unchanged, links as a scratch link does rather than reusing
/// the old name.
#[test]
fn renamed_shared_libraries_rename_their_needed_entries() {
    let Some(mut t) = Relink::with_clang(&["--experimental-pic", "-pie", "--export-all"]) else { return };
    let cflags = ["-O1", "-fPIC", "-fvisibility=default"];
    let library = t.compile("x.c", "int xf(int x) { return x + 1; }\n", &cflags);
    let main = t.compile("m.c", "extern int xf(int);\nint run(void) { return xf(1); }\n", &cflags);
    let shared = |name: &str| {
        let out = Command::new(bald_test_support_base::bald_executable())
            .env("BALD_CACHE", "0")
            .args(["-flavor", "wasm", "--experimental-pic", "-shared", "-o"])
            .arg(t.path(name))
            .arg(&library)
            .output()
            .unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    };
    shared("liba.so");
    t.inputs = vec![main.to_string_lossy().into_owned(), t.path("liba.so").to_string_lossy().into_owned()];
    assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
    std::fs::rename(t.path("liba.so"), t.path("libb.so")).unwrap();
    t.inputs[1] = t.path("libb.so").to_string_lossy().into_owned();
    relink(&t, &[], Verdict::Full);
}

/// An archive's `.imports` stub list is found by the archive's name, so a
/// renamed archive without one fails as a scratch link does.
#[test]
fn renamed_archives_lose_their_import_lists() {
    let Some(mut t) = Relink::with_clang(&["--export=run"]) else { return };
    let member = t.compile("l.c", "extern int hostf(int);\nint libf(int x) { return hostf(x) + 1; }\n", &["-O1"]);
    let main = t.compile("m.c", "extern int libf(int);\nint run(void) { return libf(1); }\n", &["-O1"]);
    let out = Command::new("llvm-ar").arg("rcs").arg(t.path("liba.a")).arg(&member).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    std::fs::write(t.path("liba.imports"), "hostf\n").unwrap();
    t.inputs = vec![main.to_string_lossy().into_owned(), t.path("liba.a").to_string_lossy().into_owned()];
    assert_eq!(verdict(&t.link("out.wasm", &[])), Verdict::Full);
    std::fs::rename(t.path("liba.a"), t.path("libb.a")).unwrap();
    t.inputs[1] = t.path("libb.a").to_string_lossy().into_owned();
    for output in ["out.wasm", "scratch/out.wasm"] {
        let out = t.link(output, &[]);
        assert!(!out.status.success(), "{output} linked: {}", String::from_utf8_lossy(&out.stderr));
    }
}

/// Data at 2 GiB and above has negative `i32.const` offsets: a re-place
/// reads them as such, and writes the segments it appends so.
#[test]
fn re_places_keep_data_addresses_from_two_gib_up() {
    let a = "extern int x;\nextern const char *msg;\nint y = 7;\n\
             __attribute__((export_name(\"t_a\"))) int t_a(void) { return x * 100 + y + msg[0]; }\n";
    // A new string appends a segment at 2 GiB.
    let strings = ("int x = 5;\nconst char *msg = \"a\";\n", "int x = 5;\nconst char *msg = \"b\";\n");
    re_places_behave_as_scratch(
        &["--global-base=2147483648"],
        &["-O1"],
        &[("a.rcgu.c", a, a), ("b.rcgu.c", strings.0, strings.1)],
    );
    // Near 4 GiB a short offset LEB once read back as a low address, and
    // x's new zero was never written.
    let a = &format!("const char *msg = \"a\";\n{}", a.replace("extern const char *msg;\n", ""));
    re_places_behave_as_scratch(
        &["--global-base=4160749568"],
        &["-O1"],
        &[("a.rcgu.c", a, a), ("b.rcgu.c", "int x = 5;\n", "int x = 0;\n")],
    );
}

/// Link `steps` in turn, each giving every unit of `names` its source: the
/// first in full, each later one re-placed; then the module must behave as
/// a scratch link of the same step does.
#[track_caller]
fn re_places_in_turn(cflags: &[&str], names: &[&str], steps: &[&[&str]], later: Verdict) {
    if skip() {
        return;
    }
    let mut t = Relink::new(&["--incremental"]);
    for (step, sources) in steps.iter().enumerate() {
        let inputs = names.iter().zip(*sources).map(|(name, source)| t.compile(name, source, cflags));
        t.inputs = inputs.map(|path| path.to_string_lossy().into_owned()).collect();
        let relinked = t.link("out.wasm", &[]);
        let log = String::from_utf8_lossy(&relinked.stderr).into_owned();
        assert_eq!(verdict(&relinked), if step == 0 { Verdict::Full } else { later }, "{step}: {log}");
        std::fs::create_dir_all(t.path(&format!("scratch{step}"))).unwrap();
        let scratch = format!("scratch{step}/out.wasm");
        assert_eq!(verdict(&t.link(&scratch, &[])), Verdict::Full);
        let (Some(ran), Some(fresh)) = (behaviour(&t.path("out.wasm")), behaviour(&t.path(&scratch))) else {
            return;
        };
        assert_eq!(ran, fresh, "step {step} behaves unlike a scratch link: {log}");
    }
}

/// A unit defining weak `calls` (and a weak function `wk`), which the first
/// unit's copy wins, with `extra` more functions to change its symbols.
fn weak_unit(unit: usize, factor: i32, extra: usize) -> String {
    let mut source = String::from(
        "__attribute__((weak)) int calls;\n__attribute__((weak, noinline)) int wk(int x) { return x * FACTOR; }\n",
    )
    .replace("FACTOR", &factor.to_string());
    for i in 0..extra {
        source += &format!("int extra{unit}_{i}(int x) {{ return x + {i}; }}\n");
    }
    source
        + &format!(
            "__attribute__((export_name(\"t_{unit}\"))) int t_{unit}(void) {{ return ++calls * 1000 + wk(3); }}\n"
        )
}

/// Editing the unit whose weak copies lost, then the one whose copies won,
/// leaves every reference on the winning copies. Weak definitions another
/// input also has are the link's to choose among, so each edit links in full.
#[test]
fn successive_re_places_keep_weak_definitions_where_the_link_binds_them() {
    let names = ["f0.rcgu.c", "f1.rcgu.c"];
    let steps = [
        [weak_unit(0, 5, 0), weak_unit(1, 2, 0)],
        [weak_unit(0, 5, 0), weak_unit(1, 2, 1)],
        [weak_unit(0, 7, 1), weak_unit(1, 2, 1)],
        [weak_unit(0, 7, 1), weak_unit(1, 4, 2)],
    ];
    let steps: Vec<Vec<&str>> = steps.iter().map(|s| s.iter().map(String::as_str).collect()).collect();
    let steps: Vec<&[&str]> = steps.iter().map(Vec::as_slice).collect();
    for cflags in [&["-O1"][..], &["-O0", "-g"]] {
        re_places_in_turn(cflags, &names, &steps, Verdict::Full);
    }
}

/// An edit that turns a function into data is one a full link refuses: a
/// re-place must not take it and keep the function's old body.
#[test]
fn re_places_refuse_turning_a_function_into_data() {
    if skip() {
        return;
    }
    let mut t = Relink::new(&["--incremental"]);
    let user = "int g(int);\n__attribute__((export_name(\"t_a\"))) int t_a(void) { return g(15); }\n";
    for (step, definition) in
        ["int g(int x) { return x; }\n", "int helper(int x) { return x; }\nint g = 5;\n"].into_iter().enumerate()
    {
        let inputs = [t.compile("f0.rcgu.c", definition, &["-O1"]), t.compile("f1.rcgu.c", user, &["-O1"])];
        t.inputs = inputs.iter().map(|path| path.to_string_lossy().into_owned()).collect();
        let out = t.link("out.wasm", &[]);
        let log = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.success(), step == 0, "{log}");
        if step == 1 {
            assert!(log.contains("kind mismatch for g") && !log.contains("replace-link"), "{log}");
        }
    }
}

/// A renamed function that keeps an old slot, which an unchanged caller
/// names, takes its new name there too.
#[test]
fn re_placed_functions_in_old_slots_take_their_new_names() {
    let unit = |helper: &str, extra: &str| {
        format!(
            "__attribute__((noinline)) static int {helper}(int x) {{ return x * 3 + 1; }}\n\
             int {extra}(int x) {{ return x; }}\n\
             int get(int x) {{ return {helper}(x) + {extra}(x); }}\n"
        )
    };
    let main = "int get(int);\n__attribute__((export_name(\"t_a\"))) int t_a(void) { return get(5); }\n";
    let (before, after) = (unit("helperA", "extra1"), unit("helperB", "extra2"));
    let (t, log) = re_placed(&[], &["-O1"], &[("m.rcgu.c", main, main), ("b.rcgu.c", &before, &after)]);
    let names: Vec<String> = function_names(&t.path("out.wasm")).into_iter().map(|(_, name)| name).collect();
    assert!(names.iter().any(|name| name == "helperB"), "{names:?}: {log}");
    assert!(!names.iter().any(|name| name == "helperA"), "{names:?}: {log}");
}

/// Data an edit moves to another unit, in a section `__start_`/`__stop_`
/// bound, takes that unit's place in the section, as the link lays it out.
#[test]
fn moved_bounded_data_takes_its_new_units_place() {
    let order = "extern int __start_myset[], __stop_myset[];\n\
                 __attribute__((used, section(\"myset\"))) static int secb = 2;\n\
                 __attribute__((export_name(\"t_b\"))) int t_b(void) {\n\
                 int t = 0; for (int *p = __start_myset; p < __stop_myset; p++) t = t * 10 + *p; return t; }\n";
    let held = "__attribute__((used, section(\"myset\"))) static int secv = 1;\n";
    let a = "__attribute__((export_name(\"t_a\"))) int t_a(void) { return 0; }\n";
    let c = "__attribute__((export_name(\"t_c\"))) int t_c(void) { return 0; }\n";
    let (a1, a2) = (format!("{held}{a}"), format!("{a}int x2(void) {{ return 1; }}\n"));
    let c2 = format!("{held}{c}int x3(void) {{ return 1; }}\n");
    relinks_as_scratch(&[], &[("a", &a1, &a2), ("b", order, order), ("c", c, &c2)], &[]);
}

/// An edit that stops calling the archive member which alone defined a
/// name another unit refers to weakly leaves that reference null, as the
/// link does once it no longer selects the member.
#[test]
fn weak_references_to_a_member_no_unit_still_requests_are_null() {
    let a1 = "int X(void);\n__attribute__((export_name(\"t_a\"))) int t_a(void) { return X(); }\n";
    let a2 = "__attribute__((export_name(\"t_a\"))) int t_a(void) { return 0; }\nint x2(void) { return 1; }\n";
    let b = "__attribute__((weak)) int X(void);\n\
             __attribute__((export_name(\"t_b\"))) int t_b(void) { return &X ? X() : -1; }\n";
    relinks_as_scratch(&[], &[("a", a1, a2), ("b", b, b)], &[&["int X(void) { return 7; }\n"]]);
}

/// An edit that stops calling the only path to a host import, through a
/// member that stays for another function, drops the import as the link
/// does: a host that no longer provides it can run the module.
#[test]
fn edits_that_stop_reaching_an_import_drop_it() {
    let a1 = "int via_host(int);\n__attribute__((export_name(\"t_a\"))) int t_a(void) { return via_host(5); }\n";
    let a2 = "__attribute__((export_name(\"t_a\"))) int t_a(void) { return 5; }\nint x2(void) { return 1; }\n";
    let b = "int local(int);\n__attribute__((export_name(\"t_b\"))) int t_b(void) { return local(7); }\n";
    let hl = "int raw(int);\n__attribute__((noinline)) int via_host(int x) { return raw(x) + 1; }\n\
              int local(int x) { return x * 3; }\n";
    let hl2 = "__attribute__((import_module(\"host\"), import_name(\"old_api\"))) int old_api(int);\n\
               __attribute__((noinline)) int raw(int x) { return old_api(x); }\n";
    relinks_as_scratch(&[], &[("a", a1, a2), ("b", b, b)], &[&[hl, hl2]]);
}

/// A weak function the edited unit's copy wins stays bound there, though
/// an unchanged unit keeps its losing copy placed under an alias.
#[test]
fn edited_weak_winners_stay_bound_beside_aliased_losers() {
    let weak = |get: &str| {
        format!(
            "__attribute__((weak, noinline)) int f(void) {{ return 1; }}\n\
             __attribute__((export_name(\"t_get\"))) int t_get(void) {{ return {get}; }}\n"
        )
    };
    let (a1, a2) = (weak("f()"), weak("f() + 10") + "int g2(void) { return 3; }\n");
    let b = "__attribute__((weak, noinline)) int f(void) { return 2; }\nint h(void) __attribute__((alias(\"f\")));\n\
             __attribute__((export_name(\"t_h\"))) int t_h(void) { return h(); }\n";
    for flags in [&[][..], &["--no-gc-sections"]] {
        relinks_as_scratch(flags, &[("a", &a1, &a2), ("b", b, b)], &[]);
    }
}

/// An edit that stops calling the only path to an import drops it, as the
/// link does, though a function the link leaves out still calls it.
#[test]
fn dead_callers_an_edit_keeps_keep_no_import() {
    let user = "int G(int);\n__attribute__((noinline)) int H(int x) { return G(x) * 2; }\n";
    let a1 = format!("{user}__attribute__((export_name(\"t_a\"))) int t_a(void) {{ return G(5); }}\n");
    let a2 = format!(
        "{user}__attribute__((export_name(\"t_a\"))) int t_a(void) {{ return 5; }}\nint x2(void) {{ return 1; }}\n"
    );
    let b = "__attribute__((export_name(\"t_b\"))) int t_b(void) { return 3; }\n";
    let g = "int R(int);\nint G(int x) { return R(x) + 1; }\n";
    let r = "__attribute__((import_module(\"host\"), import_name(\"old_api\"))) int old_api(int);\n\
             int R(int x) { return old_api(x) + 1; }\n";
    relinks_as_scratch(&[], &[("a", &a1, &a2), ("b", b, b)], &[&[g, r]]);
}

/// An edit that stops calling a function another unit still calls, on the
/// way to an import, re-places: the import stays live without it.
#[test]
fn edits_that_drop_a_call_another_unit_makes_re_place() {
    let b = "__attribute__((import_module(\"host\"), import_name(\"api\"))) int api(int);\n\
             __attribute__((noinline)) int g(int x) { return api(x) + 1; }\n\
             __attribute__((export_name(\"t_b\"))) int t_b(void) { return g(2); }\n";
    let a1 = "int g(int);\n__attribute__((export_name(\"t_a\"))) int t_a(void) { return g(5); }\n";
    let a2 = "__attribute__((export_name(\"t_a\"))) int t_a(void) { return 5; }\nint x2(void) { return 1; }\n";
    re_places_behave_as_scratch(&[], &["-O1"], &[("a.rcgu.c", a1, a2), ("b.rcgu.c", b, b)]);
}

/// A member's constructor runs while one of its definitions is live: an
/// edit that stops the only live call into it leaves it out, as the link
/// does, though a function the link leaves out still calls it.
#[test]
fn constructors_of_members_no_live_code_reaches_stop_running() {
    let a = |call: &str| {
        format!(
            "int f(void);\n__attribute__((noinline)) int H(int x) {{ return f() * x; }}\n\
             __attribute__((export_name(\"t_a\"))) int t_a(void) {{ return {call}; }}\nint x2(void) {{ return 1; }}\n"
        )
    };
    let (a1, a2) = (a("f()"), a("5"));
    let b = "int counter;\nvoid __wasm_call_ctors(void);\n\
             __attribute__((export_name(\"t_b\"))) int t_b(void) { __wasm_call_ctors(); return counter; }\n";
    let member = "extern int counter;\n__attribute__((constructor)) static void init(void) { counter += 100; }\n\
                  int f(void) { return 1; }\n";
    relinks_as_scratch(&[], &[("a", &a1, &a2), ("b", b, b)], &[&[member]]);
}

/// An edit that stops calling a member with a constructor, which another
/// unit still calls, re-places: the constructor keeps running.
#[test]
fn edits_that_drop_a_call_into_a_member_another_unit_calls_re_place() {
    if skip() {
        return;
    }
    let mut t = Relink::new(&["--incremental"]);
    let member = t.compile(
        "m.c",
        "extern int counter;\n__attribute__((constructor)) static void init(void) { counter += 100; }\n\
         int f(void) { return 1; }\n",
        &["-O1"],
    );
    let archive = t.path("libm.a");
    if !pack_archive(&archive, [&member]) {
        eprintln!("skipping: llvm-ar unavailable");
        return;
    }
    let archive = archive.to_string_lossy().into_owned();
    let b = "int counter;\nint f(void);\nvoid __wasm_call_ctors(void);\n\
             __attribute__((export_name(\"t_b\"))) int t_b(void) { __wasm_call_ctors(); return counter + f(); }\n";
    let a1 = "int f(void);\n__attribute__((export_name(\"t_a\"))) int t_a(void) { return f(); }\n";
    let a2 = "__attribute__((export_name(\"t_a\"))) int t_a(void) { return 5; }\nint x2(void) { return 1; }\n";
    for (step, a) in [a1, a2].into_iter().enumerate() {
        t.units(a, b);
        t.inputs.push(archive.clone());
        let log = t.link("out.wasm", &[]);
        let want = if step == 0 { Verdict::Full } else { Verdict::Replace };
        assert_eq!(verdict(&log), want, "{}", String::from_utf8_lossy(&log.stderr));
    }
    assert_eq!(verdict(&t.link("scratch/out.wasm", &[])), Verdict::Full);
    if let (Some(ran), Some(fresh)) = (behaviour(&t.path("out.wasm")), behaviour(&t.path("scratch/out.wasm"))) {
        assert_eq!(ran, fresh);
    }
}

/// An edit that turns a call to an import into a call to a definition of
/// its own, or a weak reference, drops the import, as the link does: the
/// reference keeps its name but no longer binds the import.
#[test]
fn edits_that_rebind_an_imported_name_drop_the_import() {
    let a1 = "int api(int);\n__attribute__((export_name(\"t_a\"))) int t_a(void) { return api(2) + 1; }\n";
    let shadowed = "__attribute__((noinline)) static int api(int x) { return x * 7; }\n\
                    __attribute__((export_name(\"t_a\"))) int t_a(void) { return api(2) + 1; }\nint x2(void) { return 1; }\n";
    let defined = "__attribute__((noinline)) int api(int x) { return x * 7; }\n\
                   __attribute__((export_name(\"t_a\"))) int t_a(void) { return api(2) + 1; }\nint x2(void) { return 1; }\n";
    let weak = "__attribute__((weak)) int api(int);\n\
                __attribute__((export_name(\"t_a\"))) int t_a(void) { return api ? api(2) : -1; }\nint x2(void) { return 1; }\n";
    let b = "__attribute__((export_name(\"t_b\"))) int t_b(void) { return 3; }\n";
    for a2 in [shadowed, defined, weak] {
        relinks_as_scratch(&["--allow-undefined"], &[("a", a1, a2), ("b", b, b)], &[]);
    }
}

/// An import a unit reaches by several calls stays while one of them does,
/// as the link keeps it; a way an edit broke holds again once a later edit
/// mends it.
#[test]
fn imports_stay_while_any_way_to_them_does() {
    if skip() {
        return;
    }
    let mut t = Relink::new(&["--incremental", "--allow-undefined"]);
    let members = [
        ("m0.c", "int common(int);\nint m0(int x) { return common(x) + 1; }\n"),
        ("m1.c", "int common(int);\nint m1(int x) { return common(x) * 2; }\n"),
        ("common.c", "int imp(int);\nint common(int x) { return imp(x) + 3; }\n"),
    ];
    let objects: Vec<_> = members.iter().map(|(name, source)| t.compile(name, source, &["-O1"])).collect();
    let lib = t.path("libh.a");
    if !pack_archive(&lib, &objects) {
        eprintln!("skipping: llvm-ar unavailable");
        return;
    }
    let main = |calls: &str, extra: &str| {
        format!(
            "int m0(int);\nint m1(int);\n{extra}__attribute__((export_name(\"t_a\"))) int t_a(void) {{ return {calls}; }}\n"
        )
    };
    let steps = [
        main("m0(1) + m1(2)", ""),
        main("m1(2)", "int x1(void) { return 1; }\n"),
        main("m0(5)", "int x1(void) { return 1; }\nint x2(void) { return 2; }\n"),
        main("m1(4) + m0(1)", ""),
    ];
    for (step, source) in steps.iter().enumerate() {
        let unit = t.compile("a.rcgu.c", source, &["-O1"]).to_string_lossy().into_owned();
        t.inputs = vec![unit, lib.to_string_lossy().into_owned()];
        let log = t.link("out.wasm", &[]);
        let want = if step == 0 { Verdict::Full } else { Verdict::Replace };
        assert_eq!(verdict(&log), want, "step {step}: {}", String::from_utf8_lossy(&log.stderr));
        // The state is saved once the build is released.
        std::thread::sleep(std::time::Duration::from_millis(300));
        assert_eq!(verdict(&t.link("scratch/out.wasm", &[])), Verdict::Full);
        if let (Some(ran), Some(fresh)) = (behaviour(&t.path("out.wasm")), behaviour(&t.path("scratch/out.wasm"))) {
            assert_eq!(ran, fresh, "step {step}");
        }
    }
}

/// An edit that makes the only call into a member with a constructor weak
/// leaves the member out, as the link does.
#[test]
fn edits_that_weaken_the_call_into_a_member_leave_it_out() {
    let a = |declare: &str, call: &str| {
        format!(
            "{declare} int f(void);\n\
             __attribute__((export_name(\"t_a\"))) int t_a(void) {{ return {call}; }}\n"
        )
    };
    let (a1, a2) = (a("", "f()"), a("int x2(void) { return 1; }\n__attribute__((weak))", "(f ? f() : -1)"));
    let b = "int counter;\nvoid __wasm_call_ctors(void);\n\
             __attribute__((export_name(\"t_b\"))) int t_b(void) { __wasm_call_ctors(); return counter; }\n";
    let member = "extern int counter;\n__attribute__((constructor)) static void init(void) { counter += 100; }\n\
                  int f(void) { return 1; }\n";
    relinks_as_scratch(&[], &[("a", &a1, &a2), ("b", b, b)], &[&[member]]);
}

/// Swapping the export names of two functions re-exports them as the link
/// does: an export keeps naming its function in the interface.
#[test]
fn swapped_export_names_export_the_functions_they_name() {
    let a1 = "__attribute__((export_name(\"t_x\"))) int f(void) { return 1; }\n\
              __attribute__((export_name(\"t_y\"))) int g(void) { return 2; }\n";
    let a2 = "__attribute__((export_name(\"t_y\"))) int f(void) { return 1; }\n\
              __attribute__((export_name(\"t_x\"))) int g(void) { return 2; }\nint x2(void) { return 1; }\n";
    let b = "__attribute__((export_name(\"t_b\"))) int t_b(void) { return 3; }\n";
    relinks_as_scratch(&[], &[("a", a1, a2), ("b", b, b)], &[]);
}

/// A link stopped after it re-placed the output but before it saved its
/// re-place state leaves no state the next link trusts: rustc deletes the
/// output and the kept copy comes back, and the next edit's new data must
/// not land on what the stopped link placed.
#[test]
fn re_places_after_a_stopped_link_do_not_reuse_its_room() {
    let Some(mut t) = Relink::with_clang(&["--incremental"]) else { return };
    // Rust outputs are in Cargo's target/, where the cache is beside them.
    bald_test_support_base::elf_core::tag_cache_directory(t.dir.path());
    let a = "int g(int); int k(int);\n\
             __attribute__((export_name(\"t_a\"))) int t_a(void) { return g(1) * 1000 + k(2); }\n";
    let b1 = "static int tb[4] = {1, 2, 3, 4};\nint g(int x) { tb[x] += 10; return tb[x] + tb[0]; }\n";
    let b2 =
        "static int tb2[8] = {5, 6, 7, 8, 9, 10, 11, 12};\nint g(int x) { tb2[x] += 20; return tb2[x] + tb2[0]; }\n";
    let c1 = "static int kk[4] = {100, 200, 300, 400};\nint k(int x) { kk[x] += 1; return kk[x]; }\n";
    let c2 = "static int kk2[8] = {700, 800, 900, 1000, 1, 2, 3, 4};\nint k(int x) { kk2[x] += 1; return kk2[x]; }\n";
    let states = |t: &Relink| -> Vec<PathBuf> {
        let found = walk(t.dir.path()).into_iter();
        found.filter(|p| p.to_string_lossy().ends_with(".wasm-replace")).collect()
    };
    // The link saves its state once it has released the build.
    let settled = |t: &Relink, unlike: &[u8]| {
        for _ in 0..200 {
            if let Some(p) = states(t).pop()
                && let Ok(bytes) = std::fs::read(&p)
                && bytes != unlike
            {
                return (bytes, p);
            }
            std::thread::sleep(std::time::Duration::from_millis(50));
        }
        panic!("no re-place state: {:?}", walk(t.dir.path()));
    };
    let mut saved = (Vec::new(), PathBuf::new());
    for (step, (b, c)) in [(b1, c1), (b2, c1), (b2, c2)].into_iter().enumerate() {
        t.inputs.clear();
        // Named as rustc names codegen units, whose outputs a copy is kept of.
        for (unit, source) in [("a", a), ("b", b), ("c", c)] {
            t.add(&format!("app.{}.zzzzzzz.rcgu.c", unit.repeat(25)), source, &["-O1"]);
        }
        // As rustc links: the output is gone, and the cache is the default
        // one beside it, which keeps a copy of the output to put back.
        let _ = std::fs::remove_file(t.path("out.wasm"));
        let log = Command::new(bald_test_support_base::bald_executable())
            .env_remove("BALD_CACHE")
            .args(["-flavor", "wasm", "--stats", "--no-entry", "--incremental", "-o"])
            .arg(t.path("out.wasm"))
            .args(&t.inputs)
            .output()
            .unwrap();
        assert!(log.status.success(), "{}", String::from_utf8_lossy(&log.stderr));
        match step {
            0 => saved = settled(&t, &[]),
            // The state this link would have saved, had it not stopped.
            1 => {
                assert_eq!(verdict(&log), Verdict::Replace, "{}", String::from_utf8_lossy(&log.stderr));
                settled(&t, &saved.0);
                std::fs::write(&saved.1, &saved.0).unwrap();
            }
            _ => {}
        }
    }
    assert_eq!(verdict(&t.link("scratch/out.wasm", &[])), Verdict::Full);
    if let (Some(ran), Some(fresh)) = (behaviour(&t.path("out.wasm")), behaviour(&t.path("scratch/out.wasm"))) {
        assert_eq!(ran, fresh);
    }
}

fn walk(dir: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let path = entry.path();
        if path.is_dir() { found.extend(walk(&path)) } else { found.push(path) }
    }
    found
}

/// An edit that grows a global datum only its own unit refers to moves it
/// and re-places; one another unit refers to keeps its address, which the
/// other unit holds, so its growth links in full.
#[test]
fn grown_data_no_other_unit_refers_to_moves() {
    let b1 = "int tab[4] = {1, 2, 3, 4};\nint other = 7;\nint g(int x) { tab[x] += other; return tab[x]; }\n";
    let b2 = "int tab[64] = {9, 8, 7, 6, 5, 4, 3, 2, 1};\nint other = 7;\nint h(int x) { return x + 1; }\n\
              int g(int x) { tab[x + 40] += h(other); return tab[x] + tab[x + 40]; }\n";
    let own = "int g(int);\n__attribute__((export_name(\"t_a\"))) int t_a(void) { return g(1) * 1000 + g(0); }\n";
    re_places_behave_as_scratch(&[], &["-O1"], &[("a.rcgu.c", own, own), ("b.rcgu.c", b1, b2)]);
    if skip() {
        return;
    }
    let mut t = Relink::new(&["--incremental"]);
    let shared = "extern int tab[];\nint g(int);\n\
                  __attribute__((export_name(\"t_a\"))) int t_a(void) { return g(1) * 1000 + tab[0]; }\n";
    for (step, b) in [b1, b2].into_iter().enumerate() {
        t.units(shared, b);
        let log = t.link("out.wasm", &[]);
        assert_eq!(verdict(&log), Verdict::Full, "{}", String::from_utf8_lossy(&log.stderr));
        if step == 1 {
            assert!(String::from_utf8_lossy(&log.stderr).contains("tab outgrew its data's place"));
        }
    }
    assert_eq!(verdict(&t.link("scratch/out.wasm", &[])), Verdict::Full);
    if let (Some(ran), Some(fresh)) = (behaviour(&t.path("out.wasm")), behaviour(&t.path("scratch/out.wasm"))) {
        assert_eq!(ran, fresh);
    }
}

/// A unit's weak copy of `g` comes first and loses to the strong one in a
/// later unit, yet the link keeps both copies' data where they were placed:
/// the re-placed unit that starts using `g` uses the strong one, as a
/// fresh link binds it, not the first copy the record lists.
#[test]
fn a_re_placed_reference_binds_to_the_strong_definition_after_a_weak_copy() {
    let weak = "int g __attribute__((weak)) = -54346;\nint *g_p = &g;\nint fa(int x) { return x * 76 + 285; }\n";
    let strong = "int g = 1963;\nint fb(int x) { return x * 34 - 463; }\n";
    let before = "int fc(int x) { return x * 95 + 373; }\n";
    let after = "extern int g;\nint fc(int x) { int r = x * 95 + 373 + g; g += 7; return r & 0xffff; }\n";
    let own = "int fc(int);\n__attribute__((export_name(\"t_a\"))) int t_a(void) { return fc(1) * 1000 + fc(0); }\n";
    let units =
        [("a.rcgu.c", weak, weak), ("b.rcgu.c", strong, strong), ("c.rcgu.c", before, after), ("d.rcgu.c", own, own)];
    re_places_behave_as_scratch(&["--no-gc-sections"], &["-O1"], &units);
}

/// A re-placed unit's new data fills what its dropped data left free, as
/// a fresh link of the edit behaves.
#[test]
fn new_data_fills_what_dropped_data_left() {
    let b1 =
        "int tab[16] = {1, 2, 3, 4, 5, 6, 7, 8};\nint keep = 3;\nint g(int x) { tab[x] += keep; return tab[x]; }\n";
    let b2 = "short fresh[6] = {9, 8, 7};\nint keep = 3;\nchar more[5] = {4};\n\
              int g(int x) { fresh[x] += keep; more[x] += 1; return fresh[x] * 10 + more[x]; }\n";
    let own = "int g(int);\n__attribute__((export_name(\"t_a\"))) int t_a(void) { return g(1) * 1000 + g(0); }\n";
    re_places_behave_as_scratch(&[], &["-O1"], &[("a.rcgu.c", own, own), ("b.rcgu.c", b1, b2)]);
}

/// A re-placed unit's string literals take the places the link merged
/// them into, as a fresh link merges them, rather than copies: equal
/// literals of two units stay one string, and an edit that adds one
/// another unit has shares it.
#[test]
fn re_placed_strings_take_their_merged_places() {
    let a1 = "const char *sa(void) { return \"hello\"; }\nconst char *sa2(void) { return \"only in a\"; }\n";
    let edits = [
        "const char *sa(void) { return \"hello\"; }\nconst char *sa2(void) { return \"only in a, edited\"; }\n\
         int extra(void) { return 1; }\n",
        "const char *sa(void) { return \"hello\"; }\nconst char *sa2(void) { return \"world\"; }\n\
         int extra(void) { return 2; }\n",
    ];
    let b = "const char *sa(void);\nconst char *sa2(void);\n\
             const char *sb(void) { return \"hello\"; }\nconst char *sb2(void) { return \"world\"; }\n\
             __attribute__((export_name(\"t_b\"))) int t_b(void) {\n\
               return (sa() == sb()) * 100 + (sa2() == sb2()) * 10 + sa2()[0];\n}\n";
    for a2 in edits {
        re_places_behave_as_scratch(&[], &["-O1"], &[("a.rcgu.c", a1, a2), ("b.rcgu.c", b, b)]);
    }
}

/// Links `main` with an rlib of each step's members (codegen-unit name,
/// source), each build with its own unit suffix, and the verdicts; each
/// relink must behave as a scratch link.
fn rlib_steps(main: &str, steps: &[&[(&str, &str)]]) -> Option<Vec<Verdict>> {
    rlib_steps_with(main, steps, &[])
}

/// As `rlib_steps`, with an archive of `after`'s members linked after the
/// rlib.
fn rlib_steps_with(main: &str, steps: &[&[(&str, &str)]], after: &[&str]) -> Option<Vec<Verdict>> {
    let mut t = Relink::with_clang(&["--incremental"])?;
    t.add("main.c", main, &["-O1"]);
    let main = t.inputs.clone();
    let mut tail = Vec::new();
    if !after.is_empty() {
        let objects: Vec<_> =
            after.iter().enumerate().map(|(i, source)| t.compile(&format!("after{i}.c"), source, &["-O1"])).collect();
        let lib = t.path("libafter.a");
        if !pack_archive(&lib, &objects) {
            eprintln!("skipping: llvm-ar unavailable");
            return None;
        }
        tail.push(lib.to_string_lossy().into_owned());
    }
    let mut verdicts = Vec::new();
    for (step, members) in steps.iter().enumerate() {
        let session = format!("{step:07}");
        let rlib = t.path("libdep-a8ad5cf6355cea55.rlib");
        let _ = std::fs::remove_file(&rlib);
        let mut objects = Vec::new();
        for &(cgu, source) in *members {
            objects.push(t.compile(&format!("dep-a8ad5cf6355cea55.{cgu}.{session}.rcgu.c"), source, &["-O1"]));
        }
        if !pack_archive(&rlib, &objects) {
            eprintln!("skipping: llvm-ar unavailable");
            return None;
        }
        objects.iter().for_each(|o| std::fs::remove_file(o).unwrap());
        t.inputs = [main.clone(), vec![rlib.to_string_lossy().into_owned()], tail.clone()].concat();
        let log = t.link("out.wasm", &[]);
        assert!(log.status.success(), "{}", String::from_utf8_lossy(&log.stderr));
        verdicts.push(verdict(&log));
        let stderr = String::from_utf8_lossy(&log.stderr).into_owned();
        // The state is saved once the build is released.
        std::thread::sleep(std::time::Duration::from_millis(300));
        assert_eq!(verdict(&t.link("scratch/out.wasm", &[])), Verdict::Full);
        if let (Some(ran), Some(fresh)) = (behaviour(&t.path("out.wasm")), behaviour(&t.path("scratch/out.wasm"))) {
            assert_eq!(ran, fresh, "step {step}: {stderr}");
        }
    }
    Some(verdicts)
}

/// Members of a rebuilt rlib that change places run their constructors in
/// the new order, which no re-place gives them.
#[test]
fn reordered_rlib_members_with_constructors_link_in_full() {
    let main = "int seen; int a(int); int b(int); int c(int);\n\
                __attribute__((export_name(\"t_a\"))) int t_a(void) { return a(1) + b(1) + c(1) + seen; }\n";
    let unit = |name: &str, digit: i32, k: i32| {
        format!(
            "extern int seen;\n__attribute__((constructor)) static void start_{name}(void) {{ seen = seen * 10 + {digit}; }}\n\
             int {name}(int x) {{ return x * {k}; }}\n"
        )
    };
    let (a, b) = (unit("a", 1, 1000), unit("b", 2, 3000));
    let (c1, c2) = ("int c(int x) { return x; }\n", "int more(int x) { return x; }\nint c(int x) { return x + 7; }\n");
    let names = ["1kq0wd8hd5c3dsdg5nb81w3ce", "2kq0wd8hd5c3dsdg5nb81w3ce", "3kq0wd8hd5c3dsdg5nb81w3ce"];
    let first: &[(&str, &str)] = &[(names[0], &a), (names[1], &b), (names[2], c1)];
    let swapped: &[(&str, &str)] = &[(names[1], &b), (names[0], &a), (names[2], c2)];
    let Some(verdicts) = rlib_steps(main, &[first, swapped]) else { return };
    assert_eq!(verdicts, [Verdict::Full, Verdict::Full]);
}

/// A rebuilt rlib's members have new unit suffixes, which the map shows: a
/// patch keeps the map's names, so such a relink writes a new map in full.
#[test]
fn maps_name_the_members_of_a_rebuilt_rlib() {
    let Some(mut t) = Relink::with_clang(&["--incremental"]) else { return };
    t.add("main.c", RLIB_MAIN, &["-O1"]);
    let rlib = t.path("libdep-a8ad5cf6355cea55.rlib");
    t.inputs.push(rlib.to_string_lossy().into_owned());
    let map = format!("--Map={}", t.path("out.map").display());
    let scratch_map = format!("--Map={}", t.path("scratch.map").display());
    for (session, k, want) in
        [("0000001", 1, Verdict::Full), ("0000002", 2, Verdict::Full), ("0000002", 3, Verdict::Patch)]
    {
        let source = format!("int k = {k};\nint dep(int x) {{ return x + k; }}\n");
        let name = format!("dep-a8ad5cf6355cea55.1kq0wd8hd5c3dsdg5nb81w3ce.{session}.rcgu.c");
        let object = t.compile(&name, &source, &["-O1"]);
        let _ = std::fs::remove_file(&rlib);
        if !pack_archive(&rlib, &[object]) {
            eprintln!("skipping: llvm-ar unavailable");
            return;
        }
        let log = t.link("out.wasm", &[&map]);
        assert_eq!(verdict(&log), want, "{session} {k}: {}", String::from_utf8_lossy(&log.stderr));
        assert_eq!(verdict(&t.link("scratch/out.wasm", &[&scratch_map])), Verdict::Full);
        let read = |name| std::fs::read_to_string(t.path(name)).unwrap();
        assert_eq!(read("out.map"), read("scratch.map"), "{session} {k}");
    }
}

const RLIB_MAIN: &str = "int dep(int);\n__attribute__((export_name(\"t_a\"))) int t_a(void) { return dep(2); }\n";

/// A member an in-place patch changed is known by its new bytes: rebuilt
/// as it was before, after a re-place of another unit that left the rlib
/// alone, it is re-placed, not taken for the member the state last recorded.
#[test]
fn rlib_members_patched_and_rebuilt_as_they_were_are_re_placed() {
    let Some(mut t) = Relink::with_clang(&["--incremental"]) else { return };
    let a1 = "int other(int);\n__attribute__((export_name(\"t_a\"))) int t_a(void) { return other(2) + 1; }\n";
    let a2 = "int other(int);\nint extra(int x) { return x * 3; }\n\
              __attribute__((export_name(\"t_a\"))) int t_a(void) { return other(2) + extra(2); }\n";
    let b1 = "int tb[3] = {4, 5, 6};\nint other(int x) { return tb[x % 3] * x; }\n";
    let b2 = "int tb[3] = {4, 5, 9};\nint other(int x) { return tb[x % 3] * x; }\n";
    let rlib = t.path("libdep-a8ad5cf6355cea55.rlib");
    let pack = |t: &Relink, b: &str| {
        let object = t.compile("dep-a8ad5cf6355cea55.1kq0wd8hd5c3dsdg5nb81w3ce.rcgu.c", b, &["-O1"]);
        let _ = std::fs::remove_file(&rlib);
        pack_archive(&rlib, &[object])
    };
    let a = t.compile("a.rcgu.c", a1, &["-O1"]).to_string_lossy().into_owned();
    if !pack(&t, b1) {
        eprintln!("skipping: llvm-ar unavailable");
        return;
    }
    t.inputs = vec![a, rlib.to_string_lossy().into_owned()];
    // Keep the new member hash across both a null link and a loose
    // object patch, then re-place the unit and put the old member back.
    let a3 = a1.replace("+ 1;", "+ 3;");
    let steps = [
        (None, None, Verdict::Full),
        (None, Some(b2), Verdict::Patch),
        (None, None, Verdict::Null),
        (Some(a3.as_str()), None, Verdict::Patch),
        (Some(a2), None, Verdict::Replace),
        (None, Some(b1), Verdict::Replace),
    ];
    for (step, (a, b, want)) in steps.into_iter().enumerate() {
        if let Some(a) = a {
            t.compile("a.rcgu.c", a, &["-O1"]);
        }
        if let Some(b) = b {
            assert!(pack(&t, b));
        }
        let log = t.link("out.wasm", &[]);
        let stderr = String::from_utf8_lossy(&log.stderr).into_owned();
        assert_eq!(verdict(&log), want, "step {step}: {stderr}");
        // The state is saved once the build is released.
        std::thread::sleep(std::time::Duration::from_millis(300));
        assert_eq!(verdict(&t.link("scratch/out.wasm", &[])), Verdict::Full);
        if let (Some(ran), Some(fresh)) = (behaviour(&t.path("out.wasm")), behaviour(&t.path("scratch/out.wasm"))) {
            assert_eq!(ran, fresh, "step {step}: {stderr}");
        }
    }
}

/// An edit to a dependency crate re-places the codegen units of its rlib
/// whose bytes changed, wherever the rebuild put them, and leaves the rest.
#[test]
fn rebuilt_rlibs_re_place_the_units_that_changed() {
    let other = "int other(int x) { return x * 7; }\n";
    let dep = |body: &str| format!("int other(int);\nint dep(int x) {{ {body} }}\n");
    let d1 = dep("return other(x) + 1;");
    let d2 = format!(
        "int table[3] = {{4, 5, 6}};\nint step(int x) {{ return table[x % 3] + x; }}\n{}",
        dep("return step(other(x));")
    );
    let d3 = format!(
        "int table[3] = {{7, 8, 9}};\nint step(int x) {{ return table[x % 3] * x; }}\n{}",
        dep("return step(other(x)) + 2;")
    );
    let (a, b) = ("0eop9ftowezjzfyliwsq4dlzm", "1kq0wd8hd5c3dsdg5nb81w3ce");
    let steps: [&[(&str, &str)]; 3] = [&[(a, &d1), (b, other)], &[(a, &d2), (b, other)], &[(a, &d3), (b, other)]];
    if let Some(verdicts) = rlib_steps(RLIB_MAIN, &steps) {
        assert_eq!(verdicts, [Verdict::Full, Verdict::Replace, Verdict::Replace]);
    }
}

/// A unit of a rebuilt rlib the link left out is pulled once an edit uses
/// it; one that now defines what the link has or uses relinks in full, as
/// the link might select it.
#[test]
fn rebuilt_rlibs_select_their_units_as_a_link_would() {
    let spare = "int spare(int x) { return x * 11; }\n";
    let dep = |body: &str| format!("int spare(int);\nint dep(int x) {{ {body} }}\n");
    let (d1, d2) = (dep("return x + 1;"), dep("int s = 3; for (int i = 0; i < x; i++) s += spare(i); return s;"));
    let steps: [&[(&str, &str)]; 2] = [
        &[("0eop9ftowezjzfyliwsq4dlzm", &d1), ("1kq0wd8hd5c3dsdg5nb81w3ce", spare)],
        &[("0eop9ftowezjzfyliwsq4dlzm", &d2), ("1kq0wd8hd5c3dsdg5nb81w3ce", spare)],
    ];
    if let Some(verdicts) = rlib_steps(RLIB_MAIN, &steps) {
        assert_eq!(verdicts, [Verdict::Full, Verdict::Replace]);
    }
    // `dep` moves to a unit the link did not have.
    let moved = "int dep(int x) { return x * 9 + 2; }\n";
    let steps: [&[(&str, &str)]; 2] = [
        &[("0eop9ftowezjzfyliwsq4dlzm", &d1), ("1kq0wd8hd5c3dsdg5nb81w3ce", spare)],
        &[("0eop9ftowezjzfyliwsq4dlzm", spare), ("2xx0wd8hd5c3dsdg5nb81w3ce", moved)],
    ];
    if let Some(verdicts) = rlib_steps(RLIB_MAIN, &steps) {
        assert_eq!(verdicts, [Verdict::Full, Verdict::Full]);
    }
}

/// A unit's definition the link left out as unused binds another unit's
/// reference all the same: a rebuild of the unit that defines it again,
/// once and once more, re-places it.
#[test]
fn rebuilt_rlibs_define_again_what_the_link_left_out() {
    let user = "int other(int);\nint helper(int);\n\
                int dep(int x) { return other(x) + 1; }\n\
                int unused_caller(int x) { return helper(x); }\n";
    let other = |n: usize| {
        let table = (0..n).map(|i| (i * 3 + n).to_string()).collect::<Vec<_>>().join(", ");
        format!(
            "int tb[{n}] = {{{table}}};\nint other(int x) {{ return tb[x % {n}] * x; }}\n\
             int helper(int x) {{ return x + {n}00; }}\n"
        )
    };
    let (a, b) = ("0eop9ftowezjzfyliwsq4dlzm", "1kq0wd8hd5c3dsdg5nb81w3ce");
    let (b1, b2, b3) = (other(2), other(3), other(4));
    let steps: [&[(&str, &str)]; 3] = [&[(a, user), (b, &b1)], &[(a, user), (b, &b2)], &[(a, user), (b, &b3)]];
    if let Some(verdicts) = rlib_steps(RLIB_MAIN, &steps) {
        assert_eq!(verdicts, [Verdict::Full, Verdict::Replace, Verdict::Replace]);
    }
}

/// A unit's unused definition that another unit refers to keeps a later
/// archive's member out of the link: a rebuild that drops it links in full,
/// as the member then comes in, exports and all.
#[test]
fn rebuilt_rlibs_dropping_what_the_link_left_out_relink_in_full() {
    let user = "int other(int);\nint helper(int);\n\
                int dep(int x) { return other(x) + 1; }\n\
                int unused_caller(int x) { return helper(x); }\n";
    let b1 = "int tb[2] = {4, 5};\nint other(int x) { return tb[x % 2] * x; }\n\
              int helper(int x) { return x + 100; }\n";
    let b2 = "int tb[3] = {4, 5, 6};\nint other(int x) { return tb[x % 3] * x; }\n";
    let later = "int helper(int x) { return x; }\n__attribute__((export_name(\"t_h\"))) int t_h(void) { return 42; }\n";
    let (a, b) = ("0eop9ftowezjzfyliwsq4dlzm", "1kq0wd8hd5c3dsdg5nb81w3ce");
    let steps: [&[(&str, &str)]; 2] = [&[(a, user), (b, b1)], &[(a, user), (b, b2)]];
    if let Some(verdicts) = rlib_steps_with(RLIB_MAIN, &steps, &[later]) {
        assert_eq!(verdicts, [Verdict::Full, Verdict::Full]);
    }
}

/// The same, where the reference came with an earlier re-place, which
/// placed the definition it uses.
#[test]
fn rebuilt_rlibs_dropping_what_a_re_place_came_to_use_relink_in_full() {
    let a1 = "int other(int);\nint dep(int x) { return other(x) + 1; }\n";
    let a2 = "int other(int);\nint helper(int);\nstatic int t2[2] = {1, 2};\n\
              int dep(int x) { return other(x) + t2[x % 2]; }\n\
              int unused_caller(int x) { return helper(x); }\n";
    let b1 = "int tb[2] = {4, 5};\nint other(int x) { return tb[x % 2] * x; }\n\
              int helper(int x) { return x + 100; }\n";
    let b2 = "int tb[3] = {4, 5, 6};\nint other(int x) { return tb[x % 3] * x; }\n";
    let later = "int helper(int x) { return x; }\n__attribute__((export_name(\"t_h\"))) int t_h(void) { return 42; }\n";
    let (a, b) = ("0eop9ftowezjzfyliwsq4dlzm", "1kq0wd8hd5c3dsdg5nb81w3ce");
    let steps: [&[(&str, &str)]; 3] = [&[(a, a1), (b, b1)], &[(a, a2), (b, b1)], &[(a, a2), (b, b2)]];
    if let Some(verdicts) = rlib_steps_with(RLIB_MAIN, &steps, &[later]) {
        assert_eq!(verdicts, [Verdict::Full, Verdict::Replace, Verdict::Full]);
    }
}

/// A loaded archive member's definition the link left out as unused still
/// clashes with one an edit adds: the relink fails as a scratch link does,
/// rather than re-place the edit.
#[test]
fn loaded_members_unused_definitions_still_clash() {
    let Some(mut t) = Relink::with_clang(&["--incremental"]) else { return };
    let member = t.compile("m.c", "int foo(int x) { return x * 3; }\nint bar(int x) { return x + 1000; }\n", &["-O1"]);
    let lib = t.path("libm.a");
    if !pack_archive(&lib, [&member]) {
        eprintln!("skipping: llvm-ar unavailable");
        return;
    }
    let first = "int foo(int);\n__attribute__((export_name(\"t_a\"))) int t_a(void) { return foo(2); }\n";
    let second = "int foo(int);\nstatic int tb[3] = {1, 2, 3};\nint bar(int x) { return x + tb[x % 3]; }\n\
                  __attribute__((export_name(\"t_a\"))) int t_a(void) { return foo(2) + bar(1); }\n";
    for (step, source) in [first, second].into_iter().enumerate() {
        let unit = t.compile("app.0eop9ftowezjzfyliwsq4dlzm.0aaaaaa.rcgu.c", source, &["-O1"]);
        t.inputs = vec![unit.to_string_lossy().into_owned(), lib.to_string_lossy().into_owned()];
        let log = t.link("out.wasm", &[]);
        let stderr = String::from_utf8_lossy(&log.stderr);
        match step {
            0 => assert!(log.status.success(), "{stderr}"),
            _ => assert!(!log.status.success() && stderr.contains("duplicate symbol"), "{stderr}"),
        }
        std::thread::sleep(std::time::Duration::from_millis(300));
    }
}

/// rustc names an rlib's codegen units with a per-build suffix, so every
/// rebuild of a dependency renames its members: they are still the same
/// units, and a body edit to one patches in place.
#[test]
fn rebuilt_rlibs_whose_units_took_new_suffixes_patch() {
    let Some(mut t) = Relink::with_clang(&["--incremental"]) else { return };
    t.add(
        "main.c",
        "int dep(int);\n__attribute__((export_name(\"t_a\"))) int t_a(void) { return dep(2); }\n",
        &["-O1"],
    );
    let main = t.inputs.clone();
    let mut verdicts = Vec::new();
    for (session, factor) in [("02zgvts", 3), ("1ezv936", 5)] {
        let unit = format!("dep-a8ad5cf6355cea55.0eop9ftowezjzfyliwsq4dlzm.{session}.rcgu.c");
        let source = format!("int dep(int x) {{ return x * {factor}; }}\n");
        let member = t.compile(&unit, &source, &["-O1"]);
        let rlib = t.path("libdep-a8ad5cf6355cea55.rlib");
        let _ = std::fs::remove_file(&rlib);
        if !pack_archive(&rlib, [&member]) {
            eprintln!("skipping: llvm-ar unavailable");
            return;
        }
        std::fs::remove_file(&member).unwrap();
        t.inputs = [main.clone(), vec![rlib.to_string_lossy().into_owned()]].concat();
        let log = t.link("out.wasm", &[]);
        assert!(log.status.success(), "{}", String::from_utf8_lossy(&log.stderr));
        verdicts.push(verdict(&log));
    }
    assert_eq!(verdicts, [Verdict::Full, Verdict::Patch]);
    assert_eq!(verdict(&t.link("scratch/out.wasm", &[])), Verdict::Full);
    if let (Some(ran), Some(fresh)) = (behaviour(&t.path("out.wasm")), behaviour(&t.path("scratch/out.wasm"))) {
        assert_eq!(ran, fresh);
    }
}

/// Members of a rebuilt rlib that change order change which one a link
/// selects for a name two of them define: the first in the archive wins,
/// and a weak definition there leaves a strong one later unselected.
#[test]
fn rlib_members_that_change_order_select_as_a_link_would() {
    let Some(mut t) = Relink::with_clang(&["--incremental"]) else { return };
    let a1 = "int f(int);\nint g(int);\n__attribute__((export_name(\"t_a\"))) int t_a(void) { return f(2) + g(3); }\n";
    let a2 = "int f(int);\nint g(int);\nint h(int x) { return g(x) * 5; }\n\
              __attribute__((export_name(\"t_a\"))) int t_a(void) { return f(2) + h(4); }\n";
    let strong = "int f(int x) { return x * 100; }\n";
    let weak = "__attribute__((weak)) int f(int x) { return x + 1; }\nint g(int x) { return x * 3; }\n";
    let rlib = t.path("libdep-a8ad5cf6355cea55.rlib");
    let pack = |t: &Relink, first: (&str, &str), second: (&str, &str)| {
        let one = t.compile(&format!("dep-a8ad5cf6355cea55.{}.rcgu.c", first.0), first.1, &["-O1"]);
        let two = t.compile(&format!("dep-a8ad5cf6355cea55.{}.rcgu.c", second.0), second.1, &["-O1"]);
        let _ = std::fs::remove_file(&rlib);
        pack_archive(&rlib, &[one, two])
    };
    let (s, w) = (("0eop9ftowezjzfyliwsq4dlzm", strong), ("1kq0wd8hd5c3dsdg5nb81w3ce", weak));
    let a = t.compile("a.rcgu.c", a1, &["-O1"]).to_string_lossy().into_owned();
    if !pack(&t, s, w) {
        eprintln!("skipping: llvm-ar unavailable");
        return;
    }
    t.inputs = vec![a, rlib.to_string_lossy().into_owned()];
    // A re-place first, then the members swap places.
    let steps = [(None, None, Verdict::Full), (Some(a2), None, Verdict::Replace), (None, Some((w, s)), Verdict::Full)];
    for (step, (a, order, want)) in steps.into_iter().enumerate() {
        if let Some(a) = a {
            t.compile("a.rcgu.c", a, &["-O1"]);
        }
        if let Some((first, second)) = order {
            assert!(pack(&t, first, second));
        }
        let log = t.link("out.wasm", &[]);
        let stderr = String::from_utf8_lossy(&log.stderr).into_owned();
        assert_eq!(verdict(&log), want, "step {step}: {stderr}");
        std::thread::sleep(std::time::Duration::from_millis(300));
        assert_eq!(verdict(&t.link("scratch/out.wasm", &[])), Verdict::Full);
        if let (Some(ran), Some(fresh)) = (behaviour(&t.path("out.wasm")), behaviour(&t.path("scratch/out.wasm"))) {
            assert_eq!(ran, fresh, "step {step}: {stderr}");
        }
    }
}
