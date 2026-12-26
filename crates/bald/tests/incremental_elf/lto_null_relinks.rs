//! A link that ran LLVM's gold plugin may be reused when nothing changed,
//! but never patched: a native edit can change what LTO kept or inlined.
#![cfg(target_os = "linux")]
use bald_test_support_base::{bald_executable, elf_core::TestDir};
use bald_test_support_drivers::{CheckedCommand, command_in};
use std::path::PathBuf;
use std::process::Command;

fn compile(t: &TestDir, name: &str, source: &str, options: &[&str]) {
    std::fs::write(t.path(&format!("{name}.c")), source).unwrap();
    command_in("clang", t.dir.path())
        .args(["-O2", "-c", &format!("{name}.c"), "-o"])
        .arg(format!("{name}.o"))
        .args(options)
        .checked_as("compile fixture");
}

fn stats(output: &std::process::Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

/// Relinks of the same program take the null path only while nothing changed.
fn relinked(text: &str) -> bool {
    text.contains("null-link")
}

#[test]
fn an_unchanged_lto_relink_reuses_the_output_and_any_edit_links_in_full() {
    let t = TestDir::new();
    let ld = t.path("ld.lld");
    std::os::unix::fs::symlink(bald_executable(), &ld).unwrap();
    compile(&t, "a", "int a(int x){return x+1;}\n", &["-flto=thin"]);
    compile(&t, "main", "int a(int),n(int);int main(int c,char**v){return a(c)+n(c);}\n", &["-flto=thin"]);
    compile(&t, "n", "int n(int x){return x+10;}\n", &[]);
    let link = |extra: &[&str]| {
        let output = command_in("clang", t.dir.path())
            .env_remove("BALD_CACHE")
            .arg(format!("--ld-path={}", ld.display()))
            .args([
                "-flto=thin",
                "-Wl,--incremental",
                "-Wl,--stats",
                "-Wl,--no-fork",
                "main.o",
                "a.o",
                "n.o",
                "-o",
                "out",
            ])
            .args(extra)
            .checked_as("link fixture");
        let status = Command::new(t.path("out")).status().unwrap().code().unwrap();
        (stats(&output), status)
    };
    let (first, status) = link(&[]);
    assert!(!relinked(&first), "{first}");
    assert_eq!(status, 13);
    let (again, status) = link(&[]);
    assert!(relinked(&again), "an unchanged LTO relink reuses the output: {again}");
    assert_eq!(status, 13);

    compile(&t, "n", "int n(int x){return x+20;}\n", &[]);
    let (native, status) = link(&[]);
    assert!(!relinked(&native) && !native.contains("patch-link"), "a native edit links in full: {native}");
    assert!(native.contains("only an unchanged relink"), "{native}");
    assert_eq!(status, 23);
    assert!(relinked(&link(&[]).0));

    compile(&t, "a", "int a(int x){return x+2;}\n", &["-flto=thin"]);
    let (bitcode, status) = link(&[]);
    assert!(!relinked(&bitcode) && !bitcode.contains("patch-link"), "{bitcode}");
    assert_eq!(status, 24);
    assert!(relinked(&link(&[]).0));

    // An option this proof does not know keeps every relink in full.
    let unknown = ["-Wl,-mllvm,-inline-threshold=100"];
    link(&unknown);
    let (vetoed, status) = link(&unknown);
    assert!(!relinked(&vetoed), "{vetoed}");
    assert_eq!(status, 24);
}

#[test]
fn a_replaced_plugin_links_in_full() {
    let t = TestDir::new();
    let found = bald_test_support_dynamic::elf_dynamic::clang_llvmgold_path().expect("clang's LLVMgold.so");
    let plugin = t.path("LLVMgold.so");
    std::fs::copy(found, &plugin).unwrap();
    compile(&t, "a", "int entry(void){return 0;}\n", &["-flto"]);
    let ld = t.path("ld.bfd");
    std::os::unix::fs::symlink(bald_executable(), &ld).unwrap();
    let link = || {
        stats(
            &command_in(&ld, t.dir.path())
                .env_remove("BALD_CACHE")
                .arg("-plugin")
                .arg(&plugin)
                .args(["--incremental", "--stats", "--no-fork", "-e", "entry", "a.o", "-o", "out"])
                .checked_as("link fixture"),
        )
    };
    // The copy must be old enough for the first link to trust its times.
    std::thread::sleep(std::time::Duration::from_millis(100));
    link();
    let again = link();
    assert!(relinked(&again), "an unchanged GNU-mode LTO relink reuses the output: {again}");
    let file = std::fs::File::options().write(true).open(&plugin).unwrap();
    file.set_modified(std::time::SystemTime::now() - std::time::Duration::from_secs(3600)).unwrap();
    // A file changed this recently could change again unseen, whatever its times say.
    std::thread::sleep(std::time::Duration::from_millis(100));
    let replaced = link();
    assert!(!relinked(&replaced), "a replaced plugin links in full: {replaced}");
    let last = link();
    assert!(relinked(&last), "{last}");
}

#[test]
fn an_incremental_thinlto_link_keeps_a_cache_beside_its_relink_cache() {
    let t = TestDir::new();
    let ld = t.path("ld.lld");
    std::os::unix::fs::symlink(bald_executable(), &ld).unwrap();
    compile(&t, "a", "int a(int x){return x+1;}\n", &["-flto=thin"]);
    compile(&t, "main", "int a(int);int main(int c,char**v){return a(c);}\n", &["-flto=thin"]);
    let link = |out: &str, extra: &[&str]| {
        command_in("clang", t.dir.path())
            .env_remove("BALD_CACHE")
            .arg(format!("--ld-path={}", ld.display()))
            .args(["-flto=thin", "-Wl,--no-fork", "main.o", "a.o", "-o", out])
            .args(extra)
            .checked_as("link fixture");
        assert_eq!(Command::new(t.path(out)).status().unwrap().code(), Some(2));
    };
    // Links with LLVM options of their own keep a subdirectory for them.
    fn entries(dir: PathBuf) -> usize {
        std::fs::read_dir(dir).map_or(0, |found| {
            found.flatten().map(|entry| if entry.path().is_dir() { entries(entry.path()) } else { 1 }).sum()
        })
    }
    link("auto", &["-Wl,--incremental"]);
    assert!(entries(t.cache_dir("auto").join("auto.bald-cache.thinlto")) >= 2, "both modules are cached");
    link("plain", &[]);
    assert!(!t.cache_dir("plain").join("plain.bald-cache.thinlto").exists(), "only --incremental keeps one");
    std::fs::create_dir(t.path("own")).unwrap();
    link("named", &["-Wl,--incremental", "-Wl,--thinlto-cache-dir=own"]);
    assert!(
        entries(t.path("own")) >= 2 && !t.cache_dir("named").join("named.bald-cache.thinlto").exists(),
        "a named cache is used instead"
    );
}

/// The cache Bald chose is optional: a damaged entry costs a recompile, and
/// never the link or a wrong program.
#[test]
fn a_damaged_entry_of_the_own_thinlto_cache_is_compiled_again() {
    fn entries(dir: PathBuf) -> Vec<PathBuf> {
        let found = std::fs::read_dir(dir).unwrap().map(|entry| entry.unwrap().path());
        let nested = found.map(|path| if path.is_dir() { entries(path) } else { vec![path] });
        nested.flatten().filter(|path| path.to_str().unwrap().contains("llvmcache-")).collect()
    }
    let t = TestDir::new();
    let ld = t.path("ld.lld");
    std::os::unix::fs::symlink(bald_executable(), &ld).unwrap();
    let source = |add| format!("__attribute__((noinline)) int a(int x){{volatile int y=x;return y+{add};}}\n");
    compile(&t, "main", "int a(int),b(int);int main(int c,char**v){return a(c)+b(c);}\n", &["-flto=thin"]);
    let b = "__attribute__((noinline)) int b(int x){volatile int y=x;return y*5;}\n";
    compile(&t, "b", b, &["-flto=thin", "-O1"]);
    let link = |out: &str| {
        command_in("clang", t.dir.path())
            .env_remove("BALD_CACHE")
            .arg(format!("--ld-path={}", ld.display()))
            .args(["-flto=thin", "-Wl,--no-fork", "-Wl,--incremental", "main.o", "a.o", "b.o", "-o", out])
            .checked_as("link fixture");
        std::fs::read(t.path(out)).unwrap()
    };
    let cut = |bytes: &mut Vec<u8>| bytes.truncate(bytes.len() / 2);
    let clear = |bytes: &mut Vec<u8>| bytes[64..72].fill(0);
    let empty = |bytes: &mut Vec<u8>| bytes.clear();
    for (add, damage) in [(1, &cut as &dyn Fn(&mut Vec<u8>)), (2, &clear), (3, &empty)] {
        compile(&t, "a", &source(add), &["-flto=thin", "-O1"]);
        link("out");
        for entry in entries(t.cache_dir("out").join("out.bald-cache.thinlto")) {
            let mut bytes = std::fs::read(&entry).unwrap();
            damage(&mut bytes);
            std::fs::write(entry, bytes).unwrap();
        }
        compile(&t, "a", &source(add + 10), &["-flto=thin", "-O1"]);
        let fresh = link(&format!("fresh{add}"));
        assert!(link("out") == fresh, "case {add}");
    }
}

/// LLVM's cache key leaves its command line options out: a relink that adds
/// one must compile every module again, as a fresh link does.
#[test]
fn an_incremental_thinlto_relink_follows_a_changed_llvm_option() {
    let t = TestDir::new();
    let ld = t.path("ld.lld");
    std::os::unix::fs::symlink(bald_executable(), &ld).unwrap();
    let source = "__attribute__((noinline)) int a(int x){return x+1;}\n";
    compile(&t, "a", source, &["-flto=thin"]);
    compile(&t, "main", "int a(int);int main(int c,char**v){return a(c);}\n", &["-flto=thin"]);
    let link = |out: &str, extra: &[&str]| {
        command_in("clang", t.dir.path())
            .env_remove("BALD_CACHE")
            .arg(format!("--ld-path={}", ld.display()))
            .args(["-flto=thin", "-Wl,--no-fork", "-Wl,--incremental", "main.o", "a.o", "-o", out])
            .args(extra)
            .checked_as("link fixture");
        std::fs::read(t.path(out)).unwrap()
    };
    let plain = link("out", &[]);
    let aligned = ["-Wl,-mllvm,-align-all-functions=8"];
    let fresh = link("fresh", &aligned);
    assert!(plain != fresh, "the option changes the code");
    assert!(link("out", &aligned) == fresh, "the relink's code follows the option");
    assert!(link("out", &[]) == plain, "and its removal");
}

/// Nor does LLVM's key hold what a file its options name says.
#[test]
fn an_incremental_thinlto_relink_follows_an_edited_list_of_basic_block_sections() {
    let t = TestDir::new();
    let ld = t.path("ld.lld");
    std::os::unix::fs::symlink(bald_executable(), &ld).unwrap();
    let source = "int b(int);int a(int x){if(x>3)return b(x)+2;for(int i=0;i<x;i++)x+=b(i);return x;}\n";
    compile(&t, "a", source, &["-flto=thin", "-O2"]);
    let main = "int a(int);__attribute__((noinline)) int b(int x){return x;}int main(int c,char**v){return a(c);}\n";
    compile(&t, "main", main, &["-flto=thin", "-O2"]);
    let link = |out: &str| {
        command_in("clang", t.dir.path())
            .env_remove("BALD_CACHE")
            .arg(format!("--ld-path={}", ld.display()))
            .args(["-flto=thin", "-Wl,--no-fork", "-Wl,--incremental", "main.o", "a.o", "-o", out])
            .arg("-Wl,--lto-basic-block-sections=list")
            .checked_as("link fixture");
        std::fs::read(t.path(out)).unwrap()
    };
    t.write("list", "v1\nf a\nc 0\n");
    let before = link("out");
    t.write("list", "v1\nf a\nc 0 1\nc 2\n");
    let fresh = link("fresh");
    assert!(before != fresh, "the list changes the code");
    assert!(link("out") == fresh, "the relink's code follows the edited list");
}

/// A cached module skips the backend, so it would write no DWARF object and
/// no remarks: a link asked for those keeps no ThinLTO cache of its own.
#[test]
fn an_incremental_thinlto_relink_writes_every_modules_dwarf_and_remarks_again() {
    let t = TestDir::new();
    let ld = t.path("ld.lld");
    std::os::unix::fs::symlink(bald_executable(), &ld).unwrap();
    compile(&t, "a", "int a(int x){return x+1;}\n", &["-flto=thin", "-g"]);
    compile(&t, "main", "int a(int);int main(int c,char**v){return a(c);}\n", &["-flto=thin", "-g"]);
    let written = || {
        let mut files: Vec<_> = std::fs::read_dir(t.path("side"))
            .unwrap()
            .flatten()
            .map(|file| (file.file_name(), file.metadata().unwrap().len()))
            .collect();
        files.sort();
        files
    };
    for option in ["-Wl,--plugin-opt=dwo_dir=side", "-Wl,--opt-remarks-filename=side/remarks"] {
        let link = |name: &str| {
            let _ = std::fs::remove_dir_all(t.path("side"));
            std::fs::create_dir(t.path("side")).unwrap();
            command_in("clang", t.dir.path())
                .env_remove("BALD_CACHE")
                .arg(format!("--ld-path={}", ld.display()))
                .args(["-flto=thin", "-Wl,--no-fork", "-Wl,--incremental", name, "main.o", "a.o", "-o", "out"])
                .checked_as("link fixture");
            written()
        };
        let first = link(option);
        assert!(first.iter().filter(|(_, size)| *size > 0).count() >= 2, "{option}: {first:?}");
        assert_eq!(link(option), first, "{option}: a relink writes each module's again");
        // As one after a link without the option does.
        link("-Wl,--threads=1");
        assert_eq!(link(option), first, "{option}");
    }
}

/// A cached module skips the backend, so it would write none of the temporaries
/// `-save-temps` asks for: such a link keeps no ThinLTO cache of its own.
#[test]
fn an_incremental_save_temps_link_writes_every_modules_temporaries_again() {
    let t = TestDir::new();
    let ld = t.path("ld.lld");
    std::os::unix::fs::symlink(bald_executable(), &ld).unwrap();
    compile(&t, "a", "int a(int x){return x+1;}\n", &["-flto=thin"]);
    compile(&t, "main", "int a(int);int main(int c,char**v){return a(c);}\n", &["-flto=thin"]);
    let temp = t.path("a.o.5.precodegen.bc");
    for option in ["-Wl,--save-temps", "-Wl,--plugin-opt=save-temps"] {
        for _ in 0..2 {
            let _ = std::fs::remove_file(&temp);
            command_in("clang", t.dir.path())
                .env_remove("BALD_CACHE")
                .arg(format!("--ld-path={}", ld.display()))
                .args(["-flto=thin", "-Wl,--no-fork", "-Wl,--incremental", option, "main.o", "a.o", "-o", "out"])
                .checked_as("link fixture");
            assert!(temp.is_file(), "{option}: every link writes each module's temporaries");
        }
        assert!(!t.cache_dir("out").join("out.bald-cache.thinlto").exists(), "{option}");
    }
}

#[test]
fn an_unchanged_gcc_lto_relink_reuses_the_output_and_an_edit_links_in_full() {
    let wrapper = Command::new("gcc").arg("-print-prog-name=lto-wrapper").output();
    bald_test_support_host_tools::skip_unless!(
        wrapper.is_ok_and(|output| std::path::Path::new(String::from_utf8_lossy(&output.stdout).trim()).is_file()),
        "skipping: GCC LTO support missing"
    );
    let t = TestDir::new();
    std::fs::create_dir(t.path("bin")).unwrap();
    bald_test_support_base::bald_as(&t.path("bin"), "ld.bfd");
    bald_test_support_base::bald_as(&t.path("bin"), "ld.lld");
    let gcc = |name: &str, source: &str| {
        std::fs::write(t.path(&format!("{name}.c")), source).unwrap();
        command_in("gcc", t.dir.path())
            .args(["-O2", "-flto", "-c", &format!("{name}.c")])
            .checked_as("compile fixture");
    };
    gcc("a", "int a(int x){return x+1;}\n");
    gcc("main", "int a(int);int main(int c,char**v){return a(c)+10;}\n");
    for personality in ["gnu", "lld"] {
        let link = |extra: &[&str]| {
            let output = command_in("gcc", t.dir.path())
                .env_remove("BALD_CACHE")
                .arg(if personality == "gnu" { "-fuse-ld=bfd" } else { "-fuse-ld=lld" })
                .args(["-O2", "-flto", "-Bbin", "-Wl,--incremental", "-Wl,--stats", "-Wl,--no-fork"])
                .args(extra)
                .args(["main.o", "a.o", "-o", "out"])
                .checked_as("link fixture");
            (stats(&output), Command::new(t.path("out")).status().unwrap().code().unwrap())
        };
        let (first, status) = link(&[]);
        assert!(!relinked(&first), "{personality}: {first}");
        assert_eq!(status, 12);
        let (again, _) = link(&[]);
        assert!(relinked(&again), "{personality}: an unchanged GCC LTO relink reuses the output: {again}");
        gcc("a", "int a(int x){return x+2;}\n");
        let (edited, status) = link(&[]);
        assert!(!relinked(&edited) && !edited.contains("patch-link"), "{personality}: {edited}");
        assert_eq!(status, 13);
        assert!(relinked(&link(&[]).0));
        // Another option reaches lto-wrapper through COLLECT_GCC_OPTIONS.
        assert!(!relinked(&link(&["-O1"]).0), "{personality}");
        gcc("a", "int a(int x){return x+1;}\n");
    }
}

/// GCC's compilers print their warnings themselves, so a relink that runs none prints them again.
#[test]
fn an_unchanged_gcc_lto_relink_repeats_the_compilers_warnings() {
    let wrapper = Command::new("gcc").arg("-print-prog-name=lto-wrapper").output();
    bald_test_support_host_tools::skip_unless!(
        wrapper.is_ok_and(|output| std::path::Path::new(String::from_utf8_lossy(&output.stdout).trim()).is_file()),
        "skipping: GCC LTO support missing"
    );
    let t = TestDir::new();
    std::fs::create_dir(t.path("bin")).unwrap();
    bald_test_support_base::bald_as(&t.path("bin"), "ld.bfd");
    t.write("a.c", "struct s { int x, y; } v;\n");
    t.write("main.c", "extern double v;\nint main(void) { return v != 0; }\n");
    command_in("gcc", t.dir.path()).args(["-flto", "-c", "a.c", "main.c"]).checked_as("compile fixture");
    let link = || {
        stats(
            &command_in("gcc", t.dir.path())
                .env_remove("BALD_CACHE")
                .args(["-flto", "-fuse-ld=bfd", "-Bbin", "-Wl,--incremental", "-Wl,--stats", "-Wl,--no-fork"])
                .args(["main.o", "a.o", "-o", "out"])
                .checked_as("link fixture"),
        )
    };
    let warnings = |text: &str| {
        let lines = text.lines().filter(|line| line.contains("main.c:") || line.contains("a.c:"));
        lines.map(str::to_owned).collect::<Vec<_>>()
    };
    let first = link();
    assert!(first.contains("[-Wlto-type-mismatch]"), "{first}");
    for _ in 0..2 {
        let again = link();
        assert!(relinked(&again), "{again}");
        assert_eq!(warnings(&again), warnings(&first), "{again}");
    }
}

#[test]
fn an_incremental_gcc_15_lto_link_keeps_gcc_s_partition_cache() {
    // The newest GCC driver installed, if it is GCC 15 or later.
    let Some(gcc) = ["gcc-16", "gcc-15", "gcc"].into_iter().find(|gcc| {
        Command::new(gcc).arg("-dumpversion").output().is_ok_and(|output| {
            String::from_utf8_lossy(&output.stdout).split('.').next().and_then(|major| major.trim().parse().ok())
                >= Some(15)
        })
    }) else {
        eprintln!("skipping: no GCC 15 or later");
        return;
    };
    let t = TestDir::new();
    std::fs::create_dir(t.path("bin")).unwrap();
    bald_test_support_base::bald_as(&t.path("bin"), "ld.bfd");
    bald_test_support_base::bald_as(&t.path("bin"), "ld.lld");
    let compile = |name: &str, source: &str| {
        std::fs::write(t.path(&format!("{name}.c")), source).unwrap();
        command_in(gcc, t.dir.path()).args(["-O2", "-flto", "-c", &format!("{name}.c")]).checked_as("compile fixture");
    };
    compile("a", "int a(int x){return x+1;}\n");
    compile("main", "int a(int);int main(int c,char**v){return a(c)+10;}\n");
    let link = |extra: &[&str]| {
        command_in(gcc, t.dir.path())
            .env_remove("BALD_CACHE")
            .arg("-fuse-ld=bfd")
            .args(["-O2", "-flto", "-Bbin", "-Wl,--incremental", "-Wl,--no-fork"])
            .args(extra)
            .args(["main.o", "a.o", "-o", "out"])
            .checked_as("link fixture");
        Command::new(t.path("out")).status().unwrap().code().unwrap()
    };
    assert_eq!(link(&[]), 12);
    let cache = t.cache_dir("out").join("out.bald-cache.gcc-lto");
    let partitions =
        || std::fs::read_dir(&cache).unwrap().flatten().filter(|entry| entry.file_name() != ".bald-links").count();
    assert!(partitions() > 0, "GCC's cache holds the partitions");
    compile("a", "int a(int x){return x+2;}\n");
    assert_eq!(link(&[]), 13, "an edit links with the cache, which GCC's plugin left intact");
    assert_eq!(std::fs::read_dir(cache.join(".bald-links")).unwrap().count(), 0, "the plugin deleted its links");
    std::fs::create_dir(t.path("own")).unwrap();
    compile("a", "int a(int x){return x+3;}\n");
    assert_eq!(link(&["-flto-incremental=own"]), 14);
    assert!(std::fs::read_dir(t.path("own")).unwrap().count() > 0, "a named cache is used instead");
}
