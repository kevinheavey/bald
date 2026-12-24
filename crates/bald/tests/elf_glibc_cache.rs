//! Exercise glibc's ldconfig and loader cache inside temporary roots.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::{CheckedCommand, write_fixture};
use bald_test_support_dynamic::driver::with_bald;
use bald_test_support_host_tools::skip_unless;
use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const LOADER: &str = "/lib64/ld-linux-x86-64.so.2";
const SONAME: &str = "libbald_cache_marker.so";
const RUNNER: &str = r#"
#include <dlfcn.h>
#include <stdio.h>
int main(int argc, char **argv) {
    if (argc != 2) return 1;
    void *h = dlopen(argv[1], RTLD_NOW);
    if (!h) {puts("missing"); return 0;}
    int (*value)(void) = dlsym(h, "value");
    if (!value) return 2;
    printf("%d\n", value());
    return dlclose(h);
}
"#;

fn ldconfig() -> Option<Command> {
    let binary = ["/usr/sbin/ldconfig", "/sbin/ldconfig"].into_iter().find(|file| Path::new(file).is_file());
    if binary.is_none() {
        eprintln!("skipping: ldconfig case: ldconfig unavailable");
    }
    binary.map(|file| {
        let mut command = Command::new(file);
        command.env_clear().env("LC_ALL", "C");
        command
    })
}

fn marker(t: &mut TestDir, destination: &Path, soname: Option<&str>, value: u8, isa_level: Option<u8>) {
    fs::create_dir_all(destination.parent().unwrap()).unwrap();
    let source = format!("int value(void) {{return {value};}}");
    let object = t.obj("marker.c", &source, &["-fPIC"]);
    let mut cmd = with_bald("cc", t);
    cmd.args(["-shared", "-nostdlib"]).arg(object);
    if let Some(name) = soname {
        cmd.arg(format!("-Wl,-soname,{name}"));
    }
    if let Some(level) = isa_level {
        cmd.arg(format!("-Wl,-z,x86-64-v{level}"));
    }
    cmd.arg("-o").arg(destination).checked_as("link cache marker");
    if let Some(level) = isa_level {
        let notes = readelf_stdout(&["-Wn"], destination);
        assert!(notes.contains(&format!("x86 ISA needed: x86-64-v{level}")), "{notes}");
    }
}

#[test]
fn tst_ldconfig_x() {
    let Some(mut cmd) = ldconfig() else { return };
    let t = TestDir::new();
    fs::create_dir(t.path("lib")).unwrap();
    let links = [
        (t.path("lib/libmissing.so.1"), PathBuf::from("libmissing.so.1.1")),
        (t.path("lib/libmissing2.so.1.1"), t.path("opt/sw/lib/libmissing2.so.1.1")),
    ];
    for (name, target) in &links {
        symlink(target, name).unwrap();
    }
    cmd.args(["-i", "-X", "-f", "/dev/null", "-C"])
        .arg(t.path("ld.so.cache"))
        .arg(t.path("lib"))
        .checked_as("run ldconfig -X");
    for (name, target) in links {
        assert_eq!(fs::read_link(name).unwrap(), target);
    }
}

#[test]
fn tst_ldconfig_p() {
    let Some(mut cmd) = ldconfig() else { return };
    let cache = "/etc/ld.so.cache";
    skip_unless!(Path::new(cache).is_file(), "skipping: ldconfig -p: system cache unavailable");
    let out = cmd.args(["-p", "-C", cache]).checked_as("print system cache");
    let listing = String::from_utf8(out.stdout).unwrap();
    let mut lines = listing.lines();
    assert!(lines.next().unwrap().ends_with("libs found in cache `/etc/ld.so.cache'"));
    assert!(lines.any(|line| line.starts_with("\tlibc.so.") && line.contains(" => ")), "{listing}");
}

#[test]
fn tst_ldconfig_soname() {
    let Some(mut cmd) = ldconfig() else { return };
    let mut t = TestDir::new();
    let dir = t.path("lib");
    let versioned = "libversioned.so.1.2.3";
    marker(&mut t, &dir.join(versioned), Some("libversioned.so.1"), 1, None);
    marker(&mut t, &dir.join("libunversioned.so.1.2.3"), None, 2, None);
    cmd.arg("-vn").arg(&dir).checked_as("create SONAME symlinks");
    let links: Vec<_> = fs::read_dir(&dir)
        .unwrap()
        .map(Result::unwrap)
        .filter(|entry| entry.file_type().unwrap().is_symlink())
        .map(|entry| entry.file_name())
        .collect();
    assert_eq!(links, ["libversioned.so.1"]);
    assert_eq!(fs::read_link(dir.join("libversioned.so.1")).unwrap(), Path::new(versioned));
}

struct Root {
    test: TestDir,
    root: PathBuf,
    ldconfig: PathBuf,
}

impl Root {
    fn new() -> Option<Self> {
        let ldconfig = PathBuf::from(ldconfig()?.get_program());
        let test = TestDir::new();
        let root = test.path("root");
        for directory in ["etc", "lib", "lib64", "markers"] {
            fs::create_dir_all(root.join(directory)).unwrap();
        }
        fs::copy(LOADER, root.join(LOADER.trim_start_matches('/'))).unwrap();
        let libc = Command::new("cc").arg("-print-file-name=libc.so.6").checked_as("find libc");
        let libc = std::str::from_utf8(&libc.stdout).unwrap().trim();
        fs::copy(libc, root.join("lib/libc.so.6")).unwrap();
        let mut fixture = Self { test, root, ldconfig };
        let runner = fixture.test.obj("runner.c", RUNNER, &["-fPIE"]);
        with_bald("cc", &fixture.test)
            .arg(runner)
            .args(["-pie", "-ldl", "-o"])
            .arg(fixture.root.join("runner"))
            .checked_as("link cache test program");
        let probe = fixture.in_root(&[], SONAME);
        if probe.as_ref().is_err_and(|err| err.kind() == std::io::ErrorKind::NotFound)
            || probe.as_ref().is_ok_and(|out| {
                let stderr = String::from_utf8_lossy(&out.stderr);
                // util-linux reports a refused user namespace in its own words:
                // "unshare failed: ..." or "unshare: write failed /proc/self/uid_map: ...".
                (stderr.contains("unshare") && stderr.contains("Operation not permitted"))
                    || stderr.contains("cannot change root")
            })
        {
            eprintln!("skipping: loader cache case: unprivileged chroot unavailable");
            return None;
        }
        assert_eq!(Self::check(probe), "missing");
        Some(fixture)
    }

    fn namespace(&self) -> Command {
        let mut command = Command::new("unshare");
        command.env_clear().env("PATH", "/usr/sbin:/usr/bin:/sbin:/bin").env("LC_ALL", "C").args(["-Ur", "--"]);
        command
    }

    fn configure(&self) {
        fs::write(self.root.join("etc/ld.so.conf"), "/markers\n").unwrap();
    }

    fn refresh(&self) {
        self.namespace()
            .arg(&self.ldconfig)
            .args(["-i", "-r"])
            .arg(&self.root)
            .checked_as("generate isolated loader cache");
    }

    fn marker(&mut self, soname: &str, subdir: &str, value: u8, isa_level: Option<u8>) {
        let base = self.root.join("markers");
        let directory = if subdir.is_empty() { base } else { base.join("glibc-hwcaps").join(subdir) };
        marker(&mut self.test, &directory.join(soname), Some(soname), value, isa_level);
    }

    fn in_root(&self, options: &[&str], soname: &str) -> std::io::Result<Output> {
        self.namespace().arg("chroot").arg(&self.root).arg(LOADER).args(options).args(["/runner", soname]).output()
    }

    fn check(result: std::io::Result<Output>) -> String {
        let out = result.unwrap();
        assert!(out.status.success(), "loader failed: {}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap().trim_end().to_string()
    }

    fn load(&self, soname: &str) -> String {
        Self::check(self.in_root(&[], soname))
    }
}

#[test]
fn tst_ldconfig_ld_so_conf_update() {
    let Some(mut root) = Root::new() else { return };
    root.marker(SONAME, "", 42, None);
    assert_eq!(root.load(SONAME), "missing");
    root.refresh();
    assert_eq!(root.load(SONAME), "missing");
    root.configure();
    assert_eq!(root.load(SONAME), "missing");
    root.refresh();
    assert_eq!(root.load(SONAME), "42");
}

fn isa_levels() -> Vec<&'static str> {
    let out = Command::new(LOADER).arg("--help").env_clear().checked_as("list loader ISA levels");
    let help = String::from_utf8(out.stdout).unwrap();
    ["x86-64-v2", "x86-64-v3", "x86-64-v4"]
        .into_iter()
        .filter(|level| help.contains(&format!("  {level} (supported, searched)")))
        .collect()
}

#[test]
fn tst_glibc_hwcaps_cache() {
    let Some(mut root) = Root::new() else { return };
    root.configure();
    let supported = isa_levels();
    for highest in 2..=4 {
        let soname = format!("libbald_cache_level_{highest}.so");
        root.marker(&soname, "", 1, None);
        for level in 2..=highest {
            root.marker(&soname, &format!("x86-64-v{level}"), level, None);
        }
    }
    root.refresh();
    for highest in 2..=4 {
        let expected =
            (2..=highest).rev().find(|level| supported.contains(&format!("x86-64-v{level}").as_str())).unwrap_or(1);
        assert_eq!(root.load(&format!("libbald_cache_level_{highest}.so")), expected.to_string());
    }
}

#[test]
fn tst_glibc_hwcaps_2_cache() {
    let Some(mut root) = Root::new() else { return };
    root.configure();
    root.marker(SONAME, "", 1, None);
    root.marker(SONAME, "x86-64-v2", 3, Some(3));
    root.marker(SONAME, "x86-64-v3", 4, Some(4));
    root.refresh();
    let supported = isa_levels();
    let expected = if supported.contains(&"x86-64-v4") {
        "4"
    } else if supported.contains(&"x86-64-v3") {
        "3"
    } else {
        "1"
    };
    assert_eq!(root.load(SONAME), expected);
}

#[test]
fn tst_glibc_hwcaps_prepend_cache() {
    let Some(mut root) = Root::new() else { return };
    root.configure();
    let options = ["--glibc-hwcaps-prepend", "prepend3:prepend2"];
    let load = |root: &Root| Root::check(root.in_root(&options, SONAME));
    assert_eq!(load(&root), "missing");
    root.marker(SONAME, "", 1, None);
    root.refresh();
    assert_eq!(load(&root), "1");
    root.marker(SONAME, "prepend2", 2, None);
    assert_eq!(load(&root), "1");
    root.refresh();
    assert_eq!(load(&root), "2");
    root.marker(SONAME, "prepend3", 3, None);
    assert_eq!(load(&root), "2");
    root.refresh();
    assert_eq!(load(&root), "3");
    fs::remove_file(root.root.join("markers/glibc-hwcaps/prepend3").join(SONAME)).unwrap();
    assert_eq!(load(&root), "missing");
    root.refresh();
    assert_eq!(load(&root), "2");
}

fn root_program(root: &mut Root, source: &str, flags: &[&str]) {
    let object = root.test.obj("test.c", source, &["-fPIE"]);
    with_bald("cc", &root.test)
        .arg(object)
        .args(flags)
        .output_file(root.root.join("test"))
        .checked_as("link isolated-root program");
}

#[test]
fn tst_rootdir() {
    let Some(mut root) = Root::new() else { return };
    let shared = root.root.join(SONAME);
    marker(&mut root.test, &shared, Some(SONAME), 42, None);
    assert_eq!(root.load(SONAME), "missing");
    let out = root
        .namespace()
        .env("LD_LIBRARY_PATH", "/")
        .arg("chroot")
        .arg(&root.root)
        .args(["/runner", SONAME])
        .checked_as("resolve library through LD_LIBRARY_PATH=/ inside temporary root");
    assert_eq!(out.stdout, b"42\n");
}

#[test]
fn tst_dlopen_self_container() {
    let Some(mut root) = Root::new() else { return };
    for flag in ["-no-pie", "-pie"] {
        root_program(
            &mut root,
            r#"
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int rejected(const char *path) {
    if (dlopen(path, RTLD_LAZY)) return 0;
    const char *error = dlerror();
    return error && strstr(error, "cannot dynamically load") && strstr(error, "executable");
}
int main(int argc, char **argv) {
    char *canonical = realpath(argv[0], NULL);
    if (!canonical || !rejected(argv[0]) || !rejected(canonical)) return 1;
    free(canonical);
    puts("rejected");
    return 0;
}
"#,
            &[flag, "-ldl"],
        );
        symlink("/test", root.root.join("alias")).unwrap();
        let out = root
            .namespace()
            .arg("chroot")
            .arg(&root.root)
            .arg("/alias")
            .checked_as("reject dlopen of self under an alternate path");
        assert_eq!(out.stdout, b"rejected\n");
        fs::remove_file(root.root.join("alias")).unwrap();
    }
}

#[test]
fn tst_dlopen_tlsmodid_container() {
    let Some(mut root) = Root::new() else { return };
    let tool = Path::new("/usr/bin/iconv");
    skip_unless!(tool.is_file(), "skipping: container TLS module ID check: iconv unavailable");
    fs::copy(tool, root.root.join("iconv")).unwrap();
    root_program(
        &mut root,
        r#"
#include <dlfcn.h>
#include <pthread.h>
#include <stdio.h>
#include <string.h>
static __thread int state = 41;
static void *check(void *success) {
    if (++state != 42) return NULL;
    return success;
}
int main(void) {
    for (int i = 0; i < 100; ++i) {
        if (dlopen("/iconv", RTLD_LAZY)) return 1;
        const char *error = dlerror();
        if (!error || !strstr(error, "cannot dynamically load") || !strstr(error, "executable")) return 2;
        pthread_t thread;
        void *result;
        if (pthread_create(&thread, NULL, check, &thread) || pthread_join(thread, &result) || result != &thread) return 3;
    }
    if (++state != 42) return 4;
    puts("100 rejections");
    return 0;
}
"#,
        &["-pie", "-pthread", "-ldl"],
    );
    let out = root
        .namespace()
        .arg("chroot")
        .arg(&root.root)
        .arg("/test")
        .checked_as("reject an isolated iconv executable while allocating TLS in new threads");
    assert_eq!(out.stdout, b"100 rejections\n");
}

#[test]
fn tst_preload_pthread_libc() {
    let Some(root) = Root::new() else { return };
    let library = Command::new("cc").arg("-print-file-name=libpthread.so.0").checked_as("find libpthread");
    let libpthread = std::str::from_utf8(&library.stdout).unwrap().trim();
    fs::copy(libpthread, root.root.join("lib/libpthread.so.0")).unwrap();
    let out = root
        .namespace()
        .arg("chroot")
        .arg(&root.root)
        .args([LOADER, "--preload", "libpthread.so.0", "/lib/libc.so.6"])
        .env("LD_BIND_NOW", "1")
        .checked_as("run libc with an eagerly relocated pthread preload");
    let version = String::from_utf8(out.stdout).unwrap();
    assert!(version.contains("GNU C Library"), "{version}");
}

#[test]
fn tst_pldd() {
    skip_unless!(Path::new("/usr/bin/pldd").is_file(), "skipping: pldd case: pldd unavailable");
    let scope = fs::read_to_string("/proc/sys/kernel/yama/ptrace_scope").unwrap_or_default();
    if matches!(scope.trim().parse::<u8>(), Ok(2..)) {
        eprintln!("skipping: pldd case: ptrace of a child is disabled");
        return;
    }
    let mut t = TestDir::new();
    let fixture = t.obj(
        "pldd.c",
        r#"
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/prctl.h>
#include <unistd.h>
int main(void) {
    int ready[2];
    if (pipe(ready)) return 1;
    pid_t parent = getpid();
    pid_t child = fork();
    if (child == -1) return 2;
    if (child == 0) {
        if (prctl(PR_SET_PDEATHSIG, SIGTERM) || getppid() != parent) _exit(3);
        close(ready[0]);
        close(1);
        close(2);
        if (write(ready[1], "x", 1) != 1) _exit(4);
        close(ready[1]);
        alarm(20);
        pause();
        _exit(0);
    }
    close(ready[1]);
    char byte;
    if (read(ready[0], &byte, 1) != 1) return 5;
    close(ready[0]);
    char pid[32];
    snprintf(pid, sizeof pid, "%ld", (long) child);
    execl("/usr/bin/pldd", "pldd", pid, NULL);
    return 6;
}
"#,
        &["-fPIE"],
    );
    let executable = t.path("inspect");
    with_bald("cc", &t).arg(fixture).args(["-pie", "-o"]).arg(&executable).checked_as("link pldd's child fixture");
    let out = Command::new("timeout").arg("20s").arg(executable).env_clear().output().unwrap();
    let diagnostic = String::from_utf8_lossy(&out.stderr);
    if !out.status.success() && diagnostic.contains("Operation not permitted") {
        eprintln!("skipping: pldd case: ptrace of the test child unavailable");
        return;
    }
    assert!(out.status.success(), "pldd: {diagnostic}");
    let listing = String::from_utf8(out.stdout).unwrap();
    assert!(listing.lines().any(|line| line.ends_with("/libc.so.6")), "{listing}");
    assert!(listing.lines().any(|line| line.ends_with("/ld-linux-x86-64.so.2")), "{listing}");
}

#[test]
fn tst_dl_hwcaps_split() {
    let Some(mut root) = Root::new() else { return };
    root.configure();
    root.marker(SONAME, "", 1, None);
    root.marker(SONAME, "first", 2, None);
    root.marker(SONAME, "second", 3, None);
    root.refresh();
    for (list, expected) in [
        ("", "1"),
        (":", "1"),
        ("::", "1"),
        ("first", "2"),
        (":first", "2"),
        ("first:", "2"),
        (":first:", "2"),
        ("first:second", "2"),
        ("first::second", "2"),
        (":first:second:", "2"),
        ("second::first", "3"),
        ("unknown::second", "3"),
    ] {
        let actual = Root::check(root.in_root(&["--glibc-hwcaps-prepend", list], SONAME));
        assert_eq!(actual, expected, "{list:?}");
    }
}

#[test]
fn tst_dl_is_dso() {
    let Some(mut cmd) = ldconfig() else { return };
    let mut t = TestDir::new();
    let lib = t.path("lib");
    for (name, soname) in [("libc-2.12.so", "libbald_c_fixture.so.6"), ("ld-2.12.so", "ld-bald-fixture.so.2")] {
        marker(&mut t, &lib.join(name), Some(soname), 42, None);
    }
    cmd.args(["-i", "-n"]).arg(&lib).checked_as("recognize version-named ELF libraries in ldconfig");
    assert_eq!(fs::read_link(lib.join("libbald_c_fixture.so.6")).unwrap(), Path::new("libc-2.12.so"));
    assert_eq!(fs::read_link(lib.join("ld-bald-fixture.so.2")).unwrap(), Path::new("ld-2.12.so"));
}

#[test]
fn tst_stringtable() {
    let Some(mut cmd) = ldconfig() else { return };
    let mut t = TestDir::new();
    let library = t.path("fixture.so");
    marker(&mut t, &library, None, 42, None);
    let dir = t.path("many");
    fs::create_dir(&dir).unwrap();
    let names: Vec<_> =
        (0..96).flat_map(|index| [format!("lib{index}.so"), format!("libprefixlib{index}.so")]).collect();
    for name in &names {
        fs::hard_link(&library, dir.join(name)).unwrap();
    }
    let conf = t.path("ld.so.conf");
    let cache = t.path("ld.so.cache");
    fs::write(&conf, format!("{}\n", dir.display())).unwrap();
    cmd.args(["-X", "-i", "-c", "new", "-C"])
        .arg(&cache)
        .arg("-f")
        .arg(conf)
        .checked_as("construct an ldconfig cache containing shared string suffixes");
    let data = fs::read(cache).unwrap();
    assert!(data.starts_with(b"glibc-ld.so.cache1.1"));
    let field = |offset: usize| u32::from_le_bytes(data[offset..offset + 4].try_into().unwrap()) as usize;
    let count = field(20);
    let start = 48 + 24 * count;
    let end = start + field(24);
    let mut keys = std::collections::BTreeMap::new();
    for entry in 0..count {
        let key = field(48 + 24 * entry + 4);
        assert!((start..end).contains(&key), "string pointer outside the cache string table");
        let tail = &data[key..end];
        let name = std::str::from_utf8(&tail[..tail.iter().position(|byte| *byte == 0).unwrap()]).unwrap();
        if names.iter().any(|expected| expected == name) {
            let value = field(48 + 24 * entry + 8);
            assert!((start..end).contains(&value), "path pointer outside the cache string table");
            let tail = &data[value..end];
            let file = std::str::from_utf8(&tail[..tail.iter().position(|byte| *byte == 0).unwrap()]).unwrap();
            assert_eq!(file, dir.join(name).to_str().unwrap());
            keys.insert(name, (key, value, file.len() - name.len()));
        }
    }
    assert_eq!(keys.len(), names.len(), "{keys:?}");
    for index in 0..96 {
        let (short, short_path, prefix_size) = keys[format!("lib{index}.so").as_str()];
        let (long, long_path, _) = keys[format!("libprefixlib{index}.so").as_str()];
        // A key can share storage with either path or with the longer name.
        let prefix = "libprefix".len();
        assert!(
            [short_path + prefix_size, long_path + prefix_size + prefix, long + prefix].contains(&short),
            "suffix for lib{index}.so is stored independently"
        );
    }
}

#[test]
fn tst_ldconfig_bad_aux_cache() {
    let Some(mut root) = Root::new() else { return };
    root.marker(SONAME, "", 42, None);
    root.configure();
    // Exercise a stale format signature without passing untrusted offsets to the loader.
    let aux_dir = root.root.join("var/cache/ldconfig");
    fs::create_dir_all(&aux_dir).unwrap();
    let aux = write_fixture(aux_dir.join("aux-cache"), b"old cache format\n");
    root.namespace()
        .arg(&root.ldconfig)
        .arg("-r")
        .arg(&root.root)
        .checked_as("regenerate loader cache with an unrecognized auxiliary file");
    assert_eq!(root.load(SONAME), "42");
    assert!(!fs::read(aux).unwrap().starts_with(b"old cache format"));
}
