//! Exercise glibc's ldconfig and loader cache inside temporary roots.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_dynamic::driver::with_bald;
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
        eprintln!("skipping ldconfig case: ldconfig unavailable");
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
    output_ok(cmd.arg("-o").arg(destination), "link cache marker");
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
    output_ok(
        cmd.args(["-i", "-X", "-f", "/dev/null", "-C"]).arg(t.path("ld.so.cache")).arg(t.path("lib")),
        "run ldconfig -X",
    );
    for (name, target) in links {
        assert_eq!(fs::read_link(name).unwrap(), target);
    }
}

#[test]
fn tst_ldconfig_p() {
    let Some(mut cmd) = ldconfig() else { return };
    let cache = "/etc/ld.so.cache";
    if !Path::new(cache).is_file() {
        eprintln!("skipping ldconfig -p: system cache unavailable");
        return;
    }
    let out = output_ok(cmd.args(["-p", "-C", cache]), "print system cache");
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
    output_ok(cmd.arg("-vn").arg(&dir), "create SONAME symlinks");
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
        let libc = output_ok(Command::new("cc").arg("-print-file-name=libc.so.6"), "find libc");
        let libc = std::str::from_utf8(&libc.stdout).unwrap().trim();
        fs::copy(libc, root.join("lib/libc.so.6")).unwrap();
        let mut fixture = Self { test, root, ldconfig };
        let runner = fixture.test.obj("runner.c", RUNNER, &["-fPIE"]);
        output_ok(
            with_bald("cc", &fixture.test).arg(runner).args(["-pie", "-ldl", "-o"]).arg(fixture.root.join("runner")),
            "link cache test program",
        );
        let probe = fixture.in_root(&[], SONAME);
        if probe.as_ref().is_err_and(|err| err.kind() == std::io::ErrorKind::NotFound)
            || probe.as_ref().is_ok_and(|out| {
                let stderr = String::from_utf8_lossy(&out.stderr);
                stderr.contains("unshare failed: Operation not permitted") || stderr.contains("cannot change root")
            })
        {
            eprintln!("skipping loader cache case: unprivileged chroot unavailable");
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
        output_ok(
            self.namespace().arg(&self.ldconfig).args(["-i", "-r"]).arg(&self.root),
            "generate isolated loader cache",
        );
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
    let out = output_ok(Command::new(LOADER).arg("--help").env_clear(), "list loader ISA levels");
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
