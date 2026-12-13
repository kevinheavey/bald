//! Replay an application and a versioned DSO built in the same directory.
//! Check both publications before each loader probe.
#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate::{Error, validate_invocation};
use bald_validate_capture::{Replay, replay};
use std::env;
use std::fs;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::path::{Path, PathBuf};
use std::process::Command;

struct Build<'a> {
    dir: &'a Path,
    compiler: &'a str,
    snapshot: PathBuf,
}

impl<'a> Build<'a> {
    fn new(dir: &'a Path, compiler: &'a str) -> Self {
        let tool = |key| fs::canonicalize(env::var_os(key).unwrap()).unwrap();
        symlink(tool("BALD_INTERNAL_TEST_GC_LINKER"), dir.join("ld.bfd")).unwrap();
        fs::create_dir(dir.join("shim")).unwrap();
        let shim = dir.join("shim/ld.bfd");
        fs::write(&shim, "#!/bin/sh\nexec \"$SNAPSHOT\" run frozen \"$DRIVER\" \"$@\" >pin\n").unwrap();
        fs::set_permissions(shim, fs::Permissions::from_mode(0o755)).unwrap();
        Self { dir, compiler, snapshot: tool("BALD_INTERNAL_TEST_SNAPSHOT") }
    }

    fn compile(&self, file: &str, source: &str) {
        fs::write(self.dir.join(file), source).unwrap();
        let mut cc = Command::new(self.compiler);
        cc.current_dir(self.dir).args(["-O2", "-c", file]);
        if file == "service.c" {
            cc.args(["-fPIC", "-fno-asynchronous-unwind-tables"]);
        } else {
            cc.arg("-fPIE");
        }
        assert!(cc.status().unwrap().success());
    }

    fn main(&self, size: usize, value: u8) {
        self.compile(
            "main.c",
            &format!(
                r#"
#include <stdio.h>
extern int leaf(void);
extern int answer(void);
_Thread_local volatile int numbers[{size}] = {{{value}}};
int main(void) {{
    printf("value=%d\n", leaf() + answer() + numbers[0]);
    return 0;
}}
"#
            ),
        );
    }

    fn leaf(&self, value: u8) {
        self.compile("leaf.c", &format!("int leaf(void){{return {value};}}"));
    }

    fn link(&self, cmd: &mut Command, route: &str, provider: bool) -> Replay {
        let run = cmd.current_dir(self.dir).output().unwrap();
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(run.status.success() && stderr.contains(route), "{cmd:?}: {stderr}");
        let pin = if provider { run.stdout } else { fs::read(self.dir.join("pin")).unwrap() };
        let dir = self.dir.join("frozen");
        let saved = replay(&dir, std::str::from_utf8(&pin).unwrap().trim()).unwrap();
        fs::remove_dir_all(dir).unwrap();
        let invocation = &saved.invocation;
        assert!(invocation.incremental && invocation.shared == provider);
        assert_eq!(saved.image, fs::read(&invocation.output).unwrap());
        let checked = validate_invocation(invocation, &saved.image).unwrap();
        if !provider {
            assert!(checked.dynamic_fields > 0 && checked.frames > 0 && checked.fields > 0);
            assert_eq!(invocation.gcc_plugin.is_some(), self.compiler == "gcc");
        }
        saved
    }

    fn provider(&self, version: u8, abi: u8, value: u8, route: &str) -> Replay {
        let soname = format!("libservice.so.{abi}");
        self.compile("service.c", &format!("int answer(void){{return {value};}}"));
        fs::write(self.dir.join("service.map"), format!("SERVICE_{version} {{ global: answer; }};")).unwrap();
        let mut cmd = Command::new(&self.snapshot);
        cmd.args(["run", "frozen"]).arg(self.dir.join("ld.bfd")).args([
            "--no-fork",
            "--stats",
            "--incremental",
            "-shared",
            "--hash-style=both",
            "-soname",
            &soname,
            "--version-script=service.map",
            "service.o",
            "-o",
            "libservice.so",
        ]);
        let saved = self.link(&mut cmd, route, true);
        let path = self.dir.join(soname);
        if !path.exists() {
            symlink("libservice.so", path).unwrap();
        }
        saved
    }

    fn client(&self, provider: &Replay, now: bool, route: &str, value: u8) -> Replay {
        let mut cmd = Command::new(self.compiler);
        cmd.env("SNAPSHOT", &self.snapshot)
            .env("DRIVER", self.dir.join("ld.bfd"))
            .arg("-B")
            .arg(self.dir.join("shim"))
            .args(["-fuse-ld=bfd", "-fPIE", "-pie", "-Wl,--no-fork,--incremental,--stats"]);
        if now {
            cmd.arg("-Wl,-z,now");
        }
        cmd.args(["main.o", "leaf.o", "-L.", "-lservice", "-o", "app"]);
        let saved = self.link(&mut cmd, route, false);
        let input = saved.invocation.inputs.iter().find(|f| f.path.ends_with("libservice.so")).unwrap();
        assert_eq!(input.bytes.as_ref(), provider.image);
        let run = Command::new(self.dir.join("app")).env_clear().env("LD_LIBRARY_PATH", self.dir).output().unwrap();
        assert!(run.status.success(), "{run:?}");
        assert_eq!(run.stdout, format!("value={value}\n").as_bytes());
        saved
    }
}

fn stale(new: &Replay, old: &Replay, reason: &str) {
    let result = validate_invocation(&new.invocation, &old.image);
    assert!(matches!(&result, Err(Error::Contradiction(msg)) if msg.contains(reason)), "{reason}: {result:?}");
}

#[test]
#[ignore = "requires GCC, Clang, glibc, Bald and the link_snapshot example"]
fn hosted_provider_and_client_edits() {
    for compiler in ["gcc", "clang"] {
        let tmp = tempfile::tempdir().unwrap();
        let build = Build::new(tmp.path(), compiler);
        build.main(1, 2);
        build.leaf(20);
        let service = build.provider(1, 1, 10, "startup:");
        let start = build.client(&service, false, "startup:", 32);
        let restart = build.client(&service, false, "null-link:", 32);
        assert_eq!(restart.image, start.image);
        build.leaf(21);
        let leaf = build.client(&service, false, "patch-link:", 33);
        stale(&leaf, &restart, "unrelocated byte");

        // Code in the provider changes. The ABI does not. The executable
        // must still pass even though the result at runtime has changed.
        let changed = build.provider(1, 1, 11, "patch-link:");
        stale(&changed, &service, "unrelocated byte");
        let same = build.client(&changed, false, "startup:", 34);
        assert_eq!(same.image, leaf.image);
        validate_invocation(&same.invocation, &leaf.image).unwrap();

        let version = build.provider(2, 1, 11, "startup:");
        stale(&version, &changed, "version");
        let versioned = build.client(&version, false, "startup:", 34);
        stale(&versioned, &same, "required version");
        let renamed = build.provider(2, 2, 11, "startup:");
        stale(&renamed, &version, "SONAME");
        let replaced = build.client(&renamed, false, "startup:", 34);
        stale(&replaced, &versioned, "DT_NEEDED");

        build.main(1, 3);
        let tls = build.client(&renamed, false, "patch-link:", 35);
        stale(&tls, &replaced, "unrelocated byte");
        build.main(3, 3);
        let grown = build.client(&renamed, false, "startup:", 35);
        stale(&grown, &tls, "PT_TLS");
        let eager = build.client(&renamed, true, "startup:", 35);
        stale(&eager, &grown, "dynamic tag");
        build.leaf(22);
        let last = build.client(&renamed, true, "patch-link:", 36);
        stale(&last, &eager, "unrelocated byte");
        assert_eq!(build.client(&renamed, true, "null-link:", 36).image, last.image);
    }
}
