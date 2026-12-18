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

    #[track_caller]
    fn link(&self, cmd: &mut Command, route: &str, provider: bool, prior: Option<&Replay>) -> Replay {
        let run = cmd.current_dir(self.dir).output().unwrap();
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(run.status.success() && stderr.contains(route), "expected {route} for {cmd:?}: {stderr}");
        let pin = if provider { run.stdout } else { fs::read(self.dir.join("pin")).unwrap() };
        let dir = self.dir.join("frozen");
        let saved = replay(&dir, std::str::from_utf8(&pin).unwrap().trim()).unwrap();
        fs::remove_dir_all(dir).unwrap();
        let invocation = &saved.invocation;
        assert!(invocation.incremental && invocation.shared == provider);
        assert_eq!(saved.image, fs::read(&invocation.output).unwrap());
        let checked = match prior {
            Some(old) => bald_validate::validate_after(old, &saved),
            None => validate_invocation(invocation, &saved.image),
        }
        .unwrap();
        if !provider {
            assert!(checked.dynamic_fields > 0 && checked.frames > 0 && checked.fields > 0);
            assert_eq!(invocation.gcc_plugin.is_some(), self.compiler == "gcc");
        }
        saved
    }

    fn provider(&self, version: u8, abi: u8, value: u8, route: &str) -> Replay {
        self.compile("service.c", &format!("int answer(void){{return {value};}}"));
        self.shared("service", abi, &format!("SERVICE_{version} {{ global: answer; }};"), route)
    }

    fn shared(&self, name: &str, abi: u8, script: &str, route: &str) -> Replay {
        let file = format!("lib{name}.so");
        let soname = format!("{file}.{abi}");
        fs::write(self.dir.join("service.map"), script).unwrap();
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
            &file,
        ]);
        let saved = self.link(&mut cmd, route, true, None);
        let path = self.dir.join(soname);
        if !path.exists() {
            symlink(file, path).unwrap();
        }
        saved
    }

    #[track_caller]
    fn client(&self, provider: &Replay, now: bool, route: &str, value: u8) -> Replay {
        self.with_libraries(&[("service", provider)], now, route, value, None)
    }

    #[track_caller]
    fn with_libraries(
        &self,
        providers: &[(&str, &Replay)],
        now: bool,
        route: &str,
        value: u8,
        prior: Option<&Replay>,
    ) -> Replay {
        let mut cmd = Command::new(self.compiler);
        cmd.env("SNAPSHOT", &self.snapshot)
            .env("DRIVER", self.dir.join("ld.bfd"))
            .arg("-B")
            .arg(self.dir.join("shim"))
            .args(["-fuse-ld=bfd", "-fPIE", "-pie", "-Wl,--no-fork,--incremental,--stats"]);
        if providers.len() > 1 {
            // Exercise the TLS metadata checks after changing image bytes.
            cmd.arg("-Wl,--build-id=0x1234abcd");
        }
        if now {
            cmd.arg("-Wl,-z,now");
        } else if providers.len() == 1 {
            // Ubuntu GCC passes -z now by default. Exercise a real mode switch.
            cmd.arg("-Wl,-z,lazy");
        }
        cmd.args(["main.o", "leaf.o", "-L.", "-o", "app"]);
        for &(name, _) in providers {
            cmd.arg(format!("-l{name}"));
        }
        let saved = self.link(&mut cmd, route, false, prior);
        for &(name, provider) in providers {
            let file = format!("lib{name}.so");
            let input = saved.invocation.inputs.iter().find(|f| f.path.ends_with(&file)).unwrap();
            assert_eq!(input.bytes.as_ref(), provider.image);
        }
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
        let tmp = cache_tempdir();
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
        let eager = build.client(&renamed, true, "startup:", 35);
        stale(&eager, &tls, "dynamic tag");
        build.leaf(22);
        let last = build.client(&renamed, true, "patch-link:", 36);
        stale(&last, &eager, "unrelocated byte");
        assert_eq!(build.client(&renamed, true, "null-link:", 36).image, last.image);
        // Growing the TLS block moves it into the incremental reserve.
        build.main(3, 3);
        let grown = build.with_libraries(&[("service", &renamed)], true, "replace-link:", 36, Some(&last));
        stale(&grown, &last, "PT_TLS");
    }
}

fn tls_provider(build: &Build<'_>, name: &str, count: u8, align: u8, value: u8, route: &str) -> Replay {
    let source = format!("_Thread_local int {name}[{count}] __attribute__((aligned({align}))) = {{{value}}};");
    build.compile("service.c", &source);
    let provider = build.shared(name, 1, &format!("TLS_1 {{ global: {name}; }};"), route);
    let out = bald_validate_elf::parse_pie(&provider.image).unwrap();
    let sym = out.symbols.iter().find(|s| s.name == name.as_bytes()).unwrap();
    assert_eq!((sym.kind, sym.value, sym.size), (6, 0, u64::from(count) * 4));
    let template = out.segments.iter().find(|p| p.kind == 7).unwrap();
    assert_eq!(template.align, u64::from(align));
    provider
}

fn imports_use(app: &Replay, kind: u32) {
    let main = app.invocation.inputs.iter().find(|f| f.path.ends_with("main.o")).unwrap();
    let input = bald_validate_elf::parse(&main.bytes).unwrap();
    let imports: Vec<_> = input.relas.iter().filter(|r| r.kind == kind).map(|r| input.symbols[r.symbol].name).collect();
    assert!(imports.contains(&b"left".as_slice()) && imports.contains(&b"right".as_slice()));
}

fn swap_tls_modules(app: &Replay) {
    // The two providers both define their variable at TLS offset zero.
    // Preserve the slots and the set of imported names but exchange the
    // loader's TPOFF64 symbol indices. Do not execute the mutated image.
    let out = bald_validate_elf::parse_pie(&app.image).unwrap();
    let rela = out.sections.iter().find(|s| s.name == b".rela.dyn").unwrap();
    let rows = rela.data.as_chunks::<24>().0;
    let sites: Vec<_> = rows
        .iter()
        .enumerate()
        .filter(|(_, row)| row[8..12] == 18u32.to_le_bytes())
        .map(|(i, _)| rela.offset as usize + 24 * i + 12)
        .collect();
    let [a, b] = sites[..] else { panic!("expected two TLS writes") };
    let mut bad = app.image.clone();
    bad[a..a + 4].copy_from_slice(&app.image[b..b + 4]);
    bad[b..b + 4].copy_from_slice(&app.image[a..a + 4]);
    let result = validate_invocation(&app.invocation, &bad);
    assert!(matches!(&result,Err(Error::Contradiction(msg)) if msg.contains("expected target")), "{result:?}");
}

#[test]
#[ignore = "requires GCC, Clang, glibc, Bald and the link_snapshot example"]
fn hosted_imported_tls_edits() {
    const GOTTPOFF: u32 = 22;
    const TLSGD: u32 = 19;
    const GOTPC32_TLSDESC: u32 = 34;
    for compiler in ["gcc", "clang"] {
        let tmp = cache_tempdir();
        let build = Build::new(tmp.path(), compiler);
        build.compile(
            "main.c",
            r#"
#include <stdio.h>
extern int leaf(void);
extern _Thread_local int left[], right[];
_Thread_local volatile int local = 3;
int main(void) {
    printf("value=%d\n", leaf() + local + 2 * left[0] + right[0]);
}
"#,
        );
        build.leaf(20);
        let right = tls_provider(&build, "right", 1, 4, 5, "startup:");
        let client = |left, route, expected| {
            build.with_libraries(&[("left", left), ("right", &right)], false, route, expected, None)
        };
        let first = tls_provider(&build, "left", 1, 4, 7, "startup:");
        let start = client(&first, "startup:", 42);
        imports_use(&start, GOTTPOFF);
        swap_tls_modules(&start);
        let edited = tls_provider(&build, "left", 1, 4, 9, "patch-link:");
        stale(&edited, &first, "unrelocated byte");
        let next = client(&edited, "startup:", 46);
        assert_eq!(start.image, next.image);
        let sized = tls_provider(&build, "left", 3, 4, 9, "startup:");
        stale(&sized, &edited, "PT_TLS");
        let grown = client(&sized, "startup:", 46);
        validate_invocation(&grown.invocation, &next.image).unwrap();
        let aligned = tls_provider(&build, "left", 3, 64, 9, "startup:");
        stale(&aligned, &sized, "PT_TLS");
        let large = client(&aligned, "startup:", 46);
        validate_invocation(&large.invocation, &grown.image).unwrap();
        build.leaf(21);
        let changed = client(&aligned, "patch-link:", 47);
        stale(&changed, &large, "unrelocated byte");
        let reordered = build.with_libraries(&[("right", &right), ("left", &aligned)], false, "startup:", 47, None);
        stale(&reordered, &changed, "DT_NEEDED");
        swap_tls_modules(&reordered);
        // Change just how the client addresses the same two modules.
        // Confirm the compiler emitted each requested model.
        let mut previous = reordered;
        let models = if compiler == "gcc" { &[TLSGD, GOTPC32_TLSDESC][..] } else { &[TLSGD][..] };
        for &kind in models {
            let mut cc = Command::new(compiler);
            cc.current_dir(tmp.path()).args(["-O2", "-fPIC", "-c", "main.c"]);
            if kind == GOTPC32_TLSDESC {
                cc.arg("-mtls-dialect=gnu2");
            }
            assert!(cc.status().unwrap().success());
            let app = build.with_libraries(&[("right", &right), ("left", &aligned)], false, "startup:", 47, None);
            imports_use(&app, kind);
            let result = validate_invocation(&app.invocation, &previous.image);
            assert!(matches!(result, Err(Error::Contradiction(_))), "{result:?}");
            swap_tls_modules(&app);
            previous = app;
        }
    }
}

/// A temporary directory marked as a cache (`CACHEDIR.TAG`), as Cargo marks
/// `target/`. Links that run without HOME keep their default relink cache
/// beside the output only there, and incremental edits need it.
fn cache_tempdir() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("CACHEDIR.TAG"), "Signature: 8a477f597d28d172789f06886806bc55\n").unwrap();
    dir
}
