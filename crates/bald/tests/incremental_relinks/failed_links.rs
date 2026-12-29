//! Failed links of builds that delete their output before each link, as rustc
//! does. Bald puts the last output back, to patch it, and a link that then
//! fails must not leave it there: it would pass for the failed build's. PE has
//! tests of its own (`pe::fast_relink`), and so have the builds of
//! `incremental_elf::deleted_outputs`, which keep their copy in another way.
#![cfg(target_os = "linux")]
use bald_test_support_base::{bald_as, tool_runs};
use std::path::PathBuf;
use std::process::{Command, Output};

const ELF: &str = "x86_64-linux-gnu";
const MACH_O: &str = "arm64-apple-macos11";
const WASM: &str = "wasm32-unknown-unknown";
/// Linker, target and flags. GNU ld removes its output when it fails; the
/// others leave one that was there.
const LINKS: [(&str, &str, &[&str]); 6] = [
    ("ld.bfd", ELF, &["-e", "start"]),
    ("ld.lld", ELF, &["-e", "start"]),
    ("ld.lld", ELF, &["-e", "start", "--gc-sections", "--build-id"]),
    ("ld.lld", ELF, &["-shared", "-z", "defs", "--build-id"]),
    (
        "ld64.lld",
        MACH_O,
        &["-arch", "arm64", "-platform_version", "macos", "11", "11", "-dylib", "-undefined", "error"],
    ),
    ("wasm-ld", WASM, &["--no-entry", "--export=start", "--export=value"]),
];

struct Build {
    dir: tempfile::TempDir,
    link: (&'static str, &'static str, &'static [&'static str]),
}

impl Build {
    /// Linked, then deleted and patched, so that Bald keeps a copy.
    fn new(link: (&'static str, &'static str, &'static [&'static str])) -> Option<Self> {
        let build = Self { dir: tempfile::tempdir().unwrap(), link };
        std::fs::create_dir_all(build.path("rustcAbC123")).unwrap();
        std::fs::create_dir_all(build.path("deps")).unwrap();
        let main = "int value(void); extern const int pad[]; const int pad[4000] = {1};
                    int start(void) { return value() + pad[3]; }";
        if !build.compile("main", main) {
            eprintln!("skipping: clang cannot compile for {}", link.1);
            return None;
        }
        build.good(1);
        build.delete();
        build.good(2);
        build.patch();
        Some(build)
    }
    fn path(&self, name: &str) -> PathBuf {
        self.dir.path().join(name)
    }
    fn compile(&self, name: &str, source: &str) -> bool {
        std::fs::write(self.path("unit.c"), source).unwrap();
        let object = self.path(&format!("rustcAbC123/{name}.rcgu.o"));
        let compiler = Command::new("clang")
            .args(["-target", self.link.1, "-c", "-O1", "-fPIC", "-fvisibility=hidden", "-ffunction-sections"])
            .arg(self.path("unit.c"))
            .arg("-o")
            .arg(object)
            .output();
        compiler.is_ok_and(|out| out.status.success())
    }
    fn command(&self, body: &str) -> Command {
        assert!(self.compile("value", &format!("int nowhere(void); int value(void) {{ {body} }}")));
        let mut command = Command::new(bald_as(self.dir.path(), self.link.0));
        command
            .args(self.link.2)
            .args(["--incremental", "--no-fork", "--stats", "rustcAbC123/main.rcgu.o", "rustcAbC123/value.rcgu.o"])
            .args(["-o", "deps/out"])
            .current_dir(self.dir.path())
            .env("BALD_CACHE", self.path("cache"))
            .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL");
        command
    }
    #[track_caller]
    fn good(&self, value: i32) -> bool {
        let out = self.command(&format!("return {value};")).output().unwrap();
        assert!(out.status.success(), "{:?}: {}", self.link, log(&out));
        assert!(self.left().is_some());
        ["patch-link: ", "replace-link: "].iter().any(|kind| log(&out).contains(kind))
    }
    #[track_caller]
    fn fails(&self, flags: &[&str]) {
        let out = self.command("return nowhere();").args(flags).output().unwrap();
        assert!(!out.status.success() && log(&out).contains("nowhere"), "{:?}: {}", self.link, log(&out));
    }
    #[track_caller]
    fn patch(&self) {
        for value in [3, 4] {
            self.delete();
            let patched = self.good(value);
            assert!(patched || value == 3, "{:?}: not patched", self.link);
        }
    }
    fn delete(&self) {
        std::fs::remove_file(self.path("deps/out")).unwrap();
    }
    fn left(&self) -> Option<Vec<u8>> {
        std::fs::read(self.path("deps/out")).ok()
    }
}

fn log(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

#[test]
fn a_failed_link_leaves_no_output_that_the_build_deleted() {
    for link in LINKS {
        let Some(build) = Build::new(link) else { continue };
        // The kept copy is as it was, so the next good link is patched. (A
        // Mach-O link had begun to write there.)
        for again in 0..2 {
            build.delete();
            for _ in 0..=again {
                build.fails(&[]);
                assert_eq!(build.left(), None, "{link:?}");
            }
            assert!(build.good(5 + again) || link.1 == MACH_O, "{link:?}: the copy was lost");
            build.patch();
        }
        // Cargo links the output to another name, and the build before stays.
        std::fs::hard_link(build.path("deps/out"), build.path("out")).unwrap();
        let before = build.left();
        build.delete();
        build.fails(&[]);
        assert_eq!((build.left(), std::fs::read(build.path("out")).ok()), (None, before), "{link:?}");
        build.good(7);
        // Another command line: the copy only gives its pages.
        build.patch();
        build.delete();
        build.fails(&["--no-gc-sections"][..usize::from(link.1 == ELF)]);
        assert_eq!(build.left(), None, "{link:?}");
        build.good(8);
        // An output that was there is no such output.
        build.patch();
        let before = build.left();
        build.fails(&[]);
        let left = build.left();
        // A Mach-O link has begun to write by then: to the old file, if it can
        // prove that unused at that moment, and else to a new one.
        if link.1 != MACH_O || left.is_some() {
            assert_eq!(left, before.filter(|_| link.0 != "ld.bfd"), "{link:?}: nothing was deleted");
        }
    }
}

/// What `--noinhibit-exec` makes in spite of errors stays: it is this link's.
#[test]
fn an_output_kept_in_spite_of_errors_stays() {
    for link in LINKS.into_iter().filter(|link| link.0 == "ld.bfd") {
        let Some(build) = Build::new(link) else { return };
        for flags in [&["--noinhibit-exec"][..], &["--noinhibit-exec", "--fatal-warnings"]] {
            let old = build.left();
            build.delete();
            let out = build.command("return nowhere();").args(flags).output().unwrap();
            let left = build.left();
            assert!(left.is_some() && left != old, "{flags:?}: {}", log(&out));
            build.good(9);
        }
    }
}

/// Nor does an interrupt leave one, at whichever rename: an output is only
/// there once it is the finished link's.
#[test]
fn an_interrupted_link_leaves_no_output_that_the_build_deleted() {
    bald_test_support_host_tools::skip_unless!(tool_runs("strace"));
    for (index, link) in LINKS.into_iter().enumerate() {
        let Some(build) = Build::new(link) else { continue };
        let signal = ["SIGTERM", "SIGINT"][index % 2];
        build.delete();
        build.good(6);
        let finished = build.left();
        for at in 1.. {
            assert!(at < 30, "{link:?}: does not end");
            build.patch();
            let old = build.left();
            build.delete();
            let link_command = build.command("return 6;");
            let out = Command::new("strace")
                .args(["-f", "-qq", "-o", "trace", "-e", "trace=rename,renameat2"])
                .args(["-e", &format!("inject=rename,renameat2:signal={signal}:when={at}"), "--"])
                .arg(link_command.get_program())
                .args(link_command.get_args())
                .current_dir(build.dir.path())
                .env("BALD_CACHE", build.path("cache"))
                .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL")
                .output()
                .unwrap();
            let trace = std::fs::read_to_string(build.path("trace")).unwrap_or_default();
            if trace.is_empty() {
                eprintln!("skipping: strace cannot trace here: {}", log(&out));
                return;
            }
            let left = build.left();
            assert!(left.is_none() || left.as_ref().map(Vec::len) == finished.as_ref().map(Vec::len), "{link:?}");
            if out.status.success() {
                assert!(left.is_some() && trace.contains("\"deps/out\""), "{link:?}: {trace}");
                break;
            }
            assert!(left.is_none() || left != old, "{link:?}, rename {at}: {trace}");
            let working = std::fs::read_dir(build.path("deps")).unwrap().map(|entry| entry.unwrap().file_name());
            let working: Vec<_> = working.filter(|name| name != "out").collect();
            assert!(working.is_empty(), "{link:?}, rename {at}: {working:?}");
            if left.is_none() {
                build.good(6);
            }
        }
    }
}
