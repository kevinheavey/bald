//! Repeated links with LTO inputs do what a fresh link does.
use crate::lld_link_discard_and_export_all::compile;
use crate::lld_link_fixture::{Fixture, Image, Linker};
use std::path::PathBuf;
use std::process::Output;

fn object(f: &Fixture, name: &str, source: &str, flags: &[&str]) -> PathBuf {
    compile(f, name, source, "x86_64-pc-windows-msvc", &[&["-fno-builtin"], flags].concat())
}

/// A cached Bald link, which patches whenever it proves that it may.
fn relink(f: &Fixture, inputs: &[&PathBuf], flags: &[&str]) -> (Output, String) {
    let output = f
        .command(Linker::Bald)
        .args(["/debug", "/incremental", "/nodefaultlib", "/entry:start", "/subsystem:console", "--stats"])
        .arg(format!("/out:{}", f.path("out.exe").display()))
        .args(flags)
        .args(inputs)
        .env("BALD_CACHE", f.path("cache"))
        .env("BALD_INTERNAL_REPLACE_SPACING", "0")
        .current_dir(f.path(""))
        .output()
        .unwrap();
    let log = String::from_utf8_lossy(&output.stderr).into_owned() + &String::from_utf8_lossy(&output.stdout);
    (output, log)
}

/// Code generation may inline a weak definition and drop it. A native object
/// that then defines the name replaces it everywhere: no patch can do that.
/// A name that no bitcode defines is still patched in.
#[test]
fn a_new_strong_definition_replaces_an_inlined_weak_one() {
    let Some(f) = Fixture::with_tools(&[]) else { return };
    let bitcode = "int nat(void); __attribute__((weak)) int wk(int x) { return x + 0x1234567; }
        int start(void) { return wk(nat()); }\n";
    for lto in ["-flto", "-flto=thin"] {
        let _ = std::fs::remove_dir_all(f.path("cache"));
        let _ = std::fs::remove_file(f.path("cache"));
        let _ = std::fs::remove_file(f.path("out.exe"));
        let main = object(&f, "main", bitcode, &[lto]);
        for (step, extra) in
            ["", "int other(int x) { return x + 5; }", "int wk(int x) { return x + 7; }"].into_iter().enumerate()
        {
            let native = object(&f, "native", &format!("int nat(void) {{ return 1; }} {extra}\n"), &[]);
            let (output, log) = relink(&f, &[&main, &native], &[]);
            assert!(output.status.success(), "{lto} {step}: {log}");
            assert_eq!(log.contains("patch-link:"), step == 1, "{lto} {step}: {log}");
            let code = Image::read(&f.path("out.exe")).section(b".text").to_vec();
            let inlined = code.windows(4).any(|bytes| bytes == 0x1234567u32.to_le_bytes());
            assert_eq!(inlined, step < 2, "{lto} {step}: the weak definition's code");
        }
    }
}

/// A link that writes only LTO's files writes them every time, and leaves
/// the image an ordinary link made at the same output alone.
#[test]
fn emission_only_links_are_never_up_to_date() {
    let Some(f) = Fixture::with_tools(&[]) else { return };
    let main = object(&f, "main", "int start(void) { return 1; }\n", &["-flto=thin"]);
    let image = f.path("out.exe");
    let emitted = || {
        std::fs::read_dir(f.path(""))
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|path| {
                let name = path.file_name().unwrap().to_string_lossy();
                name.contains(".thinlto.bc") || name.contains(".lto.")
            })
            .collect::<Vec<_>>()
    };
    for flag in ["/lldemit:asm", "/thinlto-index-only"] {
        let (output, log) = relink(&f, &[&main], &[]);
        assert!(output.status.success(), "{log}");
        emitted().iter().filter(|path| path.is_file()).for_each(|path| std::fs::remove_file(path).unwrap());
        let modified = std::fs::metadata(&image).unwrap().modified().unwrap();
        for attempt in 0..3 {
            let (output, log) = relink(&f, &[&main], &[flag]);
            assert!(output.status.success(), "{log}");
            let files = emitted();
            assert!(!files.is_empty(), "{flag} {attempt}: nothing was written: {log}");
            files.iter().for_each(|path| std::fs::remove_file(path).unwrap());
            assert_eq!(std::fs::metadata(&image).unwrap().modified().unwrap(), modified, "{flag} {attempt}");
        }
    }
}

/// LLVM caches a module whose profile it then rejects: with the cache Bald
/// keeps by itself, a repeated link must fail as the first did.
#[test]
fn a_rejected_profile_is_rejected_again() {
    let Some(f) = Fixture::with_tools(&[]) else { return };
    let main = object(&f, "main", "int g(int); int start(void) { return g(3); }\n", &["-flto=thin"]);
    let other = object(&f, "other", "int g(int x) { return x + 4; }\n", &["-flto=thin"]);
    std::fs::write(f.path("bad.prof"), "junkjunkjunk\n").unwrap();
    for attempt in 0..3 {
        let (output, log) = relink(&f, &[&main, &other], &["/lto-cs-profile-file:bad.prof"]);
        assert!(!output.status.success(), "{attempt}: {log}");
        assert!(log.contains("profile"), "{attempt}: {log}");
    }
    let (output, log) = relink(&f, &[&main, &other], &[]);
    assert!(output.status.success(), "{log}");
}
