//! What an edit takes away or uses for the first time, which a relink must
//! show as a full link does: each step is compared with one.
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_elf::elf_harness::driver;
use std::path::Path;
use std::process::{Command, Output};

const MAIN: &str = "#include <stdio.h>\nint f(int); int g(void);\n\
    int main(void) { printf(\"%d %d\\n\", f(3), g()); return 0; }";
/// Link `files`, apply each of `edits` in turn, and compare what `look`
/// tells of the relinked image and of one linked from nothing.
#[track_caller]
fn compare<T: PartialEq + std::fmt::Debug>(
    (compile, link): (&[&str], &[&str]),
    files: &[(&str, &str)],
    edits: &[(&str, &str)],
    look: impl Fn(&Path, &Output) -> T,
) {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let inputs: Vec<_> = files.iter().map(|(name, source)| t.obj(name, source, compile)).collect();
    for step in 0..=edits.len() {
        if let Some((name, source)) = step.checked_sub(1).map(|edit| edits[edit]) {
            t.obj(name, source, compile);
        }
        let [relinked, fresh] = ["out", "fresh"].map(|image| {
            let output = driver(&t, "cc")
                .args(["-Wl,--incremental,--no-fork"])
                .args(link)
                .args(&inputs)
                .arg("-o")
                .arg(t.path(image))
                .env("BALD_CACHE", if image == "out" { t.path("cache") } else { "0".into() })
                .env("BALD_INTERNAL_REPLACE_SPACING", "0")
                .output()
                .unwrap();
            (output.status.success(), look(&t.path(image), &output))
        });
        assert_eq!(relinked, fresh, "step {step}");
    }
}

fn told(command: &str, args: &[&str], image: &Path) -> String {
    let output = Command::new(command).args(args).arg(image).env("LC_ALL", "C").output().unwrap();
    String::from_utf8_lossy(&output.stdout).into_owned()
}

#[test]
fn the_last_text_relocation_takes_its_tags() {
    let reads = "extern const int shared; const int *const k __attribute__((section(\".rodata.k\"))) = &shared;\
        int g(void) { return *k; }";
    let main = format!("{MAIN}\nconst int shared = 4;");
    let link = ["-pie", "-Wl,-z,notext"];
    compare(
        (&["-O1", "-fno-pie", "-mcmodel=large"], &link),
        &[("main.c", &main), ("f.c", "int f(int x) { return x; }"), ("g.c", reads)],
        &[("g.c", "int g(void) { return 9; }"), ("g.c", reads)],
        |image, _| told("readelf", &["-dW"], image).contains("TEXTREL"),
    );
    compare(
        (&["-O1", "-fPIE"], &link),
        &[
            ("main.c", MAIN),
            ("f.c", "int f(int x) { return x; }"),
            ("g.c", "__asm__(\".section .rodata\\n.quad g\\n.previous\"); int g(void) { return 9; }"),
        ],
        &[("g.c", "int g(void) { return 9; }")],
        |image, _| told("readelf", &["-dW"], image).contains("TEXTREL"),
    );
}

#[test]
fn a_symbol_of_an_empty_section_goes_with_its_definition() {
    let empty = "__asm__(\".section .hollow,\\\"aw\\\"\\n.globl hollow\\nhollow:\\n.previous\"); \
        extern int hollow[]; int *p = hollow; int g(void) { return p != 0; }";
    for mode in ["-no-pie", "-pie"] {
        let compile = if mode == "-pie" { "-fPIE" } else { "-fno-pie" };
        compare(
            (&["-O1", compile], &[mode]),
            &[("main.c", MAIN), ("f.c", "int f(int x) { return x; }"), ("g.c", "int g(void) { return 9; }")],
            &[("g.c", empty), ("g.c", "int g(void) { return 9; }")],
            |image, _| told("nm", &[], image).lines().filter(|line| line.ends_with(" hollow")).count(),
        );
    }
}

#[test]
fn an_ordinary_use_of_a_thread_local_is_reported() {
    let provider = "__thread int v = 7; int g(void) { return v; }";
    compare(
        (&["-O1"], &[]),
        &[("main.c", MAIN), ("f.c", "int f(int x) { return x; }"), ("g.c", provider)],
        &[("f.c", "extern int v; int f(int x) { return x + v; }"), ("f.c", "int f(int x) { return x + 1; }")],
        |_, output| String::from_utf8_lossy(&output.stderr).contains("mismatches non-TLS"),
    );
}
