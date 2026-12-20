use crate::support::clang_tools;
use crate::support::section_names;
use bald_test_support_base::bald_as;
use bald_test_support_lld::{Flavor, reference_lld_path};
use bald_test_support_pe::pe::{P, readobj, reference_mingw_ld};
use std::path::Path;
use std::process::Command;

fn bald_ld_lld(t: &P) -> Command {
    let link = bald_as(t.dir.path(), "ld.lld");
    let mut command = Command::new(link);
    command.env("BALD_CACHE", "0").current_dir(t.dir.path());
    command
}

fn reference(t: &P) -> Command {
    let mut command = Command::new(reference_lld_path(Flavor::LdLld));
    command.current_dir(t.dir.path());
    command
}

fn run(command: &mut Command) {
    let output = command.output().unwrap();
    assert!(
        output.status.success(),
        "{command:?}: {}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

fn compile(t: &P, name: &str, source: &str, extra: &[&str]) {
    std::fs::write(t.path(&format!("{name}.c")), source).unwrap();
    run(Command::new("clang")
        .current_dir(t.dir.path())
        .args(["--target=x86_64-w64-mingw32", "-c", &format!("{name}.c"), "-o", &format!("{name}.o")])
        .args(extra));
}

fn export_names(image: &Path) -> Vec<String> {
    readobj(&["--coff-exports"], image)
        .lines()
        .filter_map(|line| line.trim().strip_prefix("Name: "))
        .map(str::to_string)
        .collect()
}

/// Same on i686 (`-m i386pe`) and with any pattern, even a literal name.
#[test]
fn undefined_glob_extracts_archive_members_in_mingw_mode() {
    let Some(t) = clang_tools(&["llvm-ar"]).then(P::new) else { return };
    compile(&t, "main", "int user(void) { return 0; }\n", &[]);
    compile(&t, "plugin", "int plugin_init_one(void) { return 1; }\n", &[]);
    run(Command::new("llvm-ar").current_dir(t.dir.path()).args(["rcs", "libplugins.a", "plugin.o"]));
    let link = |mut command: Command, out: &str| {
        run(command.args([
            "-m",
            "i386pep",
            "--dll",
            "--entry=",
            "-o",
            out,
            "main.o",
            "libplugins.a",
            "--undefined-glob=plugin_init_*",
        ]));
        export_names(&t.path(out))
    };
    let expected = link(reference(&t), "ref.dll");
    assert!(expected.iter().any(|name| name == "plugin_init_one"), "LLD 23 extracts the member: {expected:?}");
    let ours = link(bald_ld_lld(&t), "bald.dll");
    assert_eq!(ours, expected, "--undefined-glob extracted nothing in MinGW mode");
}

/// LLD 23's MinGW driver appends every `--Xlink=` argument after the lld-link
/// options it translates (including its implicit `-debug:dwarf`), so an
/// `--Xlink` option overrides them wherever it appears on the command line.
#[test]
fn xlink_options_come_after_translated_mingw_options() {
    let Some(t) = clang_tools(&[]).then(P::new) else { return };
    compile(&t, "dbg", "int f(int x) { return x + 1; }\nint g(int y) { return f(y) * 2; }\n", &["-g"]);
    let link = |mut command: Command, out: &str, options: &[&str]| {
        run(command.args(["-m", "i386pep", "--dll", "--entry=", "-o", out, "dbg.o"]).args(options));
        let debug = section_names(&t.path(out)).iter().filter(|name| name.starts_with(".debug_")).count();
        let heva = readobj(&["--file-headers"], &t.path(out)).contains("HIGH_ENTROPY_VA");
        (debug, heva)
    };
    for options in [
        &["--Xlink=-debug:none"][..],
        &["-S", "--Xlink=-debug:dwarf"],
        &["--Xlink=-highentropyva:no", "--high-entropy-va"],
    ] {
        let expected = link(reference(&t), "ref.dll", options);
        let ours = link(bald_ld_lld(&t), "bald.dll", options);
        assert_eq!(ours, expected, "{options:?}: (debug sections, HIGH_ENTROPY_VA) differ from LLD 23");
    }
}

/// GNU ld exports what each `.def` file of the link lists; LLD's MinGW driver
/// keeps only the last `.def` file's exports.
#[test]
fn every_def_file_exports_in_gnu_ld_and_only_the_last_in_lld() {
    bald_test_support_host_tools::skip_unless!(clang_tools(&[]));
    let Some(gnu) = reference_mingw_ld() else {
        eprintln!("skipping: no MinGW GNU ld");
        return;
    };
    let t = P::new();
    compile(&t, "exports", "void entry(void) {}\nvoid f(void) {}\nvoid g(void) {}\n", &[]);
    std::fs::write(t.path("a.def"), "LIBRARY first.dll\nEXPORTS\nf\n").unwrap();
    std::fs::write(t.path("b.def"), "LIBRARY second.dll\nEXPORTS\ng\n").unwrap();
    let lld = [reference_lld_path(Flavor::LdLld), bald_as(t.dir.path(), "ld.lld")];
    let gnu = [gnu, bald_as(t.dir.path(), "x86_64-w64-mingw32-ld")];
    for (linkers, expected) in [(gnu, &["f", "g"][..]), (lld, &["g"])] {
        for linker in linkers {
            run(Command::new(&linker).env("BALD_CACHE", "0").current_dir(t.dir.path()).args([
                "-m",
                "i386pep",
                "--dll",
                "-e",
                "entry",
                "exports.o",
                "a.def",
                "b.def",
                "-o",
                "out.dll",
            ]));
            let mut names = export_names(&t.path("out.dll"));
            names.sort();
            assert_eq!(names, expected, "{}", linker.display());
        }
    }
}

/// Only the winning COFF operands are validated, including those assembled
/// from multiple MinGW options and the ones read from a forwarded file.
#[test]
fn xlink_replacements_reach_the_pe_header() {
    let Some(t) = clang_tools(&[]).then(P::new) else { return };
    compile(&t, "main", "int start(void) { return 0; }\n", &[]);
    std::fs::write(t.path("opts.rsp"), "/base:bad -?BASE:0x150000000 /subsystem:windows,5.3 /filealign:1024").unwrap();
    let link = |mut command: Command, out: &str, options: &[&str]| {
        run(command.args(["-m", "i386pep", "-e", "start", "-o", out, "main.o"]).args(options));
        let bytes = std::fs::read(t.path(out)).unwrap();
        let pe = u32::from_le_bytes(bytes[0x3c..0x40].try_into().unwrap()) as usize;
        let header = &bytes[pe + 24..];
        let word = |at| u16::from_le_bytes(header[at..at + 2].try_into().unwrap());
        let base = u64::from_le_bytes(header[24..32].try_into().unwrap());
        let file_alignment = u32::from_le_bytes(header[36..40].try_into().unwrap());
        (base, file_alignment, (word(40), word(42)), (word(48), word(50)), word(68))
    };
    for (options, expected) in [
        (
            &["--Xlink=@opts.rsp", "--subsystem=bad", "--image-base=bad", "--file-alignment=bad"][..],
            (0x150000000, 1024, (5, 3), (5, 3), 2),
        ),
        (
            &["--subsystem=bad:7.2", "--subsystem=console", "--minor-os-version=bad", "--Xlink=/osversion:6.1"],
            (0x140000000, 512, (6, 1), (7, 2), 3),
        ),
    ] {
        assert_eq!(link(reference(&t), "ref.exe", options), expected, "LLD {options:?}");
        assert_eq!(link(bald_ld_lld(&t), "bald.exe", options), expected, "Bald {options:?}");
    }
}

/// A disabled output neither validates its settings nor leaves a stale file.
/// Each command runs in a fresh directory so an earlier link cannot hide a missing output.
#[test]
fn xlink_checks_map_and_pdb_options_only_for_outputs_it_writes() {
    let Some(t) = clang_tools(&[]).then(P::new) else { return };
    compile(&t, "main", "int start(void) { return 0; }\n", &[]);
    let cases: &[(&[&str], &[&str])] = &[
        (&["--Xlink=/pdb:chosen.pdb"], &["app.exe"]),
        (&["--Xlink=-?debug:none", "--Xlink=/pdbpagesize:bad", "--pdb=chosen.pdb"], &["app.exe"]),
        (&["--Xlink=/debug", "--Xlink=/pdbpagesize:bad"], &[]),
        (&["--pdb=chosen.pdb", "--Xlink=/pdbpagesize:bad", "--Xlink=/pdbpagesize:4096"], &["app.exe", "chosen.pdb"]),
        (&["--Xlink=/mapinfo:", "--Xlink=/mapinfo:exports", "--Xlink=/map:chosen.map"], &[]),
        (&["--Xlink=/mapinfo:", "--Xlink=/map:chosen.map", "--Xlink=/map:"], &["app.exe"]),
        (&["--Xlink=/mapinfo:exports", "--Xlink=/map:chosen.map"], &["app.exe", "chosen.map"]),
    ];
    for (index, &(flags, expected)) in cases.iter().enumerate() {
        for (name, mut command) in [("lld", reference(&t)), ("bald", bald_ld_lld(&t))] {
            let work = t.path(&format!("{name}-{index}"));
            std::fs::create_dir(&work).unwrap();
            let output = command
                .current_dir(&work)
                .args(["-m", "i386pep", "-e", "start", "-o", "app.exe"])
                .arg(t.path("main.o"))
                .args(flags)
                .output()
                .unwrap();
            let status = if expected.is_empty() { 1 } else { 0 };
            assert_eq!(output.status.code(), Some(status), "{command:?}: {}", String::from_utf8_lossy(&output.stderr));
            let files: Vec<_> = ["app.exe", "app.pdb", "app.map", "chosen.pdb", "chosen.map"]
                .into_iter()
                .filter(|file| work.join(file).is_file())
                .collect();
            assert_eq!(files, expected, "{command:?}");
        }
    }
}
