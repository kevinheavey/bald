#![cfg(unix)]
//! Whatever changes the output of a link without a cache changes that of a
//! relink: every row changes an option, an environment variable or the
//! contents of a file the command names, and the link with a cache must then
//! write and say what one without writes and says, and do so again after the
//! change is undone. A row without an effect fails, so each stays a question
//! about the cache's keys.

use bald_env::Var;
use bald_test_support_base::bald_executable;
use bald_test_support_base::elf_tools::available;
use bald_test_support_drivers::scratch_dir;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_incremental::{checked, read_output};
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::Command;

enum Change {
    /// More arguments; `@` stands for the directory of the inputs.
    Args(&'static [&'static str]),
    /// A variable, unset (or as `Case::env` has it) otherwise.
    Env(Var, &'static str),
    /// Other contents of one of `Case::files`.
    File(&'static str, &'static str),
    /// One of `Case::files` deleted, which a link only warns of.
    Gone(&'static str),
}
use Change::{Args, Env, File, Gone};

struct Case {
    flavor: &'static str,
    args: &'static [&'static str],
    env: &'static [(Var, &'static str)],
    files: &'static [(&'static str, &'static str)],
    changes: &'static [Change],
}

const CASES: &[Case] = &[
    Case {
        flavor: "ld.bfd",
        args: &[
            "@/elf.o",
            "@/dep.o",
            "-shared",
            "-oout",
            "--version-script=@/versions",
            "--dynamic-list=@/dynamic",
            "--section-ordering-file=@/order",
            "--retain-symbols-file=@/retained",
            "@@/response",
        ],
        env: &[],
        files: &[
            ("versions", "{ global: *; };"),
            ("dynamic", "{ shown; };"),
            ("order", ".text : { *(.text.a) *(.text.b) }"),
            ("retained", "shown\nother\n"),
            ("response", "-soname one"),
        ],
        changes: &[
            Env(Var::LdRunPath, "/run/path"),
            Env(Var::LdEmulation, "elf_i386"),
            Args(&["--build-id=sha1"]),
            Args(&["-znow"]),
            Args(&["--hash-style=sysv"]),
            Args(&["-Map=map"]),
            File("versions", "{ global: shown; local: *; };"),
            File("dynamic", "{ dep; };"),
            File("order", ".text : { *(.text.b) *(.text.a) }"),
            File("retained", "shown\n"),
            File("response", "-soname two"),
        ],
    },
    Case {
        flavor: "ld.bfd",
        args: &["@/elf.o", "@/dep.o", "-oout", "-T@/script"],
        env: &[],
        files: &[("script", "SECTIONS { . = 0x400000; .text : { *(.text*) } }")],
        changes: &[Env(Var::Incremental, "1"), File("script", "SECTIONS { . = 0x600000; .text : { *(.text*) } }")],
    },
    // A library needs another, which only the variable finds.
    Case {
        flavor: "ld.bfd",
        args: &["@/user.o", "@/libroot.so", "-oout"],
        env: &[],
        files: &[],
        changes: &[Env(Var::LdLibraryPath, "@/one")],
    },
    Case {
        flavor: "ld.lld",
        args: &[
            "@/elf.o",
            "@/dep.o",
            "-shared",
            "-oout",
            "--symbol-ordering-file=@/order",
            "--version-script=@/versions",
        ],
        env: &[],
        files: &[("order", "aa\nbb\n"), ("versions", "{ global: *; };")],
        changes: &[
            Env(Var::LldReproduce, "reproduced.tar"),
            Args(&["--reproduce=named.tar"]),
            Args(&["--hash-style=sysv"]),
            File("order", "bb\naa\n"),
            File("versions", "{ global: shown; local: *; };"),
        ],
    },
    Case {
        flavor: "ld64.lld",
        args: &[
            "-arch",
            "arm64",
            "-platform_version",
            "macos",
            "14.0",
            "14.0",
            "-o",
            "out",
            "@/mac.o",
            "@/outer.tbd",
            "-L@/one",
            "-lnamed",
            "-exported_symbols_list",
            "@/exported",
            "-order_file",
            "@/order",
            "-sectcreate",
            "__DATA",
            "__extra",
            "@/contents",
        ],
        env: &[],
        files: &[("exported", "_main\n"), ("order", "_shown\n_other\n"), ("contents", "one!")],
        changes: &[
            Env(Var::ZeroArDate, "0"),
            Env(Var::RcTraceDylibSearching, "1"),
            Args(&["-application_extension"]),
            Args(&["-flat_namespace"]),
            Args(&["-dead_strip"]),
            Args(&["-map", "map"]),
            File("exported", "_main\n_shown\n"),
            File("order", "_other\n_shown\n"),
            File("contents", "two!"),
        ],
    },
    Case {
        flavor: "lld-link",
        args: &[
            "@/pe.obj",
            "/entry:entry",
            "/subsystem:console",
            "/defaultlib:extra.lib",
            "/out:out.exe",
            "/debug",
            "/pdb:out.pdb",
            "/pdbaltpath:out.pdb",
            "/def:@/exports.def",
            "/manifest:embed",
            "/manifestinput:@/manifest",
            "/natvis:@/views.natvis",
            "/pdbstream:extra=@/stream",
        ],
        env: &[(Var::Lib, "@/one")],
        files: &[
            ("exports.def", "EXPORTS\n shown\n"),
            ("manifest", MANIFEST_ONE),
            ("views.natvis", "<AutoVisualizer>1</AutoVisualizer>"),
            ("stream", "one"),
            ("order", "shown\nother\n"),
        ],
        changes: &[
            Env(Var::Link, "/base:0x150000000"),
            Env(Var::UnderscoreLink, "/base:0x160000000"),
            Env(Var::Lib, "@/two"),
            Env(Var::SourceDateEpoch, "7"),
            Args(&["/map:map"]),
            Args(&["/brepro"]),
            Args(&["/order:@@/order"]),
            File("exports.def", "EXPORTS\n shown\n other\n"),
            File("manifest", MANIFEST_TWO),
            File("views.natvis", "<AutoVisualizer>2</AutoVisualizer>"),
            Gone("views.natvis"),
            File("stream", "two"),
            Gone("stream"),
        ],
    },
    Case {
        flavor: "lld-link",
        args: &[
            "@/pe.obj",
            "@/one/extra.lib",
            "/entry:entry",
            "/subsystem:console",
            "/out:out.exe",
            "/opt:noref",
            "/order:@@/order",
        ],
        env: &[],
        files: &[("order", "shown\nother\n")],
        changes: &[File("order", "other\nshown\n")],
    },
    Case {
        flavor: "wasm-ld",
        args: &["@/wasm.o", "-oout", "--allow-undefined-file=@/undefined", "--export=shown"],
        env: &[],
        files: &[("undefined", "host\n")],
        changes: &[
            Args(&["--export=table"]),
            Args(&["--export-if-defined=table"]),
            Args(&["-Map=map"]),
            File("undefined", "guest\n"),
        ],
    },
];

const MANIFEST_ONE: &str = r#"<assembly xmlns="urn:schemas-microsoft-com:asm.v1" manifestVersion="1.0"><description>one</description></assembly>"#;
const MANIFEST_TWO: &str = r#"<assembly xmlns="urn:schemas-microsoft-com:asm.v1" manifestVersion="1.0"><description>two</description></assembly>"#;

const ELF: &str = "extern int dep(void);
int other(void) { return 2; }
int shown(void) { return 1; }
__attribute__((section(\".text.b\"))) int bb(void) { return 3; }
__attribute__((section(\".text.a\"))) int aa(void) { return 4; }
void _start(void) { dep(); shown(); for (;;) {} }
";
const PE: &str = "extern int extra(void);
int shown(void) { return 1; }
int other(void) { return 2; }
int entry(void) { return shown() + other() + extra(); }
";
const MACHO: &str = "extern int inner(void);
int shown(void) { return 1; }
int other(void) { return 2; }
int main(void) { return shown() + inner(); }
";
const WASM: &str = "extern int host(void);
int table[4] = {1};
int shown(void) { return 1; }
void _start(void) { host(); }
";

/// A text stub: a library that re-exports a private one, a document of its
/// own, and has enough names to be worth caching.
fn outer_stub() -> String {
    let head = "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\n";
    let names = |names: &str| format!("exports:\n  - targets: [ arm64-macos ]\n    symbols: [ {names} ]\n");
    let many = (0..9000).map(|i| format!("_filler{i:06}")).collect::<Vec<_>>().join(", ");
    format!(
        "{head}install-name: /usr/lib/libouter.dylib\nreexported-libraries:\n  - targets: [ arm64-macos ]\n    \
         libraries: [ /usr/lib/system/libinner.dylib ]\n{}\
         {head}flags: [ not_app_extension_safe ]\ninstall-name: /usr/lib/system/libinner.dylib\n{}\
         ...\n",
        names(&many),
        names("_inner"),
    )
}

fn prepare(inputs: &Path) {
    for sub in ["one", "two"] {
        std::fs::create_dir_all(inputs.join(sub)).unwrap();
    }
    let compile = |output: &str, target: &str, flags: &[&str], source: &str| {
        let path = inputs.join(output).with_extension("c");
        std::fs::write(&path, source).unwrap();
        checked(
            Command::new("clang")
                .arg(format!("--target={target}"))
                .args(["-c", "-O1", "-ffunction-sections"])
                .args(flags)
                .arg(&path)
                .arg("-o")
                .arg(inputs.join(output)),
        );
    };
    let elf = "x86_64-linux-gnu";
    compile("elf.o", elf, &["-fPIC"], ELF);
    compile("dep.o", elf, &["-fPIC"], "int dep(void) { return 7; }\n");
    compile("root.o", elf, &["-fPIC"], "extern int dep(void);\nint root(void) { return dep(); }\n");
    compile("user.o", elf, &["-fPIC"], "extern int root(void);\nvoid _start(void) { root(); for (;;) {} }\n");
    for (output, args) in [("one/libdep.so", &["dep.o"][..]), ("libroot.so", &["root.o", "one/libdep.so"])] {
        checked(
            Command::new(bald_executable())
                .current_dir(inputs)
                .args(["-flavor", "ld.bfd", "--no-fork", "-shared", "-soname"])
                .arg(Path::new(output).file_name().unwrap())
                .args(args)
                .args(["-o", output])
                .env("BALD_CACHE", "0"),
        );
    }
    compile("mac.o", "arm64-apple-macos14", &["-g"], MACHO);
    std::fs::write(inputs.join("outer.tbd"), outer_stub()).unwrap();
    std::fs::write(
        inputs.join("one/libnamed.tbd"),
        "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: /usr/lib/libnamed.dylib\n...\n",
    )
    .unwrap();
    compile("wasm.o", "wasm32-unknown-unknown", &[], WASM);
    let pe = "x86_64-windows-msvc";
    compile("pe.obj", pe, &["-g", "-gcodeview"], PE);
    for (sub, value) in [("one", 1), ("two", 2)] {
        compile("extra.obj", pe, &[], &format!("int extra(void) {{ return {value}; }}\n"));
        checked(
            Command::new("llvm-lib")
                .arg(format!("/out:{}", inputs.join(sub).join("extra.lib").display()))
                .arg(inputs.join("extra.obj")),
        );
    }
}

/// What a link says and writes, by file name.
#[derive(PartialEq)]
struct Seen {
    success: bool,
    said: String,
    files: BTreeMap<OsString, Vec<u8>>,
}

struct Links {
    dir: PathBuf,
    inputs: PathBuf,
}

impl Links {
    fn named(&self, text: &str) -> String {
        // `@@/x` is a response (or list) file, `@/x` an input.
        let inputs = self.inputs.to_str().unwrap();
        text.replace("@@/", &format!("\0{inputs}/")).replace("@/", &format!("{inputs}/")).replace('\0', "@")
    }

    /// Link in `work`, the only name either kind of link sees.
    fn run(&self, cache: &Path, case: &Case, incremental: bool, change: Option<&Change>) -> Seen {
        let work = self.dir.join("work");
        std::fs::create_dir_all(&work).unwrap();
        let mut command = Command::new(bald_executable());
        command.current_dir(&work).args(["-flavor", case.flavor, "--no-fork"]);
        command.args(case.args.iter().map(|arg| self.named(arg)));
        if incremental {
            command.arg(if case.flavor == "lld-link" { "/incremental" } else { "--incremental" });
        }
        for &var in Var::ALL {
            if matches!(meaning(var), Meaning::Row) {
                command.env_remove(var.name());
            }
        }
        for (var, value) in case.env {
            command.env(var.name(), self.named(value));
        }
        match change {
            Some(Args(more)) => {
                command.args(more.iter().map(|arg| self.named(arg)));
            }
            Some(Env(var, value)) => {
                command.env(var.name(), self.named(value));
            }
            Some(File(..) | Gone(_)) | None => {}
        }
        let output = command.env("BALD_CACHE", cache).output().unwrap();
        let written = std::fs::read_dir(&work).unwrap().map(|entry| entry.unwrap());
        let files = written
            .filter(|entry| entry.file_type().unwrap().is_file())
            .map(|entry| {
                let contents = read_output(entry.path()).unwrap();
                let archive = entry.path().extension().is_some_and(|extension| extension == "tar");
                (entry.file_name(), if archive { members(&contents) } else { contents })
            })
            .collect();
        let said = String::from_utf8_lossy(&output.stdout).into_owned() + &String::from_utf8_lossy(&output.stderr);
        Seen { success: output.status.success(), said, files }
    }

    /// The same without a cache or an earlier output.
    fn fresh(&self, case: &Case, incremental: bool, change: Option<&Change>) -> Seen {
        let (work, kept) = (self.dir.join("work"), self.dir.join("kept"));
        std::fs::create_dir_all(&work).unwrap();
        std::fs::rename(&work, &kept).unwrap();
        let seen = self.run(Path::new("0"), case, incremental, change);
        std::fs::remove_dir_all(&work).unwrap();
        std::fs::rename(&kept, &work).unwrap();
        seen
    }
}

/// A `--reproduce` archive with its members sorted. A null link lists files
/// in the order of the cache's notes, which is the command's only if an
/// earlier link wrote a report too. That changes nothing in a replay.
fn members(tar: &[u8]) -> Vec<u8> {
    let (mut members, mut at) = (Vec::new(), 0);
    while tar.get(at).is_some_and(|first| *first != 0) {
        let digits = std::str::from_utf8(&tar[at + 124..at + 135]).unwrap();
        let end = at + 512 + usize::from_str_radix(digits.trim(), 8).unwrap().next_multiple_of(512);
        members.push(&tar[at..end]);
        at = end;
    }
    assert!(members.len() > 3, "an archive holds the command and its inputs");
    members.sort_unstable();
    members.concat()
}

fn check(cached: &Seen, fresh: &Seen, what: &str) {
    assert_eq!(cached.success, fresh.success, "{what}: with a cache:\n{}\nwithout:\n{}", cached.said, fresh.said);
    assert_eq!(cached.said, fresh.said, "{what}");
    if fresh.success {
        for (name, contents) in &fresh.files {
            // Not the contents, which are long.
            assert!(
                cached.files.get(name) == Some(contents),
                "{what}: {name:?} is not what a link without a cache writes"
            );
        }
    }
}

#[test]
fn what_changes_a_link_changes_its_relink() {
    skip_unless!(["clang", "llvm-lib"].iter().all(|tool| available(tool)));
    let dir = scratch_dir();
    let links = Links { inputs: dir.join("inputs"), dir: dir.to_path_buf() };
    prepare(&links.inputs);
    for (index, case) in CASES.iter().enumerate() {
        for incremental in [false, true] {
            let _ = std::fs::remove_dir_all(links.dir.join("work"));
            let cache = links.dir.join(format!("cache{index}{incremental}"));
            let write = |(name, contents): (&str, &str)| std::fs::write(links.inputs.join(name), contents).unwrap();
            case.files.iter().copied().for_each(write);
            let what = format!("{} {index}{}", case.flavor, if incremental { " incremental" } else { "" });
            let base = links.fresh(case, incremental, None);
            check(&links.run(&cache, case, incremental, None), &base, &what);
            for change in case.changes {
                let (what, layout) = match change {
                    Args(args) => (format!("{what} with {args:?}"), false),
                    Env(var, value) => (format!("{what} with {}={value}", var.name()), *var == Var::Incremental),
                    File(name, contents) => {
                        write((name, contents));
                        (format!("{what} with other {name}"), false)
                    }
                    Gone(name) => {
                        std::fs::remove_file(links.inputs.join(name)).unwrap();
                        (format!("{what} without {name}"), false)
                    }
                };
                let changed = links.fresh(case, incremental, Some(change));
                // GNU ld searches this path only in a linker for its own host.
                let foreign = matches!(change, Env(Var::LdLibraryPath, _))
                    && !cfg!(all(target_os = "linux", target_arch = "x86_64"));
                assert!(changed != base || layout && incremental || foreign, "{what}: changes nothing");
                check(&links.run(&cache, case, incremental, Some(change)), &changed, &what);
                if let File(changed, _) | Gone(changed) = change {
                    case.files.iter().copied().filter(|(name, _)| name == changed).for_each(write);
                }
                check(&links.run(&cache, case, incremental, None), &base, &format!("{what}, undone"));
            }
        }
    }
}

enum Meaning {
    /// Changes what a link writes: some row of `CASES` sets it.
    Row,
    /// Says how a link does its work, or is for tests and other processes:
    /// it leaves the output as it is.
    Work,
    /// Finds or steers a compiler that generates code during the link.
    Compiler,
}

#[expect(clippy::wildcard_enum_match_arm, reason = "the internal variables are told by their names")]
fn meaning(var: Var) -> Meaning {
    use Meaning::{Compiler, Row, Work};
    match var {
        Var::Incremental
        | Var::LdRunPath
        | Var::LdEmulation
        | Var::LdLibraryPath
        | Var::LldReproduce
        | Var::ZeroArDate
        | Var::RcTraceDylibSearching
        | Var::Link
        | Var::UnderscoreLink
        | Var::Lib
        | Var::SourceDateEpoch => Row,
        Var::LtoAdapter
        | Var::LlvmPlugin
        | Var::C2Dll
        | Var::VcToolsInstallDir
        | Var::WinePrefix
        | Var::Path
        | Var::CollectGcc
        | Var::CollectGccOptions
        | Var::CollectLtoWrapper
        | Var::CompilerPath
        | Var::GccExecPrefix
        | Var::LibraryPath
        | Var::GccCompareDebug
        | Var::Make
        | Var::GlibcTunables
        | Var::LlvmOverrideProducer
        | Var::ProgramW6432
        | Var::ProgramFiles
        | Var::ProgramFilesX86 => Compiler,
        // The rest are listed so that a new variable needs a decision.
        Var::Cache
        | Var::LargePages
        | Var::Threads
        | Var::XdgCacheHome
        | Var::Home
        | Var::LocalAppData
        | Var::CargoMakeFlags
        | Var::MakeFlags
        | Var::MFlags
        | Var::CargoCrateName
        | Var::CargoBinName
        | Var::Term => Work,
        internal => {
            assert!(internal.name().starts_with("BALD_INTERNAL_"), "{}: has it a row here?", internal.name());
            Work
        }
    }
}

#[test]
fn every_variable_that_changes_an_output_has_a_row() {
    for &var in Var::ALL {
        let set =
            CASES.iter().flat_map(|case| case.changes).any(|change| matches!(change, Env(name, _) if *name == var));
        assert_eq!(set, matches!(meaning(var), Meaning::Row), "{}", var.name());
    }
}
