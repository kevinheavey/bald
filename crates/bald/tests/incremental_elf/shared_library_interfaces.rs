//! Relinks after an edit of a shared library: the output stays where only the library's own code or data
//! changed, and is what a clean link makes after any other edit.

use bald_test_support_base::elf_core::elf_x86_64_host;
use bald_test_support_base::{bald_as, bald_bfd_executable, skip, tool_runs};
use bald_test_support_incremental::{checked, compile_asm, fixture, loader_view, read_output};
use std::path::PathBuf;
use std::process::Command;

const LIBRARY: &str = "\
.text
.globl f, g
.type f,@function
f: mov $1,%eax
ret
.size f,.-f
.balign 16
.type g,@function
g: private_g: mov $2,%eax
ret
.size g,.-g
.type i,@gnu_indirect_function
.globl i
i: lea private_g(%rip),%rax
ret
.data
.balign 32
.globl d, e
.type d,@object
.type e,@object
.weak e
e:
d: .quad 1
.size d,8
.size e,8
.balign 32
.globl p
.type p,@object
p: .quad 2
.size p,8
.section .data.rel.ro,\"aw\",@progbits
.balign 16
.globl r
.type r,@object
r: .quad f
.size r,8
.section .tdata,\"awT\",@progbits
.globl t
.type t,@object
t: .quad 4
.size t,8
.section .note.GNU-stack,\"\",@progbits
";

/// It calls `f`, copies `d` and `r`, and reads `t`. `z` stays undefined, but weak.
const PROGRAM: &str = "\
.globl _start
_start: call f@PLT
mov d(%rip),%rax
mov r(%rip),%rcx
mov t@GOTTPOFF(%rip),%rdx
mov z@GOTPCREL(%rip),%rsi
.weak z
call own
ret
.data
.quad i
.section .note.GNU-stack,\"\",@progbits
";

const OWN: &str = ".globl own\n.type own,@function\nown: mov $7,%eax\nret\n.size own,.-own\n\
    .section .note.GNU-stack,\"\",@progbits\n";

struct Links {
    dir: tempfile::TempDir,
    linker: PathBuf,
    args: Vec<String>,
}

/// Where a link's output came from: `null`, `patch` or `full`.
type Route = &'static str;

impl Links {
    fn new(lld: bool, args: &[&str]) -> Links {
        let dir = fixture();
        let linker = if lld { bald_as(dir.path(), "ld.lld") } else { bald_bfd_executable() };
        let links = Links { dir, linker, args: args.iter().map(|&arg| arg.into()).collect() };
        // A shared library copies nothing.
        let shared = ["d", "r"].iter().fold(String::from(PROGRAM), |program, name| {
            program.replace(&format!("mov {name}(%rip)"), &format!("mov {name}@GOTPCREL(%rip)"))
        });
        links.assemble("p", if args.contains(&"-shared") { &shared } else { PROGRAM });
        links.assemble("own", OWN);
        links.library(LIBRARY, &[]);
        links
    }

    fn path(&self, name: &str) -> PathBuf {
        self.dir.path().join(name)
    }

    fn assemble(&self, name: &str, source: &str) {
        compile_asm(self.dir.path(), "x86_64-linux-gnu", name, source);
    }

    fn library(&self, source: &str, flags: &[&str]) {
        self.library_as("libx.so", source, &[&["-soname", "libx.so"], flags].concat());
    }

    /// Make a library and put it in place as a new file.
    fn library_as(&self, name: &str, source: &str, flags: &[&str]) {
        self.assemble("library", source);
        checked(
            Command::new(bald_bfd_executable())
                .current_dir(self.dir.path())
                .args(["-shared", "library.o", "-o", "made.so"])
                .args(flags)
                .env("BALD_CACHE", "0"),
        );
        std::fs::rename(self.path("made.so"), self.path(name)).unwrap();
    }

    /// Link. The route, the status, and what the linker said beside its statistics.
    fn link(&self, clean: bool) -> (Route, bool, Vec<String>) {
        let mut command = Command::new(&self.linker);
        command.current_dir(self.dir.path()).args(["--no-fork", "p.o", "own.o"]).args(&self.args).arg("libx.so");
        if clean {
            let _ = std::fs::remove_file(self.path("scratch/out"));
            command.args(["-o", "scratch/out"]).env("BALD_CACHE", "0");
        } else {
            command.args(["--stats", "-o", "out"]).env("BALD_CACHE", self.path("cache"));
        }
        let output = command.output().unwrap();
        let log = String::from_utf8_lossy(&output.stderr).replace("scratch/out", "out");
        let route = match () {
            () if log.contains("null-link:") => "null",
            () if log.contains("patch-link:") || log.contains("replace-link:") => "patch",
            () => "full",
        };
        let told = ["warning", "error", "undefined", "careful"];
        let said = log.lines().filter(|line| told.iter().any(|word| line.contains(word)));
        (route, output.status.success(), said.map(String::from).collect())
    }

    /// Link until the cache knows its output.
    #[track_caller]
    fn settle(&self) {
        let (_, linked, said) = self.link(false);
        assert!(linked, "{:?}: {said:?}", self.args);
        self.link(false);
        assert_eq!(self.link(false).0, "null", "{:?}", self.args);
    }

    /// Relink, which must do and say what a clean link does. The route, and whether the output is
    /// another one than before.
    #[track_caller]
    fn relink(&self, what: &str) -> (Route, bool) {
        // (A link that failed left none.)
        let before = read_output(self.path("out")).ok();
        let (route, linked, said) = self.link(false);
        let (_, clean, wanted) = self.link(true);
        assert_eq!((linked, said), (clean, wanted), "{what}: {:?}", self.args);
        if !linked {
            return (route, true);
        }
        let after = read_output(self.path("out")).unwrap();
        let same = after == read_output(self.path("scratch/out")).unwrap();
        assert!(same, "{what}: a {route} link gave another output than a clean link: {:?}", self.args);
        (route, before != Some(after))
    }
}

/// As GNU ld and as LLD, the options of each kind of output that takes a library.
fn modes() -> Vec<(bool, &'static [&'static str])> {
    let kinds: [&[&str]; 6] = [
        &["-pie", "--incremental"],
        &["-no-pie", "--incremental"],
        &["-no-pie", "--no-incremental"],
        &["-no-pie", "--incremental", "--as-needed", "--gc-sections", "--build-id"],
        &["-no-pie", "--no-allow-shlib-undefined", "--no-incremental", "-s"],
        &["-shared", "--unresolved-symbols=ignore-all", "--incremental"],
    ];
    kinds.into_iter().flat_map(|kind| [(false, kind), (true, kind)]).collect()
}

fn ready() -> bool {
    elf_x86_64_host() && tool_runs("clang") || skip::<()>("needs an x86-64 Linux host and clang").is_some()
}

fn edited(from: &str, to: &str) -> String {
    assert!(LIBRARY.contains(from), "{from}");
    LIBRARY.replacen(from, to, 1)
}

#[test]
fn an_edit_of_a_librarys_own_code_or_data_keeps_the_output() {
    if !ready() {
        return;
    }
    let edits = [
        ("a constant", edited("mov $1,%eax", "mov $9,%eax")),
        ("a longer function", edited("mov $1,%eax", "mov $1,%eax\nadd $5,%eax\nadd $6,%ecx\nnop")),
        ("a value", edited(".quad 1", ".quad 77")),
        ("more code", format!("{LIBRARY}\n.text\nprivate: .fill 9000,1,0x90\n")),
        ("more data", edited(".data\n", ".data\n.fill 4096\n")),
        ("more sections", format!("{LIBRARY}\n.section own,\"ax\"\nnop\n.section .rodata,\"a\"\n.quad 5\n")),
    ];
    for (lld, args) in modes() {
        let links = Links::new(lld, args);
        links.settle();
        for (what, source) in &edits {
            links.library(source, &[]);
            assert_eq!(links.relink(what), ("null", false), "{what}: {lld} {args:?}");
            // The build system must find the output newer than the library, and the cache up to date.
            let time = |name| std::fs::metadata(links.path(name)).unwrap().modified().unwrap();
            assert!(time("out") >= time("libx.so"), "{what}");
            assert_eq!(links.link(false).0, "null", "{what}");
        }
    }
}

#[test]
fn an_edit_of_a_librarys_interface_gives_what_a_clean_link_gives() {
    if !ready() {
        return;
    }
    // Whether the output or the messages must differ in some mode: an edit that no mode can see would
    // prove nothing about the relink.
    let undefined = format!("{LIBRARY}\n.data\n.quad missing\n");
    let versions = "--version-script=versions";
    let edits: &[(&str, String, &[&str], bool)] = &[
        ("another soname", LIBRARY.into(), &["-soname", "liby.so"], true),
        ("a function gone", edited(".globl f, g", ".globl g"), &[], true),
        ("a function that became data", edited("f,@function", "f,@object"), &[], true),
        ("a function that became weak", edited(".globl f, g", ".globl g\n.weak f"), &[], false),
        ("a function that became an IFUNC", edited("f,@function", "f,@gnu_indirect_function"), &[], false),
        ("an IFUNC that became a function", edited("i,@gnu_indirect_function", "i,@function"), &[], false),
        ("a hidden function", edited(".globl f, g", ".globl f, g\n.hidden f"), &[], true),
        ("protected data", edited(".globl d, e", ".globl d, e\n.protected d"), &[], true),
        ("larger data", edited(".size d,8", ".size d,16"), &[], true),
        ("data without a size", edited(".size d,8", ".size d,0"), &[], true),
        ("less aligned data", edited(".weak e\n", ".weak e\n.quad 0\n"), &[], true),
        ("another name of the data", edited(".weak e", ".globl d2\n.type d2,@object\n.set d2,d\n.weak e"), &[], true),
        ("a name that left the data", edited("e:\nd:", "e: .quad 0,0,0,0\nd:"), &[], true),
        ("data that left RELRO", edited(".data.rel.ro,\"aw\"", ".data1,\"aw\""), &[], true),
        ("read-only data", edited(".data\n.balign 32", ".section .rodata,\"a\"\n.balign 32"), &[], true),
        ("a thread's variable that became data", edited("t,@object\nt:", "t,@object\n.data\nt:"), &[], true),
        ("a definition of a weak reference", edited("p: .quad 2", ".globl z\nz:\np: .quad 2"), &[], false),
        ("a definition of the program's own", edited(".globl d, e", ".globl d, e, own\nown:"), &[], true),
        ("an undefined reference", undefined.clone(), &[], true),
        ("a weak undefined reference", format!("{undefined}.weak missing\n"), &[], false),
        ("a reference to the program", format!("{LIBRARY}\n.data\n.quad own\n"), &[], true),
        ("a needed library", LIBRARY.into(), &["--no-as-needed", "libn.so"], false),
        ("an undefined reference of a needed library", undefined, &["--no-as-needed", "libn.so"], true),
        ("a version", LIBRARY.into(), &[versions], true),
        ("a warning", format!("{LIBRARY}\n.section .gnu.warning.f,\"\",@progbits\n.ascii \"careful\"\n"), &[], false),
        ("absolute symbols", format!("{LIBRARY}\n.globl f2\n.set f2,16\n"), &[], false),
        ("a list of paths", LIBRARY.into(), &["-rpath", "/nowhere"], false),
        ("an audit library", LIBRARY.into(), &["--audit", "libaudit.so"], true),
    ];
    let mut seen = vec![false; edits.len()];
    for (lld, args) in modes() {
        let links = Links::new(lld, args);
        std::fs::write(links.path("versions"), "V1 { global: *; };").unwrap();
        links.library_as("libn.so", ".globl n\nn: ret\n", &["-soname", "libn.so"]);
        links.settle();
        for ((what, source, flags, _), seen) in edits.iter().zip(&mut seen) {
            links.library(source, flags);
            let (route, differs) = links.relink(what);
            *seen |= differs;
            assert!(route == "full" || !differs, "{what}");
            // GNU ld's warning is no part of the output. `relink` compared it with a clean link's.
            if *what == "a warning" && !lld {
                assert!(links.link(false).2.iter().any(|line| line.contains("careful")), "{args:?}");
            }
            // And back, which must undo it.
            links.library(LIBRARY, &[]);
            links.relink(&format!("without {what}"));
            links.settle();
        }
    }
    for ((what, _, _, visible), seen) in edits.iter().zip(seen) {
        assert!(seen || !visible, "{what} changed no output");
    }
}

#[test]
fn a_functions_size_counts_where_the_program_takes_it() {
    if !ready() {
        return;
    }
    let longer = edited("mov $1,%eax", "mov $1,%eax\nadd $5,%eax");
    let unsized_ = ".globl f\n.type f,@function\nf: ret\n";
    let programs = [
        ("a SIZE relocation", format!("{PROGRAM}.data\n.quad f@SIZE\n"), &[][..]),
        ("a common symbol", format!("{PROGRAM}.comm common,8,8\n"), &[]),
        ("a common symbol of the function's name", ".globl _start\n_start: ret\n.comm f,2,2\n".into(), &[]),
        ("a function without a size", format!("{PROGRAM}{unsized_}"), &["--export-dynamic"]),
        ("a function without a size that is weak", format!("{PROGRAM}{unsized_}.weak f\n"), &["--export-dynamic"]),
        ("a function of the command line", PROGRAM.into(), &["--defsym=f=own", "--export-dynamic"]),
    ];
    let mut differs = 0;
    for (what, program, options) in programs {
        for (lld, args) in modes() {
            let mut links = Links::new(lld, args);
            links.args.extend(options.iter().map(|&option| option.into()));
            if !lld {
                // The function is one of an earlier library: GNU ld takes that one's size.
                links.args.insert(0, "libx.so".into());
            }
            links.assemble("p", &program);
            if !links.link(false).1 {
                continue;
            }
            links.settle();
            for source in [&longer[..], LIBRARY] {
                links.library(source, &[]);
                differs += usize::from(links.relink(what).1);
            }
        }
    }
    assert!(differs > 0);
}

/// GNU ld gives an export without a size that of an earlier library's definition. A patch must not
/// bring in that use of the library unseen.
#[test]
fn an_export_that_loses_its_size_takes_the_librarys() {
    if !ready() {
        return;
    }
    let sized = format!("{OWN}.text\n.globl f\n.type f,@function\nf: ret\n");
    for (lld, args) in modes() {
        let mut links = Links::new(lld, args);
        links.args.insert(0, "libx.so".into());
        links.assemble("own", &format!("{sized}.size f,.-f\n"));
        links.settle();
        links.assemble("own", &sized);
        // (A patch keeps the program's meaning and not each byte, so compare the size alone.)
        let size = |file: &str| {
            let output = Command::new("readelf").args(["-W", "--dyn-syms"]).arg(links.path(file)).output().unwrap();
            let table = String::from_utf8(output.stdout).unwrap();
            let row = table.lines().map(|line| line.split_whitespace().collect::<Vec<_>>());
            row.filter(|row| row.last() == Some(&"f")).map(|row| row[2].to_owned()).collect::<Vec<_>>()
        };
        for source in [LIBRARY.into(), edited("mov $1,%eax", "mov $1,%eax\nadd $5,%eax")] {
            links.library(&source, &[]);
            assert!(links.link(false).1 && links.link(true).1);
            assert_eq!(size("out"), size("scratch/out"), "{lld} {args:?}");
        }
    }
}

/// The library and an object change together: the patch for the object is made, and the program loads as
/// a clean link's does.
#[test]
fn an_object_is_patched_beside_a_library_with_the_same_interface() {
    if !ready() {
        return;
    }
    let body = |value: u8| edited("mov $1,%eax", &format!("mov ${value},%eax\nnop"));
    for lld in [false, true] {
        for kind in ["-pie", "-no-pie"] {
            let links = Links::new(lld, &[kind, "--incremental"]);
            links.settle();
            for step in 1..5 {
                links.library(&body(step), &[]);
                let nops = "nop\n".repeat(step.into());
                links.assemble("own", &OWN.replace("mov $7,%eax\n", &format!("mov ${step},%eax\n{nops}")));
                let (route, linked, said) = links.link(false);
                assert_eq!((route, linked), ("patch", true), "{kind} {lld} {step}: {said:?}");
                links.link(true);
                loader_view::assert_loads_like(&links.path("out"), &links.path("scratch/out"));
            }
            // An interface that changed beside an object is a full link.
            links.library(&edited("mov $1,%eax", "mov $3,%eax").replace(".size d,8", ".size d,16"), &[]);
            links.assemble("own", OWN);
            assert_eq!(links.relink("both"), ("full", true));
        }
    }
}

/// A library is no interface where its bytes are the input.
#[test]
fn a_library_that_is_read_as_data_counts_in_full() {
    if !ready() {
        return;
    }
    for lld in [false, true] {
        let links = Links::new(lld, &["-no-pie", "--incremental", "-b", "binary", "libx.so", "-b", "default"]);
        links.settle();
        links.library(&edited("mov $1,%eax", "mov $9,%eax"), &[]);
        assert_eq!(links.relink("a library as data"), ("full", true));

        let links = Links::new(lld, &["-no-pie", "--incremental", "--reproduce=all.tar"]);
        links.link(false);
        let kept = || Command::new("tar").current_dir(links.dir.path()).args(["-xOf", "all.tar"]).output().unwrap();
        let before = kept().stdout;
        links.library(&edited("mov $1,%eax", "mov $9,%eax"), &[]);
        links.link(false);
        assert!(before != kept().stdout);
    }
}

#[test]
fn a_damaged_or_missing_library_fails_as_in_a_clean_link() {
    if !ready() {
        return;
    }
    for lld in [false, true] {
        for incremental in ["--incremental", "--no-incremental"] {
            let links = Links::new(lld, &["-no-pie", incremental]);
            links.settle();
            let whole = std::fs::read(links.path("libx.so")).unwrap();
            for length in [0, 3, 63, 64, whole.len() / 2, whole.len() - 1] {
                std::fs::write(links.path("libx.so"), &whole[..length]).unwrap();
                links.relink(&format!("{length} bytes of {}", whole.len()));
            }
            std::fs::remove_file(links.path("libx.so")).unwrap();
            links.relink("no library");
            std::fs::write(links.path("libx.so"), &whole).unwrap();
            links.relink("the library again");
        }
    }
}

/// Make and Ninja compare times: they must find nothing to do after a relink that kept the output.
#[test]
fn a_build_system_does_not_repeat_the_link() {
    if !ready() {
        return;
    }
    let links = Links::new(false, &[]);
    let linker = links.linker.display();
    let command = format!("{linker} --no-fork --incremental -no-pie p.o own.o libx.so -o out");
    std::fs::write(links.path("Makefile"), format!("out: p.o own.o libx.so\n\t{command}\n")).unwrap();
    let ninja = format!("rule link\n  command = {command}\nbuild out: link p.o own.o libx.so\n");
    std::fs::write(links.path("build.ninja"), ninja).unwrap();
    for tool in ["make", "ninja"] {
        if !tool_runs(tool) {
            continue;
        }
        let run = || {
            let output =
                Command::new(tool).current_dir(links.dir.path()).env("BALD_CACHE", links.path("cache")).output();
            String::from_utf8(output.unwrap().stdout).unwrap()
        };
        let idle = |said: String| said.contains("up to date") || said.contains("no work to do");
        std::fs::remove_file(links.path("out")).ok();
        run();
        for value in ["3", "4", "5"] {
            std::thread::sleep(std::time::Duration::from_millis(20));
            links.library(&edited("mov $1,%eax", &format!("mov ${value},%eax")), &[]);
            let kept = read_output(links.path("out")).unwrap();
            assert!(run().contains("--no-fork"), "{tool} did not link");
            assert!(kept == read_output(links.path("out")).unwrap());
            assert!(idle(run()), "{tool} links again");
        }
    }
}
