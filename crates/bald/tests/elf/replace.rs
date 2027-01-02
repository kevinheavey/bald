#![cfg(not(windows))]

mod replace_copies;
mod replace_imports;
mod replace_initializers;
mod replace_leftovers;
mod replace_pointers;
mod replace_pointers_debug;
mod replace_tls;
mod replace_tools;

use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf64_view::Elf64View;
use bald_test_support_base::bald_as;
use bald_test_support_base::elf_core::{TestDir, elf_x86_64_host, output_ok, run};
use bald_test_support_base::elf_tools::available;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_elf::elf_harness::{assert_success, bald_ld, driver};
use bald_test_support_incremental::loader_view::{assert_loads_like, loader_view};
use std::path::{Path, PathBuf};
use std::process::Command;

const MAIN: &str = r#"
#include <stdio.h>
#include <string.h>
#include <execinfo.h>
int value(int x);
const char *greet(void);
int main(int argc, char **argv) {
    void *frames[4];
    if (argc > 5) { backtrace(frames, 4); puts(argv[0]); }
    printf("%s %d\n", greet(), value(argc));
    return 0;
}
"#;
const GREET: &str = "const char *greet(void) { return \"hi\"; }\n";

/// Unoptimized, a function has room at its old address for the jump to
/// where it moves: 9 bytes when the compiler marks it for IBT.
const FLAGS: &[&str] = &["-O0", "-fPIE", "-fasynchronous-unwind-tables", "-ffunction-sections", "-fdata-sections"];

/// [`FLAGS`] without unwind records: code a patch leaves where it is when
/// an edit leaves it unused is then nothing the loader reads.
const NO_UNWIND: &[&str] = &[
    "-O0",
    "-fPIE",
    "-fno-asynchronous-unwind-tables",
    "-fno-unwind-tables",
    "-ffunction-sections",
    "-fdata-sections",
];

const LINK: &[&str] = &["-pie", "-Wl,--incremental", "-Wl,--gc-sections", "-Wl,--stats", "-Wl,--no-fork"];

trait ReplacementObject {
    fn pie(&mut self, name: &str, source: &str) -> PathBuf;
}

impl ReplacementObject for TestDir {
    fn pie(&mut self, name: &str, source: &str) -> PathBuf {
        self.obj(name, source, FLAGS)
    }
}

fn replacement_main() -> Option<(TestDir, PathBuf)> {
    let mut t = TestDir::x86_64()?;
    let main = t.pie("main.c", MAIN);
    Some((t, main))
}

#[track_caller]
fn checked_log(command: &mut Command) -> String {
    String::from_utf8_lossy(&command.checked_output().stderr).into_owned()
}

fn link(t: &TestDir, inputs: &[PathBuf], cold: bool) -> (PathBuf, String) {
    let name = if cold { "fresh" } else { "out" };
    let mut command = pie_command(t, name, &[], inputs);
    // Match Cargo's comparison environment when running this test binary
    // directly. The spacing tests below opt into the production policy.
    let log = checked_log(command.env("BALD_INTERNAL_REPLACE_SPACING", "0"));
    (t.path(name), log)
}

fn pie_command(t: &TestDir, image: &str, extra: &[&str], inputs: &[PathBuf]) -> Command {
    let mut command = driver(t, "cc");
    command.args(LINK).args(extra).arg("-o").arg(t.path(image)).args(inputs);
    command.env("BALD_CACHE", if image == "out" { t.path("cache") } else { "0".into() });
    command
}

fn growing_library(prefix: &str, more: i32, word: &str) -> String {
    let extra: String = (0..more).map(|m| format!("int more{m}(int x) {{ return x * {m}; }}\n")).collect();
    let calls: String = (0..more).map(|m| format!(" + more{m}(x)")).collect();
    format!(
        "{prefix}{extra}int value(int x) {{ return x * 5{calls}; }} const char *greet(void) {{ return \"{word}\"; }}"
    )
}

/// Exercise the production spacing between structural replacement attempts.
fn spaced_relink(t: &TestDir, inputs: &[PathBuf]) -> String {
    checked_log(pie_command(t, "out", &[], inputs).env_remove("BALD_INTERNAL_REPLACE_SPACING"))
}

fn stdout(image: &Path, args: &[&str]) -> String {
    let out = Command::new(image).args(args).output().unwrap();
    assert!(out.status.success(), "{} failed", image.display());
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn route(log: &str) -> &'static str {
    if log.contains("replace-link") {
        "replace"
    } else if log.contains("patch-link") {
        "patch"
    } else if log.contains("null-link") {
        "null"
    } else {
        "full"
    }
}

/// Keep the link log for tests that also check an explanation or program output.
#[track_caller]
fn expect_route(log: String, expected: &str) -> String {
    assert_eq!(route(&log), expected, "{log}");
    log
}

/// The image named `cached` keeps a cache. Others link cold.
fn incremental_driver(t: &TestDir, compiler: &str, flags: &[&str], cached: &str, image: &str) -> Command {
    let mut command = driver(t, compiler);
    command.args(flags).args(["-Wl,--incremental", "-Wl,--stats", "-Wl,--no-fork", "-o"]);
    let cache = if image == cached { t.path("cache") } else { "0".into() };
    command.arg(t.path(image)).env("BALD_CACHE", cache);
    command
}

fn driver_relink(t: &TestDir, flags: &[&str], cached: &str, image: &str, inputs: &[PathBuf]) -> String {
    checked_log(incremental_driver(t, "cc", flags, cached, image).args(inputs))
}

#[track_caller]
fn compare_fresh_loads(t: &TestDir, relink: impl FnOnce(&TestDir, &str) -> String) {
    relink(t, "fresh");
    assert_loads_like(&t.path("out"), &t.path("fresh"));
}

/// The comparison uses stdout even for a program returning a nonzero status.
#[track_caller]
fn run_linked(command: &mut Command, image: &Path) -> (String, String) {
    let log = checked_log(command);
    let run = Command::new(image).output().unwrap();
    (String::from_utf8_lossy(&run.stdout).into_owned(), log)
}

/// The archive stays off the TestDir link line. Each test chooses its
/// exact position among the other inputs.
fn pack_archive(t: &TestDir, name: &str, members: &[PathBuf], what: &str) -> PathBuf {
    let archive = t.path(name);
    output_ok(Command::new("ar").arg("rcs").arg(&archive).args(members), what);
    archive
}

fn pie_archive(t: &mut TestDir, name: &str, source: &str) -> PathBuf {
    let member = t.pie(&format!("{name}.c"), source);
    pack_archive(t, &format!("lib{name}.a"), &[member], "pack")
}

fn rlib_metadata(t: &mut TestDir) {
    let metadata = t.pie("rmeta.c", "");
    std::fs::copy(metadata, t.path("lib.rmeta")).unwrap();
}

/// A new archive for every build, with the metadata member first.
fn repack_rlib(t: &TestDir, archive: &Path, objects: impl IntoIterator<Item = PathBuf>, what: &str) {
    let _ = std::fs::remove_file(archive);
    output_ok(Command::new("ar").arg("rcs").arg(archive).arg(t.path("lib.rmeta")).args(objects), what);
}

/// A build's codegen units, by name and source, compiled and renamed as
/// rustc names them for `session`; the units of another session are gone.
fn rcgu_build(t: &mut TestDir, session: &str, units: &[(&str, &str)]) -> Vec<PathBuf> {
    let mut inputs = Vec::new();
    for (unit, source) in units {
        let object = t.pie(&format!("{unit}.c"), source);
        let named = t.path(&format!("prog-0123456789abcdef.{unit}.{session}.rcgu.o"));
        std::fs::rename(object, &named).unwrap();
        inputs.push(named);
    }
    for stale in std::fs::read_dir(t.path("")).unwrap() {
        let stale = stale.unwrap().path();
        if stale.to_string_lossy().ends_with(".rcgu.o") && !inputs.contains(&stale) {
            std::fs::remove_file(stale).unwrap();
        }
    }
    inputs
}

/// Compile the C++ file `name` without exceptions or RTTI.
fn compile_cxx(t: &TestDir, name: &str, source: &str) -> PathBuf {
    let src = t.path(name);
    std::fs::write(&src, source).unwrap();
    let object = src.with_extension("o");
    let mut command = Command::new("c++");
    command.args(FLAGS).args(["-fno-exceptions", "-fno-rtti", "-c", "-o"]);
    output_ok(command.arg(&object).arg(&src), "compile C++");
    object
}

/// Link `inputs` with [`LINK`] and `extra` flags, as bald's `personality`
/// does, to `fresh` from no cache or to `out` from one. Returns the image's
/// output and the link's stderr.
fn personality_link(
    t: &TestDir,
    personality: &str,
    extra: &[&str],
    inputs: &[PathBuf],
    cold: bool,
) -> (String, String) {
    let image = if cold { "fresh" } else { "out" };
    let mut command = pie_command(t, image, extra, inputs);
    let log = checked_log(command.arg(if personality == "lld" { "-fuse-ld=lld" } else { "-fuse-ld=bfd" }));
    (stdout(&t.path(image), &[]), log)
}

/// [`MAIN`]'s object where rustc leaves it: in a temporary directory of
/// its own, as `symbols.o`.
/// A copy of the output is kept beside the cache only once a link has found
/// the output deleted, as rustc deletes a binary Cargo also names under
/// `target/`: these tests start in that state.
fn deletes_outputs(t: &TestDir) {
    t.write("cache.output-deleted", []);
}

fn rustc_main(t: &mut TestDir) -> PathBuf {
    let main = t.pie("main.c", MAIN);
    std::fs::create_dir(t.path("rustcABC123")).unwrap();
    let rustc_main = t.path("rustcABC123/symbols.o");
    std::fs::rename(main, &rustc_main).unwrap();
    rustc_main
}

#[test]
fn ld_so_conf_directory_notes_do_not_disable_structural_replacement() {
    let Some(mut t) = TestDir::x86_64() else { return };
    std::fs::create_dir_all(t.path("sysroot/etc/ld.so.conf.d")).unwrap();
    t.write("sysroot/etc/ld.so.conf", "include ld.so.conf.d/*.conf\n");
    // Use the host's runtime files with a private configuration directory.
    for name in ["lib", "lib64", "usr"] {
        bald_test_support_lld::stage_elf_linker(format!("/{name}"), t.path(&format!("sysroot/{name}"))).unwrap();
    }
    // An unused --as-needed library whose dependency only the configuration
    // finds: a library on the line is found at its own path instead.
    std::fs::create_dir_all(t.path("sysroot/private")).unwrap();
    t.write("sysroot/etc/ld.so.conf.d/private.conf", "/private\n");
    let shared = |t: &mut TestDir, name: &str, source: &str, needed: &[&Path]| {
        let object = t.obj(&format!("{name}.c"), source, &["-fPIC"]);
        let library = t.path(&format!("sysroot/private/lib{name}.so"));
        output_ok(
            bald_ld()
                .args(["-flavor", "ld.bfd", "-shared", "-soname", &format!("lib{name}.so"), "-o"])
                .arg(&library)
                .arg(object)
                .args(needed),
            "bald -shared",
        );
        library
    };
    let inner = shared(&mut t, "inner", "int inner(void) { return 1; }", &[]);
    let outer = shared(&mut t, "outer", "int inner(void);\nint outer(void) { return inner(); }", &[&inner]);
    std::fs::rename(&outer, t.path("libouter.so")).unwrap();
    let outer = t.path("libouter.so");
    let main = t.pie("main.c", MAIN);
    let greet = t.pie("greet.c", "const char *greet(void) { return \"hello\"; }");
    let value = t.pie("value.c", "int value(int x) { return x; }");
    let link_private = |t: &TestDir| {
        let mut command = driver(t, "cc");
        command
            .args(LINK)
            .arg(format!("-Wl,--sysroot={}", t.path("sysroot").display()))
            .arg("-o")
            .arg(t.path("out"))
            .args([&main, &greet, &value])
            .args(["-Wl,--as-needed".as_ref(), outer.as_os_str()])
            .env("BALD_CACHE", t.path("cache"));
        let out = command.checked_output();
        String::from_utf8(out.stderr).unwrap()
    };
    link_private(&t);
    let directory = t.path("sysroot/etc/ld.so.conf.d");
    let bytes = std::fs::read(t.path("cache")).unwrap();
    assert!(bytes.windows(directory.as_os_str().len()).any(|w| w == directory.as_os_str().as_encoded_bytes()));
    t.pie("value.c", "int helper(int x) { return x + 7; } int value(int x) { return helper(x); }");
    expect_route(link_private(&t), "replace");
    assert_eq!(stdout(&t.path("out"), &[]), "hello 8\n");
    std::fs::write(directory.join("new.conf"), "/lib/x86_64-linux-gnu\n").unwrap();
    expect_route(link_private(&t), "full");
    assert_eq!(stdout(&t.path("out"), &[]), "hello 8\n");
}

/// Keep the exact input order for the edits after the initial full link.
#[track_caller]
fn initial_link<T: AsRef<[PathBuf]>>(inputs: T, t: &TestDir) -> T {
    expect_route(link(t, inputs.as_ref(), false).1, "full");
    inputs
}

#[track_caller]
fn relink_edit(t: &mut TestDir, inputs: &[PathBuf], file: &str, source: &str, verdict: &str) -> String {
    t.pie(file, source);
    relink_and_compare(t, inputs, verdict)
}

#[track_caller]
fn relink_and_compare(t: &TestDir, inputs: &[PathBuf], verdict: &str) -> String {
    let (_, log) = link(t, inputs, false);
    assert_runs_like_fresh(t, inputs, &log, verdict);
    log
}

/// Whether the image has the dynamic symbol `name`.
fn imports(t: &TestDir, name: &str) -> bool {
    let out = Command::new("readelf").args(["-W", "--dyn-syms"]).arg(t.path("out")).output().unwrap();
    let symbols = String::from_utf8_lossy(&out.stdout).into_owned();
    symbols.lines().any(|line| line.split_whitespace().nth(7).is_some_and(|n| n.split('@').next() == Some(name)))
}

#[track_caller]
fn relink_reporting(t: &TestDir, inputs: &[PathBuf], verdict: &str, message: &str) {
    let (_, log) = link(t, inputs, false);
    assert!(log.contains(message), "{log}");
    assert_runs_like_fresh(t, inputs, &log, verdict);
}

#[track_caller]
fn relink_without(t: &TestDir, inputs: &[PathBuf], verdict: &str, message: &str) {
    let (_, log) = link(t, inputs, false);
    assert!(!log.contains(message), "{log}");
    assert_runs_like_fresh(t, inputs, &log, verdict);
}

/// Each edit's relink must run as a fresh link of the same objects does,
/// with the unwind records and relocated words a full link has.
#[track_caller]
fn assert_runs_like_fresh(t: &TestDir, inputs: &[PathBuf], log: &str, verdict: &str) {
    assert_eq!(route(log), verdict, "{log}");
    let (fresh, _) = link(t, inputs, true);
    for args in [&[][..], &["a", "b"]] {
        assert_eq!(stdout(&t.path("out"), args), stdout(&fresh, args));
    }
    assert_loads_like(&t.path("out"), &fresh);
    assert_eq!(unwound_and_relocated(&t.path("out")), unwound_and_relocated(&fresh), "unwind ranges, relocated words");
}

/// A re-placing patch moves the objects it lays out again, and the tables
/// that describe them. Another object is where the link put it: an edit of
/// one that changes a section's bytes and nothing of its size, its symbols
/// or its relocations is still patched there, as it is before any patch
/// re-places. One of an object a patch laid out again is re-placed.
#[test]
fn what_no_patch_moved_is_still_patched_in_place() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let value = |body: &str| format!("int value(int x) {{ return {body}; }}\n");
    let greet = |word: &str| format!("const char *greet(void) {{ return \"{word}\"; }}\n");
    let inputs = [t.pie("main.c", MAIN), t.pie("value.c", &value("x * 5")), t.pie("greet.c", &greet("hello"))];
    expect_route(link(&t, &inputs, false).1, "full");
    let edits = [
        // One object grows: it is laid out again.
        ("value.c", value("x * 5 + (x > 3 ? x * x : 7)"), "replace"),
        // The other's bytes change where it is, twice.
        ("greet.c", greet("howdy"), "patch"),
        ("greet.c", greet("salut"), "patch"),
        // The one that was laid out again is not where the records say.
        ("value.c", value("x * 9 + (x > 3 ? x * x : 2)"), "replace"),
        // Nor, once it grows, is the other.
        ("greet.c", greet("good morning to you"), "replace"),
        ("greet.c", greet("good evening to you"), "replace"),
    ];
    for (file, source, verdict) in edits {
        relink_edit(&mut t, &inputs, file, &source, verdict);
    }
}

/// An object stops defining a weak function another tests for. A full link
/// leaves the reference to the loader, with a dynamic symbol: a library
/// loaded with the program may define it. No re-place binds it to zero.
#[test]
fn a_weak_reference_whose_definition_goes_is_left_to_the_loader() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = |k: i32| {
        format!(
            "#include <stdio.h>\n__attribute__((weak)) int option(int);\nint value(int);\n\
             int main(void) {{ printf(\"%d\\n\", (option ? option(1) : 0) + value({k})); return 0; }}\n"
        )
    };
    let value = "int value(int x) { return x * 5; }\n";
    let option = "__attribute__((weak)) int option(int x) { return x + 100; }\n";
    let inputs = [t.pie("main.c", &main(1)), t.pie("value.c", &format!("{option}{value}"))];
    expect_route(link(&t, &inputs, false).1, "full");
    t.pie("main.c", &main(2));
    let log = relink_edit(&mut t, &inputs, "value.c", value, "full");
    assert!(log.contains("option goes, and a weak reference to it remains"), "{log}");
}

/// A local of the same name in another object does not define a weak
/// reference an edit adds, which is the loader's to bind too.
#[test]
fn a_new_weak_reference_is_not_bound_by_a_local_of_its_name() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = |option: &str| {
        format!(
            "#include <stdio.h>\n__attribute__((weak)) int option(int);\nint value(int);\n\
             int main(void) {{ printf(\"%d\\n\", {option} + value(1)); return 0; }}\n"
        )
    };
    let value = "static __attribute__((noinline)) int option(int x) { return x + 100; }\n\
                 int value(int x) { return option(x) * 5; }\n";
    let inputs = [t.pie("main.c", &main("0")), t.pie("value.c", value)];
    expect_route(link(&t, &inputs, false).1, "full");
    let log = relink_edit(&mut t, &inputs, "main.c", &main("(option ? option(1) : 0)"), "full");
    assert!(log.contains("option is a local of the image"), "{log}");
}

/// The input cache names the state of the image a re-placing patch wrote.
/// Without that state, deleted or another output's, the in-place patch's
/// records describe another image: an edit that restores an object the
/// patch laid out again is linked in full, not patched where the records
/// say it is.
#[test]
fn a_re_placed_image_whose_state_is_gone_is_not_patched_in_place() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let value = |body: &str| format!("int value(int x) {{ return {body}; }}\n");
    let greet = "const char *greet(void) { return \"hello\"; }\n";
    let inputs = [t.pie("main.c", MAIN), t.pie("value.c", &value("x * 5")), t.pie("greet.c", greet)];
    expect_route(link(&t, &inputs, false).1, "full");
    relink_edit(&mut t, &inputs, "value.c", &value("x * 5 + (x > 3 ? x * x : 7)"), "replace");
    std::fs::remove_file(t.path("cache.elf-replace")).unwrap();
    relink_edit(&mut t, &inputs, "value.c", &value("x * 5"), "full");
}

/// A link that sends a branch to a branch on to where that goes
/// (`--branch-to-branch`, LLD's at `-O2`) has a call to a function that
/// only jumps on call where the jump went. A patch lays out the code it is
/// given and reads no other object's: so an edit that changes an object's
/// jumps links in full, where the callers are read again, and one that
/// leaves them is re-placed.
#[test]
fn an_edit_of_a_jump_other_code_was_sent_through_links_in_full() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let flags = ["-O2", "-fPIE", "-fno-inline"];
    let mut t = TestDir::new();
    let main =
        "#include <stdio.h>\nint g(int);\nint main(int c, char **v) { printf(\"%d\\n\", g(c + 20)); return 0; }\n";
    let inputs = [
        t.obj("main.c", main, &flags),
        t.obj("g.c", "int h(int);\nint g(int x) { return h(x); }\n", &flags),
        t.obj("h.c", "int h(int x) { return x * 2; }\n", &flags),
    ];
    let relink = |t: &TestDir, image: &str| {
        let mut command = incremental_driver(t, "cc", &["-pie", "-Wl,-O2"], "out", image);
        checked_log(command.args(&inputs).arg("-fuse-ld=lld"))
    };
    expect_route(relink(&t, "out"), "full");
    assert_eq!(stdout(&t.path("out"), &[]), "42\n");
    let edits = [
        ("g.c", "int h(int);\nint g(int x) { return h(x) + 1000; }\n", "full", "1042\n"),
        ("h.c", "int h(int x) { return x * 3 + (x > 5 ? x : 7); }\n", "replace", "1084\n"),
    ];
    for (file, source, verdict, says) in edits {
        t.obj(file, source, &flags);
        let log = expect_route(relink(&t, "out"), verdict);
        assert_eq!(stdout(&t.path("out"), &[]), says, "{log}");
        relink(&t, "fresh");
        assert_eq!(stdout(&t.path("fresh"), &[]), says);
    }
}

/// A call the link sent on through a function that only jumps goes to the
/// jump's destination. An edit that moves that destination where no jump
/// is left behind (a static function, which no name pins) links in full;
/// so does one that sends the jump elsewhere through the same symbol slot.
#[test]
fn calls_sent_on_through_a_jump_follow_its_destination_after_an_edit() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let flags = ["-O2", "-fPIE", "-fcf-protection=none", "-ffunction-sections"];
    let static_target = |body: &str| {
        format!(
            "static __attribute__((noinline)) int g(int x) {{ __asm__ volatile(\"\"); {body} }}\n\
             int f(int x) {{ return g(x); }}\nint (*keep)(int) = g;\n"
        )
    };
    let tail_call = |to: &str| format!("int g(int);\nint k(int);\nint f(int x) {{ return {to}(x); }}\n");
    let cases = [
        (
            static_target("return x + 10;"),
            static_target("int r = x; for (int i = 0; i < x + 40; i++) r = r * 3 + i; return r + 20;"),
            "",
        ),
        (tail_call("g"), tail_call("k"), "int g(int x) { return x + 10; }\nint k(int x) { return x + 20; }\n"),
    ];
    for (before, after, others) in cases {
        let mut t = TestDir::new();
        let main = "#include <stdio.h>\nint f(int);\nint main(void) { printf(\"%d\\n\", f(1)); return 0; }\n";
        let mut inputs = vec![t.obj("main.c", main, &flags), t.obj("a.c", &before, &flags)];
        if !others.is_empty() {
            inputs.push(t.obj("others.c", others, &flags));
        }
        let relink =
            |t: &TestDir, image: &str| driver_relink(t, &["-pie", "-Wl,--branch-to-branch"], "out", image, &inputs);
        relink(&t, "out");
        t.obj("a.c", &after, &flags);
        let log = relink(&t, "out");
        relink(&t, "fresh");
        assert_eq!(stdout(&t.path("out"), &[]), stdout(&t.path("fresh"), &[]), "{log}");
    }
}

/// `-z rewrite-endbr` leaves a no-op where a function's landing pad was,
/// when nothing takes its address. An edit that takes the address of such a
/// function in an object it leaves as it was writes the pad back, as a full
/// link would have it: an indirect call there must land.
#[test]
fn a_function_whose_address_an_edit_takes_gets_its_landing_pad_back() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let flags = ["-O0", "-fcf-protection=full"];
    let mut t = TestDir::new();
    let main = "#include <stdio.h>\nint fa(void);\nint h(void);\n\
                int main(void) { printf(\"%d %d\\n\", fa(), h()); return 0; }\n";
    let inputs = [
        t.obj("main.c", main, &flags),
        t.obj("a.c", "int fa(void) { return 1; }\n", &flags),
        t.obj("b.c", "int h(void) { return 3; }\n", &flags),
    ];
    let relink = |t: &TestDir, image: &str| driver_relink(t, &["-Wl,-z,rewrite-endbr"], "out", image, &inputs);
    let entry = |t: &TestDir, image: &str| {
        let out = Command::new("objdump").arg("-d").arg("--disassemble=h").arg(t.path(image)).output().unwrap();
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        text.lines()
            .skip_while(|line| !line.contains("<h>:"))
            .nth(1)
            .unwrap_or_default()
            .split('\t')
            .nth(1)
            .map(str::trim)
            .unwrap_or_default()
            .to_owned()
    };
    relink(&t, "out");
    assert_eq!(entry(&t, "out"), "0f 1f 40 00", "the link leaves a no-op where nothing takes h's address");
    t.obj("a.c", "int h(void);\nint (*volatile hp)(void) = h;\nint fa(void) { return hp(); }\n", &flags);
    let log = expect_route(relink(&t, "out"), "replace");
    relink(&t, "fresh");
    assert_eq!(entry(&t, "fresh"), "f3 0f 1e fa");
    assert_eq!(entry(&t, "out"), entry(&t, "fresh"), "{log}");
    assert_eq!(stdout(&t.path("out"), &[]), "3 3\n");
}

/// An object a patch laid out again is where that patch put it. An edit of
/// it that only changes bytes of its code and data, with the sections, the
/// symbols and the relocations it had, is written there between the fields
/// a link relocates: nothing is asked of the image again. One that names
/// another function in the same bytes is laid out again.
#[test]
fn a_quiet_edit_of_an_object_a_patch_moved_is_written_where_it_is() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let value = |calls: &str, body: &str, word: &str| {
        format!(
            "int one(int x);\nint two(int x);\nstatic const char *const words[] = {{ \"{word}\", \"last\" }};\n\
             int value(int x) {{ return {calls}(x) + {body} + words[x & 1][0]; }}\n"
        )
    };
    let helpers = "int one(int x) { return x + 100; }\nint two(int x) { return x + 200; }\n";
    let inputs = [
        t.pie("main.c", MAIN),
        t.pie("value.c", &value("one", "x * 5", "alpha")),
        t.pie("helpers.c", helpers),
        t.pie("greet.c", "const char *greet(void) { return \"hello\"; }\n"),
    ];
    expect_route(link(&t, &inputs, false).1, "full");
    let edits = [
        // It grows: laid out again, with everything asked of the image.
        (value("one", "x * 5 + (x > 3 ? x * x : 7)", "alpha"), true),
        // A constant, then a string of the same length: written where it is.
        (value("one", "x * 9 + (x > 3 ? x * x : 2)", "alpha"), false),
        (value("one", "x * 9 + (x > 3 ? x * x : 2)", "omega"), false),
        // Another function called from the same bytes: another relocation.
        (value("two", "x * 9 + (x > 3 ? x * x : 2)", "omega"), true),
        (value("two", "x * 7 + (x > 3 ? x * x : 3)", "gamma"), false),
    ];
    for (source, asked) in edits {
        t.pie("value.c", &source);
        let (_, log) = link(&t, &inputs, false);
        assert_eq!(log.contains("replace-scan"), asked, "{source}: {log}");
        assert_runs_like_fresh(&t, &inputs, &log, "replace");
    }
}

/// At `-g` an edit of a constant changes the object's debug sections too
/// (here the line numbers a `#line` gives, as a compiler's checksum of the
/// source file does), by as many bytes. A patch laid the object out with
/// its debug sections: the quiet edit writes them where it put them, so
/// editing back gives the very image that patch made.
#[test]
fn a_quiet_edit_writes_the_debug_sections_where_they_are() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let flags: Vec<&str> = FLAGS.iter().copied().chain(["-g"]).collect();
    let mut t = TestDir::new();
    let value = |line: u32, body: &str| format!("#line {line}\nint value(int x) {{ return {body}; }}\n");
    let inputs = [
        t.obj("main.c", MAIN, &flags),
        t.obj("value.c", &value(10, "x * 5"), &flags),
        t.obj("greet.c", "const char *greet(void) { return \"hello\"; }\n", &flags),
    ];
    expect_route(link(&t, &inputs, false).1, "full");
    let grown = value(10, "x * 5 + (x > 3 ? x * x : 7)");
    let debug_line = |object: &Path| {
        let dump = Command::new("readelf").args(["-W", "-x", ".debug_line"]).arg(object).output().unwrap();
        String::from_utf8_lossy(&dump.stdout).into_owned()
    };
    // Laid out again, with everything asked of the image.
    t.obj("value.c", &grown, &flags);
    let before = debug_line(&t.path("value.o"));
    relink_reporting(&t, &inputs, "replace", "replace-scan");
    let placed = std::fs::read(t.path("out")).unwrap();
    // Other code bytes and other line numbers: written where they are.
    t.obj("value.c", &value(40, "x * 9 + (x > 3 ? x * x : 2)"), &flags);
    assert_ne!(debug_line(&t.path("value.o")), before, "the edit changes no debug bytes");
    relink_without(&t, &inputs, "replace", "replace-scan");
    let lines = Command::new("objdump").args(["--dwarf=decodedline"]).arg(t.path("out")).output().unwrap();
    let rows = String::from_utf8_lossy(&lines.stdout).into_owned();
    let at = |line: &str| rows.lines().any(|row| row.split_whitespace().take(2).eq(["value.c", line]));
    assert!(at("40"), "the image's line table is not the edit's: {rows}");
    // Back to the bytes the patch laid out: its image again, byte for byte.
    t.obj("value.c", &grown, &flags);
    let (_, log) = link(&t, &inputs, false);
    assert!(!log.contains("replace-scan"), "{log}");
    assert!(std::fs::read(t.path("out")).unwrap() == placed, "the quiet edits left other bytes");
}

/// Where a patch re-places, an `--incremental` link lays code out as a plain
/// link does. A link no patch re-places (one that wraps a name, say) gives
/// each function a slot to grow in, which is all a patch in place can use.
#[test]
fn code_gets_no_slots_where_edits_are_re_placed() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let inputs = [
        t.pie("main.c", MAIN),
        t.pie("value.c", "int value(int x) { return x * 5; }\n"),
        t.pie("greet.c", "const char *greet(void) { return \"hello\"; }\n"),
    ];
    let text = |extra: &[&str]| {
        let image = t.path("sized");
        let mut command = driver(&t, "cc");
        command.args(["-pie", "-Wl,--no-fork"]).args(extra).arg("-o").arg(&image).args(&inputs);
        command.env("BALD_CACHE", "0").checked_output();
        let sections = Command::new("readelf").args(["-W", "-S"]).arg(&image).output().unwrap();
        let sections = String::from_utf8_lossy(&sections.stdout).into_owned();
        let row = sections.lines().find(|line| line.contains(" .text ")).expect("no .text");
        let size = row.split(" .text ").nth(1).unwrap().split_whitespace().nth(3).unwrap();
        u64::from_str_radix(size, 16).unwrap()
    };
    let plain = text(&[]);
    assert_eq!(text(&["-Wl,--incremental"]), plain);
    assert!(text(&["-Wl,--incremental", "-Wl,--wrap=nothing"]) > plain);
}

/// The first patch adds its names to `.strtab` where the full link wrote
/// it: nothing a patch keeps follows it in the file.
#[test]
fn the_first_patch_leaves_the_names_where_they_are() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let inputs = [t.pie("main.c", MAIN), t.pie("lib.c", "int value(int x) { return x * 3; }\n")];
    let greet = "const char *greet(void) { return \"hello\"; }\n";
    t.pie("lib.c", &format!("int value(int x) {{ return x * 3; }}\n{greet}"));
    expect_route(link(&t, &inputs, false).1, "full");
    let names = |image: &Path| {
        let sections = Command::new("readelf").args(["-W", "-S"]).arg(image).output().unwrap();
        let sections = String::from_utf8_lossy(&sections.stdout).into_owned();
        let row = sections.lines().find(|line| line.contains(" .strtab ")).expect("no .strtab");
        let mut fields = row.split(" .strtab ").nth(1).unwrap().split_whitespace().skip(2);
        let mut hex = || u64::from_str_radix(fields.next().unwrap(), 16).unwrap();
        (hex(), hex())
    };
    let (at, size) = names(&t.path("out"));
    let added = "int a_function_with_a_name_the_image_lacked(int x) { return x + 4; }\n";
    t.pie(
        "lib.c",
        &format!("{added}int value(int x) {{ return a_function_with_a_name_the_image_lacked(x); }}\n{greet}"),
    );
    relink_and_compare(&t, &inputs, "replace");
    let (now, grown) = names(&t.path("out"));
    assert!(now == at && grown > size, "{at:#x}+{size:#x} became {now:#x}+{grown:#x}");
    let symbols = Command::new("nm").arg(t.path("out")).output().unwrap();
    assert!(String::from_utf8_lossy(&symbols.stdout).contains("a_function_with_a_name_the_image_lacked"));
}

/// The first patch adds its unwind records after the image's, where the
/// full link left room for them, and its entries to the search table where
/// that is: it moved both to have room (most of a million records of a
/// large program, 100 ms of the first patch after every full link), and
/// left the original records a section of their own.
#[test]
fn the_first_patch_leaves_the_unwind_records_where_they_are() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let lib = |extra: &str| {
        format!(
            "#include <execinfo.h>\n#include <stdio.h>\n{extra}\
             __attribute__((noinline)) static int deep(int x) {{\n  void *frames[32];\n  \
             printf(\"frames %d\\n\", backtrace(frames, 32));\n  return x * 3;\n}}\n\
             int value(int x) {{ return deep(x) + 1; }}\nconst char *greet(void) {{ return \"hello\"; }}\n"
        )
    };
    let inputs = initial_link([t.pie("main.c", MAIN), t.pie("lib.c", &lib(""))], &t);
    let sections = |image: &Path| {
        let sections = Command::new("readelf").args(["-W", "-S"]).arg(image).output().unwrap();
        String::from_utf8_lossy(&sections.stdout).into_owned()
    };
    let place = |sections: &str, name: &str| {
        let row = sections.lines().find(|line| line.contains(name)).unwrap_or_else(|| panic!("no{name}"));
        let mut fields = row.split(name).nth(1).unwrap().split_whitespace().skip(1);
        let mut hex = || u64::from_str_radix(fields.next().unwrap(), 16).unwrap();
        (hex(), hex(), hex())
    };
    let before = sections(&t.path("out"));
    for round in 1..=3 {
        let more: String = (0..round).map(|n| format!("int more_{n}(int x) {{ return x + {n}; }}\n")).collect();
        relink_edit(&mut t, &inputs, "lib.c", &lib(&more), "replace");
        let after = sections(&t.path("out"));
        assert!(!after.contains(".bald.eh_frame.orig"), "{after}");
        for (name, grows) in [(" .eh_frame ", true), (" .eh_frame_hdr ", false)] {
            let ((at, offset, size), (now, now_offset, grown)) = (place(&before, name), place(&after, name));
            assert_eq!((at, offset), (now, now_offset), "{name}");
            assert!(if grows { grown > size } else { grown >= size }, "{name}: {size:#x} became {grown:#x}");
        }
    }
}

/// A link that packs its relative relocations (`-z pack-relative-relocs`,
/// which some distributions make every link) is patched as another is: the
/// table (`.relr.dyn`) is written again without the changed objects' old
/// places and with their new ones, in the room the link left after it, and
/// each new place holds the value the loader adds to. Such an image was
/// never patched before.
#[test]
fn packed_relative_relocations_are_re_placed() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    // Under each behaviour: LLD marks the versions only weak imports need,
    // and the one a link requires of the loader for its packed table
    // (`GLIBC_ABI_DT_RELR`) is no import's. An edit that adds an import
    // writes the requirements again.
    for behaviour in ["gnu", "lld"] {
        packed_relocations(behaviour);
    }
}

fn packed_relocations(behaviour: &str) {
    let mut t = TestDir::new();
    let main = "#include <stdio.h>\nint pick(int x);\nextern const char *const names[];\nextern int count;\n\
        static const char *const own[] = {\"one\", \"two\", \"three\"};\n\
        int main(int argc, char **argv) {\n  \
        printf(\"%d %s %s %d\\n\", pick(argc), names[argc % count], own[argc % 3], count);\n  return 0;\n}\n";
    let lib = |count: usize| {
        let names: String = (0..count).map(|n| format!("\"name {n}\", ")).collect();
        let import = if count.is_multiple_of(2) { " + (getppid() > 0)" } else { "" };
        format!(
            "#include <unistd.h>\nint count = {count};\nconst char *const names[] = {{{names}}};\n\
             int add(int x) {{ return x + {count}{import}; }}\nint scale(int x) {{ return x * {count}; }}\n\
             static int (*const table[])(int) = {{add, scale, add}};\n\
             __attribute__((noinline)) int pick(int x) {{ return table[x % 3](x) + {count}; }}\n"
        )
    };
    let inputs = [t.pie("main.c", main), t.pie("lib.c", &lib(3))];
    let link = |t: &TestDir, image: &str| {
        let mut command = pie_command(t, image, &["-Wl,-z,pack-relative-relocs"], &inputs);
        checked_log(command.arg(if behaviour == "lld" { "-fuse-ld=lld" } else { "-fuse-ld=bfd" }))
    };
    let table = |t: &TestDir, image: &str| {
        let sections = Command::new("readelf").args(["-W", "-S"]).arg(t.path(image)).output().unwrap();
        let sections = String::from_utf8_lossy(&sections.stdout).into_owned();
        let row = sections.lines().find(|line| line.contains(" .relr.dyn ")).expect("no .relr.dyn").to_owned();
        row.split(" .relr.dyn ").nth(1).unwrap().split_whitespace().take(3).map(str::to_owned).collect::<Vec<_>>()
    };
    expect_route(link(&t, "out"), "full");
    let placed = table(&t, "out");
    for count in [40, 7, 150, 2] {
        t.pie("lib.c", &lib(count));
        let log = expect_route(link(&t, "out"), "replace");
        link(&t, "fresh");
        for args in [&[][..], &["a", "b"], &["a", "b", "c", "d"]] {
            assert_eq!(stdout(&t.path("out"), args), stdout(&t.path("fresh"), args), "{count}: {log}");
        }
        assert_loads_like(&t.path("out"), &t.path("fresh"));
        // Where the link wrote it, whatever its size has become.
        assert_eq!(table(&t, "out")[..2], placed[..2], "{log}");
    }
}

/// A stride of ten keeps each site even but prevents a bitmap run.
/// The new data fits the data segment's 256 KiB reserve. The 9,000
/// direct entries exceed the small initial table's 64 KiB of extra room.
#[test]
fn exhausted_relr_room_discards_the_patch_before_publication() {
    use std::io::Read as _;

    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.pie("main.c", "#include <stdio.h>\nint pick(void); int main(void) { printf(\"%d\\n\", pick()); }");
    let table = |count: usize| {
        format!(
            ".text\n.globl pick\n.type pick,@function\npick:\n movq .Ltable(%rip), %rax\n movl (%rax), %eax\n ret\n\
             .size pick,.-pick\n.data\n.p2align 3\n.Ltable:\n.rept {count}\n.quad .Lcount\n.short 0\n.endr\n\
             .Lcount:\n.long {count}\n.section .note.GNU-stack,\"\",@progbits\n"
        )
    };
    let inputs = [main, t.object("table.s", &table(4))];
    let link =
        |t: &TestDir, image: &str| checked_log(&mut pie_command(t, image, &["-Wl,-z,pack-relative-relocs"], &inputs));
    expect_route(link(&t, "out"), "full");
    let image = t.path("out");
    assert_eq!(stdout(&image, &[]), "4\n");

    // Keep an independent reader so that the full link publishes a new
    // inode. Any addend writes leaked to the old file remain visible.
    let mut previous = std::fs::File::open(&image).unwrap();
    let before = std::fs::read(&image).unwrap();
    t.object("table.s", &table(2000));
    let log = link(&t, "out");
    assert!(log.contains("the packed relocations' room is full"), "{log}");
    assert_eq!(route(&log), "full", "{log}");
    assert!(!log.contains("replace-plan"), "{log}");
    assert!(!t.path("cache.elf-replace").exists());
    let mut after = Vec::new();
    previous.read_to_end(&mut after).unwrap();
    assert!(before == after, "a refused patch changed the old image");
    link(&t, "fresh");
    assert!(std::fs::read(&image).unwrap() == std::fs::read(t.path("fresh")).unwrap());
    assert_eq!(stdout(&image, &[]), "2000\n");
    expect_route(link(&t, "out"), "null");
}

/// A load through the global offset table that no link relaxes reads the
/// slot the image has for the address: a patch adds none for it, patch
/// after patch, and adds one for an address the table lacks.
#[test]
fn a_load_through_the_table_reads_the_slot_the_image_has() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let probe = |more: &str, after: &str| {
        format!(
            ".text\n.globl probe\n.type probe,@function\nprobe:\n leaq value(%rip), %rax\n{more}\
              cmpq value@GOTPCREL(%rip), %rax\n sete %al\n movzbl %al, %eax\n ret\n.size probe,.-probe\n{after}\
             .section .note.GNU-stack,\"\",@progbits\n"
        )
    };
    let main = "#include <stdio.h>\nint probe(void); int value(int x) { return x; }\n\
                int main(void) { printf(\"%d\\n\", probe()); return 0; }\n";
    let mut t = TestDir::new();
    let inputs = initial_link([t.pie("main.c", main), t.object("probe.s", &probe("", ""))], &t);
    assert_eq!(stdout(&t.path("out"), &[]), "1\n");
    for more in [" nop\n", " nop\n nop\n nop\n", ""] {
        t.object("probe.s", &probe(more, ""));
        let log = relink_and_compare(&t, &inputs, "replace");
        assert!(log.contains("relocated 0 of"), "{log}");
    }
    // The address of a function the edit adds has no slot yet.
    let added = probe(" cmpq added@GOTPCREL(%rip), %rax\n", ".globl added\n.type added,@function\nadded: ret\n");
    t.object("probe.s", &added);
    let log = relink_and_compare(&t, &inputs, "replace");
    assert!(log.contains("relocated 8 of"), "{log}");
}

#[test]
fn replaced_local_symbols_do_not_become_global_definitions() {
    let Some(mut t) = TestDir::x86_64() else { return };
    // Keep property notes consistent with the hand-written assembly inputs.
    let flags = [FLAGS, &["-fcf-protection=none"]].concat();
    let main = t.obj("main.c", MAIN, &flags);
    let hidden = |name: &str, nops: usize| {
        format!(
            ".text\n.local dupe\n.hidden dupe\n.type dupe,@function\n\
         dupe: .rept {nops}\n nop\n.endr\n leal 1(%rdi),%eax; ret\n.size dupe,.-dupe\n\
         .globl {name}\n.type {name},@function\n{name}: .rept 8\n nop\n.endr\n jmp dupe\n\
         .size {name},.-{name}\n.section .note.GNU-stack,\"\",@progbits\n"
        )
    };
    let first = t.object("first.s", &hidden("first", 0));
    let second = t.object("second.s", &hidden("second", 0));
    let lib = |extra: &str, body: &str| {
        format!(
            "int first(int), second(int);\n{extra}\nint value(int x) {{ {body} }}\n\
         const char *greet(void) {{ return \"hi\"; }}\n"
        )
    };
    t.obj("lib.c", &lib("", "return first(x) + second(x);"), &flags);
    let inputs = initial_link([main, t.path("lib.o"), first, second], &t);
    // Replacements must normalize genuine locals just as full links do.
    for name in ["first", "second"] {
        t.object(&format!("{name}.s"), &hidden(name, 512));
        relink_and_compare(&t, &inputs, "replace");
    }
    // Existing duplicate hidden locals do not matter until the edit asks for them.
    t.obj("lib.c", &lib("", "return first(x) + second(x) + first(x + 1) + second(x + 2);"), &flags);
    relink_and_compare(&t, &inputs, "replace");
    t.obj("lib.c", &lib("int dupe(int x) { return x * 3; }", "return dupe(x) + first(x) + second(x);"), &flags);
    relink_and_compare(&t, &inputs, "replace");
}

/// Each source file's local symbols follow its `STT_FILE` entry in
/// `.symtab`, which names the file. A re-placed object's locals stay under
/// its own file name, as in a fresh link, so tools that attribute a local
/// symbol to its source file find the right one.
#[test]
fn replaced_local_symbols_stay_under_their_own_source_file() {
    let Some((mut t, main)) = replacement_main() else { return };
    let a = t.pie(
        "a.c",
        "static int __attribute__((noinline)) helper(int x) { return x * 3; }\n\
         const char *greet(void) { return helper(1) == 3 ? \"hi\" : \"no\"; }\n",
    );
    let b = |nops: usize| {
        format!(
            "static int __attribute__((noinline)) helper(int x) {{\n\
             __asm__ volatile(\".rept {nops}; nop; .endr\"); return x * 7 + 2; }}\n\
             int value(int x) {{ return helper(x); }}\n"
        )
    };
    t.pie("b.c", &b(0));
    let inputs = initial_link([main, a, t.path("b.o")], &t);
    t.pie("b.c", &b(1024));
    let (image, log) = link(&t, &inputs, false);
    assert_runs_like_fresh(&t, &inputs, &log, "replace");
    // The name of the nearest earlier STT_FILE entry of each local `helper`.
    let files = |image: &Path| {
        let symbols = bald_test_support_base::elf_tools::readelf_stdout(&["-sW"], image);
        let table = &symbols[symbols.find("Symbol table '.symtab'").expect(&symbols)..];
        let mut file = String::new();
        let mut files = Vec::new();
        for fields in table.lines().map(|line| line.split_whitespace().collect::<Vec<_>>()) {
            if fields.len() >= 7 && fields[3] == "FILE" {
                file = fields.get(7).map_or_else(String::new, |name| (*name).to_owned());
            } else if fields.len() >= 8 && fields[7] == "helper" && fields[4] == "LOCAL" {
                files.push(file.clone());
            }
        }
        files.sort();
        (files, symbols)
    };
    let (fresh, fresh_table) = files(&t.path("fresh"));
    assert_eq!(fresh.len(), 2, "{fresh_table}");
    assert!(fresh[0].ends_with("a.c") && fresh[1].ends_with("b.c"), "{fresh:?}");
    let (patched, patched_table) = files(&image);
    assert_eq!(patched, fresh, "{patched_table}");
}

/// `--discard-all` lists no input's local symbols, and a re-placed object's
/// locals are no exception.
#[test]
fn a_link_that_discards_locals_lists_none_of_a_replaced_object() {
    let Some((mut t, main)) = replacement_main() else { return };
    let b = |nops: usize| {
        format!(
            "static int __attribute__((noinline)) helper(int x) {{\n\
             __asm__ volatile(\".rept {nops}; nop; .endr\"); return x * 7 + 2; }}\n\
             int value(int x) {{ return helper(x); }} const char *greet(void) {{ return \"hi\"; }}\n"
        )
    };
    t.pie("b.c", &b(0));
    let inputs = [main, t.path("b.o")];
    let relink = |t: &TestDir, image: &str| {
        let log = checked_log(
            pie_command(t, image, &["-Wl,--discard-all"], &inputs).env("BALD_INTERNAL_REPLACE_SPACING", "0"),
        );
        let symbols = bald_test_support_base::elf_tools::readelf_stdout(&["-sW"], &t.path(image));
        (log, symbols)
    };
    expect_route(relink(&t, "out").0, "full");
    t.pie("b.c", &b(1024));
    let (log, symbols) = relink(&t, "out");
    expect_route(log, "replace");
    let (_, fresh) = relink(&t, "fresh");
    assert!(!fresh.contains(" helper"), "{fresh}");
    assert!(!symbols.contains(" helper"), "{symbols}");
    assert_eq!(stdout(&t.path("out"), &[]), stdout(&t.path("fresh"), &[]));
}

/// `-z unique-symbol` numbers the locals of a name over all the objects,
/// which an edit of one may number again.
#[test]
fn numbered_local_symbols_keep_their_numbers_after_an_edit() {
    let Some((mut t, main)) = replacement_main() else { return };
    let helper = "static int __attribute__((noinline)) helper(int x)";
    let b = |body: &str| {
        format!(
            "int other(int); {helper} {{ {body} return x * 7 + 2; }}\n\
             int value(int x) {{ return helper(x) + other(x); }} const char *greet(void) {{ return \"hi\"; }}\n"
        )
    };
    let other = t.pie("c.c", &format!("{helper} {{ return x + 9; }}\nint other(int x) {{ return helper(x); }}\n"));
    let inputs = [main, t.pie("b.c", &b("")), other];
    let helpers = |t: &TestDir, image: &str| {
        let mut command = pie_command(t, image, &["-Wl,-z,unique-symbol"], &inputs);
        checked_log(command.env("BALD_INTERNAL_REPLACE_SPACING", "0"));
        let symbols = bald_test_support_base::elf_tools::readelf_stdout(&["-sW"], &t.path(image));
        let names = symbols.lines().filter_map(|line| line.split_whitespace().nth(7));
        let mut names: Vec<_> = names.filter(|name| name.starts_with("helper")).map(str::to_owned).collect();
        names.sort();
        names
    };
    assert_eq!(helpers(&t, "out"), ["helper.0", "helper.1"]);
    t.pie("b.c", &b("for (int i = 0; i < x; i++) __asm__ volatile(\"nop\");"));
    assert_eq!(helpers(&t, "out"), helpers(&t, "fresh"));
}

/// `--discard-none` lists assembler labels too, also those of an edited object.
#[test]
fn a_link_that_discards_nothing_lists_the_labels_of_an_edited_object() {
    let Some((mut t, main)) = replacement_main() else { return };
    let b = |nops: usize| {
        format!(
            "int value(int x) {{ __asm__ volatile(\".Lkept: .rept {nops}; nop; .endr\"); return x * 5; }}\n\
             const char *greet(void) {{ return \"hi\"; }}\n"
        )
    };
    let flags: Vec<&str> = FLAGS.iter().copied().chain(["-Wa,-L"]).collect();
    let inputs = [main, t.obj("b.c", &b(1), &flags)];
    let listed = |t: &TestDir, image: &str| {
        let mut command = pie_command(t, image, &["-Wl,--discard-none"], &inputs);
        checked_log(command.env("BALD_INTERNAL_REPLACE_SPACING", "0"));
        bald_test_support_base::elf_tools::readelf_stdout(&["-sW"], &t.path(image)).contains(" .Lkept")
    };
    assert!(listed(&t, "out"));
    t.obj("b.c", &b(1024), &flags);
    assert!(listed(&t, "out") && listed(&t, "fresh"));
    assert_eq!(stdout(&t.path("out"), &[]), stdout(&t.path("fresh"), &[]));
}

/// A static image exports nothing, so `--export-dynamic` keeps no unused
/// function of an edited object either.
#[test]
fn a_static_link_that_exports_drops_unused_functions_after_an_edit() {
    let Some((mut t, main)) = replacement_main() else { return };
    let b = |body: &str| {
        format!(
            "int unused_one(int x) {{ return x * 3; }}\n\
             int value(int x) {{ {body} return x * 5; }} const char *greet(void) {{ return \"hi\"; }}\n"
        )
    };
    let inputs = [main, t.pie("b.c", &b(""))];
    let kept = |t: &TestDir, image: &str| {
        let mut command = incremental_driver(t, "cc", &["-static", "-no-pie"], "out", image);
        command.args(["-Wl,--gc-sections", "-Wl,--export-dynamic"]).args(&inputs);
        checked_log(command.env("BALD_INTERNAL_REPLACE_SPACING", "0"));
        bald_test_support_base::elf_tools::readelf_stdout(&["-sW"], &t.path(image)).contains(" unused_one")
    };
    assert!(!kept(&t, "out"));
    t.pie("b.c", &b("for (int i = 0; i < x; i++) __asm__ volatile(\"nop\");"));
    assert!(!kept(&t, "out") && !kept(&t, "fresh"));
    assert_eq!(stdout(&t.path("out"), &[]), stdout(&t.path("fresh"), &[]));
}

#[test]
fn repeated_hidden_global_replacements_keep_one_current_definition() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.pie("main.c",
        "#include <stdio.h>\nint value(int), hidden_value(int);\nconst char *greet(void);\n\
         int main(int argc, char **argv) { printf(\"%s %d %d\\n\", greet(), value(argc), hidden_value(argc)); return 0; }\n");
    let lib = |nops: usize| {
        format!(
            "__attribute__((visibility(\"hidden\"),noinline)) int hidden_value(int x) {{\n\
         __asm__ volatile(\".rept {nops}; nop; .endr\"); return x * 3 + 1; }}\n\
         int value(int x) {{ return hidden_value(x); }}\n\
         const char *greet(void) {{ return \"hi\"; }}\n"
        )
    };
    let inputs = initial_link([main, t.pie("lib.c", &lib(0))], &t);
    for nops in [512, 1024, 1536] {
        relink_edit(&mut t, &inputs, "lib.c", &lib(nops), "replace");
        assert_eq!(stdout(&t.path("out"), &[]), "hi 4 4\n");
        let metadata = |image: &str| {
            let table = bald_test_support_base::elf_tools::readelf_stdout(&["--syms", "-W"], &t.path(image));
            let names: Vec<_> = table.lines().filter(|line| line.ends_with(" hidden_value")).collect();
            assert_eq!(names.len(), 1, "{image}: {table}");
            let fields: Vec<_> = names[0].split_whitespace().collect();
            assert_eq!(fields[3], "FUNC", "{image}: {table}");
            assert_eq!(fields[4], "LOCAL", "{image}: {table}");
            assert_ne!(fields[6], "UND", "{image}: {table}");
            fields[2..6].iter().map(|field| (*field).to_owned()).collect::<Vec<_>>()
        };
        // Calls localize hidden globals: GNU clears visibility, LLD keeps it.
        // The current body size and metadata must agree with the fresh link too.
        assert_eq!(metadata("out"), metadata("fresh"));
    }
}

/// `.symtab` is not loaded: its size is no end of a range from address 0. In
/// a program with more symbols than bytes before its code, it was taken for a
/// table around the code, and every edit that moved a function linked in full.
#[test]
fn many_symbols_leave_edits_re_placed() {
    let Some((mut t, main)) = replacement_main() else { return };
    let symbols: String = (0..8000).map(|i| format!("asm(\".globl s{i}\\n.set s{i}, {i}\");\n")).collect();
    let names = t.pie("names.c", &symbols);
    let value = |body: &str| format!("int value(int x) {{ return {body}; }}\n{GREET}");
    let lib = t.pie("lib.c", &value("x * 5"));
    let inputs = initial_link([main, names, lib], &t);
    let edit = value("x * 5 + (x > 3 ? x * x : 7) + x / 3 + x % 7");
    relink_edit(&mut t, &inputs, "lib.c", &edit, "replace");
}

#[test]
fn edits_that_change_shape_are_re_placed() {
    let Some((mut t, main)) = replacement_main() else { return };
    let edits = [
        // Grows past its slot, so it moves; a new static function calls
        // existing imports, walks its own frames, and returns a new string.
        r#"#include <stdio.h>
#include <execinfo.h>
__attribute__((noinline)) static int deep(int x) {
    void *frames[32];
    printf("frames %d\n", backtrace(frames, 32));
    puts("deep");
    return x * 7;
}
int value(int x) { return deep(x) + 1; }
const char *greet(void) { return "hello there"; }
"#,
        // A pointer table needs new relative relocations, and a counter
        // lives in new writable data.
        r#"#include <stdio.h>
static const char *const names[] = {"zero", "one", "two", "three", "four"};
static int calls;
__attribute__((noinline)) static int deep(int x) {
    calls++;
    printf("name %s calls %d\n", names[x % 5], calls);
    return x * 9;
}
int value(int x) { return deep(x) + deep(x + 1); }
const char *greet(void) { return names[2]; }
"#,
        "int value(int x) { return x * 3 + 1; }\nconst char *greet(void) { return \"hello\"; }\n",
    ];
    let lib = t.pie("lib.c", edits[2]);
    let inputs = initial_link([main, lib], &t);
    for edit in edits.iter().cycle().take(5) {
        relink_edit(&mut t, &inputs, "lib.c", edit, "replace");
    }
    // Nothing changed: the patched output is the cached one.
    relink_and_compare(&t, &inputs, "null");
}

#[test]
fn edits_a_re_placing_patch_cannot_place_link_in_full() {
    let Some((mut t, main)) = replacement_main() else { return };
    let spare = "__attribute__((noinline)) int spare(int x) { return x; }\n";
    let base = format!("{spare}int value(int x) {{ return spare(x) + 1; }}\n{GREET}");
    let lib = t.pie("lib.c", &base);
    let inputs = initial_link([main, lib], &t);
    let debug = [FLAGS, &["-g"]].concat();
    // Shape changes may re-place, an import that comes and goes with them.
    for (edit, flags, verdict) in [
        // A global nothing else uses goes away.
        (format!("int value(int x) {{ return x + 2; }}\n{GREET}"), FLAGS, "replace"),
        (base.clone(), FLAGS, "replace"),
        // A new import is added to the image's dynamic symbols.
        (
            format!(
                "#include <stdlib.h>\n{spare}int value(int x) {{ return spare(x) + (getenv(\"BALD_UNSET\") != 0); }}\n{GREET}"
            ),
            FLAGS,
            "replace",
        ),
        // Returning to the base removes the last reference to getenv:
        // an import a patch added, which a patch takes out again.
        (base.clone(), FLAGS, "replace"),
        // An image without debug sections has none to add to; one with
        // them empties the units that go.
        (base.clone(), &debug[..], "full"),
        (base.clone(), FLAGS, "replace"),
    ] {
        t.obj("lib.c", &edit, flags);
        relink_and_compare(&t, &inputs, verdict);
    }
}

#[test]
fn unchanged_boundary_references_still_require_full_links() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.pie("main.c",
        "#include <stdio.h>\nextern char _end[], __bss_start[];\nint value(int);\nint main(int argc, char **argv) { printf(\"%ld %d\\n\", _end - __bss_start, value(argc)); }\n");
    let body = |size| {
        format!(
            "static volatile char bytes[{size}];\nint value(int x) {{ bytes[x] = x; return bytes[x] + sizeof bytes; }}\n"
        )
    };
    let lib = t.pie("lib.c", &body(32));
    let inputs = [main, lib];
    link(&t, &inputs, false);
    t.pie("lib.c", &body(160));
    relink_reporting(&t, &inputs, "full", "is bound in unchanged code");
}

#[test]
fn an_unchanged_object_can_keep_an_import_the_edit_stops_using() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.pie("main.c",
        "#include <stdio.h>\n#include <stdlib.h>\nint value(int);\nint main(int argc, char **argv) { printf(\"%d %d\\n\", getenv(\"BALD_UNSET\") != 0, value(argc)); }\n");
    let lib = t.pie("lib.c", "#include <stdlib.h>\nint value(int x) { return x + (getenv(\"BALD_UNSET\") != 0); }\n");
    let inputs = [main, lib];
    link(&t, &inputs, false);
    relink_edit(&mut t, &inputs, "lib.c", "int value(int x) { return x * 7 + 3; }\n", "replace");
}

/// What gdb says at a breakpoint on line `line` of `lib.c`.
fn gdb(image: &Path, line: usize) -> String {
    let out = Command::new("gdb")
        .args(["-batch", "-nx", "-ex", &format!("break lib.c:{line}"), "-ex", "run"])
        .args(["-ex", "bt", "-ex", "info functions deep", "-ex", "info functions value"])
        .arg(image)
        .env("DEBUGINFOD_URLS", "")
        .output()
        .unwrap();
    String::from_utf8_lossy(&out.stdout).into_owned()
}

#[test]
fn edits_with_debug_information_are_re_placed() {
    if !elf_x86_64_host() || Command::new("gdb").arg("--version").output().is_err() {
        eprintln!("skipping: needs gdb and an x86-64 host");
        return;
    }
    let mut t = TestDir::new();
    let flags = [FLAGS, &["-g"]].concat();
    let main = t.obj("main.c", MAIN, &flags);
    let edits = [
        "int value(int x) { return x * 3 + 1; }\nconst char *greet(void) { return \"hello\"; }\n",
        r#"#include <stdio.h>
__attribute__((noinline)) static int deep(int x) {
    printf("deep %d\n", x);
    return x * 7;
}


int value(int x) {
    return deep(x) + 1;
}
const char *greet(void) { return "hello there"; }
"#,
    ];
    let lib = t.obj("lib.c", edits[0], &flags);
    let inputs = initial_link([main, lib], &t);
    for (n, edit) in edits.iter().cycle().take(4).enumerate().skip(1) {
        t.obj("lib.c", edit, &flags);
        let (image, log) = link(&t, &inputs, false);
        assert_runs_like_fresh(&t, &inputs, &log, "replace");
        // A debugger sees the edit's functions and lines, once each.
        let lines: Vec<&str> = edit.lines().collect();
        let start = lines.iter().position(|l| l.starts_with("int value")).unwrap();
        let line = start + lines[start..].iter().position(|l| l.contains("return")).unwrap() + 1;
        let seen = gdb(&image, line);
        assert!(seen.contains("#0  value (x="), "{n}: {seen}");
        assert!(seen.contains(&format!("lib.c:{line}\n")), "{n}: {seen}");
        assert!(seen.contains("in main"), "{n}: {seen}");
        assert_eq!(seen.matches("int value(int);").count(), 1, "{n}: {seen}");
        assert_eq!(seen.contains("static int deep"), n % 2 == 1, "{n}: {seen}");
        // Its DWARF is as sound as a fresh link's.
        let errors = |image: &Path| {
            let dump = Command::new("llvm-dwarfdump").arg("--verify").arg(image).output();
            dump.map(|d| String::from_utf8_lossy(&d.stdout).matches("error:").count())
        };
        if let (Ok(patched), Ok(fresh)) = (errors(&image), errors(&t.path("fresh"))) {
            assert_eq!(patched, fresh, "{n}");
        }
    }
}

#[test]
fn a_new_global_another_changed_object_calls_is_kept() {
    let Some((mut t, main)) = replacement_main() else { return };
    let lib = t.pie("lib.c", &format!("int value(int x) {{ return x; }}\n{GREET}"));
    let helper = t.pie("helper.c", "int unused(void) { return 0; }\n");
    let inputs = initial_link([main, lib, helper], &t);
    // One edit: the helper gains a function nothing else in it uses, which
    // the other object now calls.
    t.pie("helper.c", "int unused(void) { return 0; }\nint twice(int x) { return 2 * x; }\n");
    t.pie("lib.c", &format!("int twice(int);\nint value(int x) {{ return twice(x) + 1; }}\n{GREET}"));
    relink_and_compare(&t, &inputs, "replace");
}

#[test]
fn names_keep_their_addresses_across_changed_objects() {
    let Some(mut t) = TestDir::x86_64() else { return };
    // `main` calls `value` through a pointer it keeps, and directly.
    let main = t.pie("main.c",
        "#include <stdio.h>\nint value(int);\nint bump(void);\nconst char *greet(void);\nint (*kept)(int) = value;\n\
         int main(int c, char **v) { bump(); printf(\"%s %d %d\\n\", greet(), value(c), kept(c) + (kept == value)); return 0; }\n");
    let value = "int value(int x) { return x * 5; }\n";
    let lib = t.pie("lib.c", &format!("{value}{GREET}"));
    let other = t.pie("other.c", "int other(void) { return 1; }\n");
    // `helper` is unused until an edit calls it, so a full link drops it;
    // it shares a counter with a function the image has.
    let unused = t.pie(
        "unused.c",
        "static int counter;\nint bump(void) { return ++counter; }\nint helper(int x) { return x - 3 + counter; }\n",
    );
    let inputs = initial_link([main, lib, other, unused], &t);
    // `value` moves from one changed object to another.
    t.pie("lib.c", GREET);
    relink_edit(&mut t, &inputs, "other.c", &format!("int other(void) {{ return 1; }}\n{value}"), "replace");
    // A changed object calls what an unchanged one defines and nothing used.
    t.pie("lib.c", "int helper(int);\nconst char *greet(void) { return helper(2) ? \"counted\" : \"not counted\"; }\n");
    relink_and_compare(&t, &inputs, "replace");
}

/// An rlib's codegen units come and go as rustc partitions a crate: a
/// function moves from a unit that goes to one that comes, and another unit
/// starts calling a function in a unit the link had not selected.
#[test]
fn rlib_members_that_come_and_go_are_re_placed() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.pie(
        "main.c",
        "#include <stdio.h>\nint f(int);\nint g(int);\nint (*kept)(int) = f;\n\
         int main(int c, char **v) { printf(\"%d %d %d\\n\", f(c), g(c), kept(c) + (kept == f)); return 0; }\n",
    );
    rlib_metadata(&mut t);
    let archive = t.path("libcrate.rlib");
    let pack = |t: &TestDir, members: &[&str]| {
        repack_rlib(t, &archive, members.iter().map(|member| t.path(member)), "pack the rlib");
    };
    t.pie("a.c", "int f(int x) { return x * 5; }\n");
    t.pie("b.c", "int g(int x) { return x + 7; }\n");
    pack(&t, &["a.o", "b.o"]);
    let inputs = initial_link([main, archive.clone()], &t);
    // `f` moves to a new unit, its body edited.
    t.pie("c.c", "int f(int x) { return x * 6 + 1; }\n");
    pack(&t, &["b.o", "c.o"]);
    relink_and_compare(&t, &inputs, "replace");
    // `g` calls a function only a new unit defines.
    t.pie("b.c", "int h(int);\nint g(int x) { return h(x) + 7; }\n");
    t.pie("d.c", "int h(int x) { return x * x; }\n");
    pack(&t, &["b.o", "c.o", "d.o"]);
    relink_and_compare(&t, &inputs, "replace");
}

/// A full link carries the patch records of the rlib members the last full
/// link read as they are, renamed for a new session or in an archive not
/// rebuilt, to its own layout, past patches and null links between them:
/// later edits of each are patched as after any full link.
#[test]
fn a_full_link_carries_unchanged_members_records_to_its_layout() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.pie(
        "main.c",
        "#include <stdio.h>\nint f(int);\nint g(int);\nint h(int);\n\
         int main(int c, char **v) { printf(\"%d %d %d\\n\", f(c), g(c), h(c)); return 0; }\n",
    );
    rlib_metadata(&mut t);
    let (edited, kept) = (t.path("libedited.rlib"), t.path("libkept.rlib"));
    // A session's build of `archive`: its units, named for the session.
    let pack = |t: &TestDir, archive: &Path, units: &[(&str, &str)], session: &str| {
        let directory = t.path(session);
        std::fs::create_dir_all(&directory).unwrap();
        let members = units.iter().map(|(unit, object)| {
            let member = directory.join(format!("crate-0123456789abcdef.{unit}.{session}.rcgu.o"));
            std::fs::copy(t.path(object), &member).unwrap();
            member
        });
        repack_rlib(t, archive, members, "pack the rlib");
    };
    t.pie("h.c", "int h(int x) { return x - 3; }\n");
    pack(&t, &kept, &[("hunit", "h.o")], "kkkkkkk");
    let build = |t: &mut TestDir, f: &str, g: &str, session: &str| {
        t.pie("f.c", &format!("int f(int x) {{ return {f}; }}\n"));
        t.pie("g.c", &format!("int g(int x) {{ return {g}; }}\n"));
        pack(t, &edited, &[("funit", "f.o"), ("gunit", "g.o")], session);
    };
    build(&mut t, "x * 5", "x + 7", "aaaaaaa");
    let inputs = [main, edited.clone(), kept.clone()];
    // Spaced as a build's links are: a lost patch's record is heeded.
    expect_route(spaced_relink(&t, &inputs), "full");
    // A patch, and a rebuild that changes nothing, between the full links:
    // what they did not rewrite of the cache is carried all the same.
    build(&mut t, "x * 5 + 2", "x + 7", "eeeeeee");
    let log = spaced_relink(&t, &inputs);
    assert_runs_like_fresh(&t, &inputs, &log, "replace");
    build(&mut t, "x * 5 + 2", "x + 7", "fffffff");
    let log = spaced_relink(&t, &inputs);
    assert_runs_like_fresh(&t, &inputs, &log, "null");
    // `g` grows, in another session's rebuild; no patch is tried for an
    // edit as large (the record of a lost patch of 1 KiB): a full link,
    // which carries the records of the members it read as they are.
    write_refusals(&t, &[0, 0, 1000, 1, 0, 0]);
    build(&mut t, "x * 5 + 2", "x * x + 7 * (x > 2 ? x : 1)", "bbbbbbb");
    let log = spaced_relink(&t, &inputs);
    assert_runs_like_fresh(&t, &inputs, &log, "full");
    std::fs::remove_file(t.path("cache.elf-refused")).unwrap();
    // Each unit's edit is then patched, as after any full link.
    build(&mut t, "x * 6 + 1", "x * x + 7 * (x > 2 ? x : 1)", "ccccccc");
    let log = spaced_relink(&t, &inputs);
    assert_runs_like_fresh(&t, &inputs, &log, "replace");
    t.pie("h.c", "int h(int x) { return x - 4; }\n");
    pack(&t, &kept, &[("hunit", "h.o")], "ddddddd");
    let log = spaced_relink(&t, &inputs);
    assert_runs_like_fresh(&t, &inputs, &log, "replace");
}

#[test]
fn rebuilt_archives_keep_identically_named_units_separate() {
    let Some((mut t, main)) = replacement_main() else { return };
    rlib_metadata(&mut t);
    let archives = [t.path("libfirst.rlib"), t.path("libsecond.rlib")];
    let inputs = [main, archives[0].clone(), archives[1].clone()];
    for (edit, session) in ["aaaaaaa", "bbbbbbb", "ccccccc"].iter().enumerate() {
        t.pie("first.c", &format!("int value(int x) {{ return x * {} + 1; }}\n", edit + 3));
        t.pie("second.c", &format!("const char *greet(void) {{ return \"edit {edit}\"; }}\n"));
        for (index, source) in ["first.o", "second.o"].iter().enumerate() {
            let directory = t.path(&format!("archive{index}"));
            std::fs::create_dir_all(&directory).unwrap();
            // Both archives deliberately use the same codegen-unit name.
            // Move one definition out of that unit and then back. Removal
            // must retain the other archive's identically named unit.
            let unit = if index == 0 && edit == 1 { "moved" } else { "unit" };
            let member = directory.join(format!("crate-hash.{unit}.{session}.rcgu.o"));
            std::fs::copy(t.path(source), &member).unwrap();
            repack_rlib(&t, &archives[index], [member], "pack renamed archive unit");
        }
        relink_and_compare(&t, &inputs, if edit == 0 { "full" } else { "replace" });
    }
}

/// Rebuild the same two-member archive. The first program only uses
/// lib.o, while the second also selects the unchanged other.o.
fn archive_edits(t: &mut TestDir, pack: &str, main: PathBuf, check: impl Fn(usize, &str)) {
    t.pie("other.c", "int other(int x) { return x - 1; }\n");
    let archive = t.path("liblib.a");
    let inputs = [main, archive.clone()];
    for (n, body) in ["x * 3 + 1", "x * 5 + 2 + (x > 1 ? 7 : 0)", "x * 3 + 1"].iter().enumerate() {
        let lib = format!(
            "#include <stdio.h>\nint value(int x) {{ printf(\"v\\n\"); return {body}; }}\n\
             const char *greet(void) {{ return \"hey {n}\"; }}\n"
        );
        t.pie("lib.c", &lib);
        let _ = std::fs::remove_file(&archive);
        let members = [t.path("lib.o"), t.path("other.o")];
        output_ok(Command::new("ar").arg(pack).arg(&archive).args(members), "pack archive");
        let log = relink_and_compare(t, &inputs, if n == 0 { "full" } else { "replace" });
        check(n, &log);
    }
}

#[test]
fn edited_archive_members_are_re_placed() {
    let Some((mut t, main)) = replacement_main() else { return };
    archive_edits(&mut t, "rcs", main, |_, _| {});
}

/// A build that packs thin archives writes the archive again after each edit
/// of a member, which is a file of its own.
#[test]
fn edited_members_of_thin_archives_are_re_placed() {
    let Some((mut t, main)) = replacement_main() else { return };
    archive_edits(&mut t, "rcsT", main, |_, _| {});
}

/// A codegen unit a re-placing patch added has no record of its names in
/// the cache, only the manifest's note. When data it points at moves, it is
/// laid out again too, as any unchanged reader of moved data is.
#[test]
fn a_unit_a_patch_added_follows_data_that_moves() {
    let Some(t) = TestDir::x86_64() else { return };
    // One data section for each unit, which grows as a whole.
    let build = |session: &str, units: &[(&str, &str)]| -> Vec<PathBuf> {
        let mut inputs = Vec::new();
        for (unit, source) in units {
            let src = t.path(&format!("{unit}.c"));
            std::fs::write(&src, source).unwrap();
            let object = t.path(&format!("prog-0123456789abcdef.{unit}.{session}.rcgu.o"));
            output_ok(Command::new("cc").args(["-O0", "-fPIE", "-c", "-o"]).arg(&object).arg(&src), "compile");
            inputs.push(object);
        }
        inputs
    };
    let main = ("main", "void fa(void);\nvoid fc(void);\nint main(void) { fa(); fc(); return 0; }\n");
    let a = |more: &str, fc: &str| {
        format!(
            "#include <stdio.h>\nlong g8 = 100;\n{more}\
             void fa(void) {{ printf(\"g8 %ld\\n\", g8); puts(\"a\"); g8 += 1; }}\n{fc}"
        )
    };
    let first = a("", "void fc(void) { puts(\"no c\"); }\n");
    let inputs = build("aaaaaaa", &[main, ("unita", &first)]);
    expect_route(link(&t, &inputs, false).1, "full");
    // `fc` moves to a unit that is new, which holds g8's address.
    let c = (
        "unitc",
        "#include <stdio.h>\nextern long g8;\nconst long *g25 = &g8;\n\
                       void fc(void) { printf(\"g25 %ld\\n\", *g25); }\n",
    );
    let inputs = build("bbbbbbb", &[main, ("unita", &a("", "")), c]);
    relink_and_compare(&t, &inputs, "replace");
    // g8's section grows, and moves.
    let grown = a("long more[3] = {1, 2, 3};\n", "");
    let inputs = build("ccccccc", &[main, ("unita", &grown), c]);
    relink_and_compare(&t, &inputs, "replace");
}

/// rustc can list its rlibs in another order. Where none of the moved ones
/// shares a name with another, each resolves as it did and the relink is
/// re-placed; where two add to one ordered section, as two initializers
/// do, their parts change order, and the relink is linked in full.
#[test]
fn rlibs_that_change_order_keep_their_initializers_in_link_order() {
    let Some(mut t) = TestDir::x86_64() else { return };
    rlib_metadata(&mut t);
    let main = |n: i32| format!("{MAIN}int unused{n}(void) {{ return {n}; }}\n");
    let rlibs = [t.path("libfirst.rlib"), t.path("libsecond.rlib")];
    for (ctors, verdict) in [(false, "replace"), (true, "full")] {
        let _ = std::fs::remove_file(t.path("cache"));
        let ctor = |word: &str| {
            if ctors {
                format!(
                    "#include <stdio.h>\n__attribute__((constructor)) static void init(void) {{ puts(\"{word}\"); }}\n"
                )
            } else {
                String::new()
            }
        };
        let first = t.pie("first.c", &format!("{}int value(int x) {{ return x * 3; }}\n", ctor("first")));
        let second = t.pie("second.c", &format!("{}const char *greet(void) {{ return \"hi\"; }}\n", ctor("second")));
        repack_rlib(&t, &rlibs[0], [first], "pack the first rlib");
        repack_rlib(&t, &rlibs[1], [second], "pack the second rlib");
        let inputs = rcgu_build(&mut t, "aaaaaaa", &[("main", &main(1))]);
        let ordered = |a: usize, b: usize| [inputs[0].clone(), rlibs[a].clone(), rlibs[b].clone()];
        expect_route(link(&t, &ordered(0, 1), false).1, "full");
        let inputs = rcgu_build(&mut t, "bbbbbbb", &[("main", &main(2))]);
        let ordered = [inputs[0].clone(), rlibs[1].clone(), rlibs[0].clone()];
        relink_and_compare(&t, &ordered, verdict);
    }
}

/// A binary crate's codegen units are direct inputs, renamed on every build
/// (`crate-hash.unit.session.rcgu.o`): rustc adds a unit, then drops one,
/// changing the command line, and each relink is re-placed.
#[test]
fn a_binary_crates_codegen_units_come_and_go() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = "#include <stdio.h>\nint f(int);\nint g(int);\n\
                int main(int c, char **v) { printf(\"%d %d\\n\", f(c), g(c)); return 0; }\n";
    let main = ("main", main);
    let a = ("unita", "int f(int x) { return x * 5; }\n");
    let b = ("unitb", "int g(int x) { return x + 7; }\n");
    let inputs = rcgu_build(&mut t, "aaaaaaa", &[main, a, b]);
    expect_route(link(&t, &inputs, false).1, "full");
    // `g` calls a function in a unit that is new.
    let b = ("unitb", "int h(int);\nint g(int x) { return h(x) + 7; }\n");
    let c = ("unitc", "int h(int x) { return x * x; }\n");
    let inputs = rcgu_build(&mut t, "bbbbbbb", &[main, a, b, c]);
    relink_and_compare(&t, &inputs, "replace");
    // `f` moves into another unit, and its own unit goes.
    let c = ("unitc", "int h(int x) { return x * x; }\nint f(int x) { return x * 6 + 1; }\n");
    let inputs = rcgu_build(&mut t, "ccccccc", &[main, b, c]);
    relink_and_compare(&t, &inputs, "replace");
    // The cache follows: a later rebuild renames every unit again.
    let b = ("unitb", "int h(int);\nint g(int x) { return h(x) + 9; }\n");
    let inputs = rcgu_build(&mut t, "ddddddd", &[main, b, c]);
    relink_and_compare(&t, &inputs, "replace");
    // One unit comes as another goes. The list is as long as it was, but
    // pairing it with the old one by position would take the unit that came
    // for an edit of its neighbour, and the neighbour for the unit that went.
    let a = ("unita", "int h(int x) { return x * x + 1; }\nint f(int x) { return x * 6 + 2; }\n");
    let inputs = rcgu_build(&mut t, "eeeeeee", &[main, a, b]);
    relink_reporting(&t, &inputs, "replace", "after ManifestRejected");
}

/// An edit drops the last call to a function of a codegen unit rustc
/// renamed with the rest of the session's: what a full link drops with it
/// is read from the unit where it is now. Its unwind records go too: the
/// unit is laid out again without it.
#[test]
fn a_renamed_units_function_loses_its_last_use() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = "#include <stdio.h>\nint f(int);\nint main(int c, char **v) { printf(\"%d\\n\", f(c)); return 0; }\n";
    let helper = "int helper(int x) { return x * 3; }\nint other(int x) { return x - 1; }\n";
    let inputs = rcgu_build(
        &mut t,
        "aaaaaaa",
        &[("main", main), ("unita", helper), ("unitb", "int helper(int);\nint f(int x) { return helper(x) + 1; }\n")],
    );
    expect_route(link(&t, &inputs, false).1, "full");
    let inputs = rcgu_build(
        &mut t,
        "bbbbbbb",
        &[("main", main), ("unita", helper), ("unitb", "int f(int x) { return x + 2; }\n")],
    );
    relink_without(&t, &inputs, "replace", "is not told");
}

/// A codegen unit comes while a library in rustc's temporary directory moves with it. Without a
/// soname, the library's path is its name in `DT_NEEDED`, so a patch cannot keep the old one.
#[test]
fn a_moved_library_without_a_soname_is_linked_in_full_beside_new_units() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = ("main", "int g(int);\nint f(int);\nint main(int c, char **v) { return f(c) + g(c) - 13; }\n");
    let a = ("unita", "int lib(void);\nint f(int x) { return x * 5 + lib(); }\nint g(int x) { return x + 4; }\n");
    let edited = ("unita", "int lib(void);\nint f(int x) { return x * 5 + lib(); }\n");
    let b = ("unitb", "int g(int x) { return x + 4; }\n");
    let source = t.path("lib.c");
    std::fs::write(&source, "int lib(void) { return 3; }\n").unwrap();
    let library = |t: &TestDir, session: &str| {
        std::fs::create_dir(t.path(session)).unwrap();
        let library = t.path(session).join("libx.so");
        output_ok(Command::new("gcc").args(["-shared", "-fPIC", "-o"]).arg(&library).arg(&source), "gcc");
        library
    };
    let mut inputs = rcgu_build(&mut t, "aaaaaaa", &[main, a]);
    inputs.push(library(&t, "rustcAAAAAA"));
    expect_route(link(&t, &inputs, false).1, "full");
    let mut inputs = rcgu_build(&mut t, "bbbbbbb", &[main, edited, b]);
    std::fs::remove_dir_all(t.path("rustcAAAAAA")).unwrap();
    inputs.push(library(&t, "rustcBBBBBB"));
    let log = expect_route(link(&t, &inputs, false).1, "full");
    assert!(log.contains("the name of a renamed input can reach the output"), "{log}");
    assert_eq!(stdout(&t.path("out"), &[]), "");
}

/// The same library where no unit comes or goes: every input keeps its place, and an edit that
/// grows another object is one a patch would lay out again.
#[test]
fn a_renamed_library_without_a_soname_is_linked_in_full_with_an_edit() {
    let Some((mut t, main)) = replacement_main() else { return };
    let source = t.path("named.c");
    std::fs::write(&source, "int named(void) { return 3; }\n").unwrap();
    let library = |t: &TestDir, name: &str| {
        let library = t.path(name);
        output_ok(Command::new("gcc").args(["-shared", "-fPIC", "-o"]).arg(&library).arg(&source), "gcc");
        library
    };
    let object = t.pie("lib.c", &growing_library("", 0, "hi"));
    let inputs = [main.clone(), object.clone(), library(&t, "libx1.so")];
    expect_route(link(&t, &inputs, false).1, "full");
    std::fs::remove_file(t.path("libx1.so")).unwrap();
    t.pie("lib.c", &growing_library("", 2, "hello"));
    let inputs = [main, object, library(&t, "libx2.so")];
    let log = expect_route(link(&t, &inputs, false).1, "full");
    assert!(log.contains("the name of a renamed input can reach the output"), "{log}");
    assert!(stdout(&t.path("out"), &[]).starts_with("hello"));
}

/// A move of the library alone, after a patch that laid an object out again. The library is too large
/// for the proof of an edit in place, so the one for objects laid out again is the first to read it.
/// Only a link that forks records the hash of such a file, so these do.
#[test]
fn a_renamed_large_library_without_a_soname_is_linked_in_full_after_a_patch() {
    let Some((mut t, main)) = replacement_main() else { return };
    let source = t.path("named.c");
    std::fs::write(&source, "int named(void) { return 3; }\n").unwrap();
    let before = t.path("libx1.so");
    output_ok(Command::new("gcc").args(["-shared", "-fPIC", "-o"]).arg(&before).arg(&source), "gcc");
    std::fs::File::options().write(true).open(&before).unwrap().set_len(65 << 20).unwrap();
    let object = t.pie("lib.c", &growing_library("", 0, "hi"));
    // Times that could still change make the library an edit.
    let settle = || std::thread::sleep(std::time::Duration::from_millis(100));
    settle();
    let relink = |t: &TestDir, inputs: &[PathBuf]| {
        let mut command = pie_command(t, "out", &["-Wl,--fork"], inputs);
        let log = checked_log(command.env("BALD_INTERNAL_REPLACE_SPACING", "0"));
        // A link waits for the last one to save its cache only as long as the output is worth. An
        // unoptimized build takes longer to hash the library.
        let _ = bald_teardown_marker::wait_up_to(&t.path("cache"), std::time::Duration::from_secs(60));
        log
    };
    let inputs = [main.clone(), object.clone(), before.clone()];
    expect_route(relink(&t, &inputs), "full");
    t.pie("lib.c", &growing_library("", 2, "hello"));
    expect_route(relink(&t, &inputs), "replace");
    let after = t.path("libx2.so");
    std::fs::rename(&before, &after).unwrap();
    settle();
    let log = expect_route(relink(&t, &[main, object, after]), "full");
    assert!(log.contains("the name of a renamed input can reach the output"), "{log}");
    assert!(stdout(&t.path("out"), &[]).starts_with("hello"));
}

/// An object can ask for a library by name (`.deplibs`, clang's `#pragma comment(lib, ...)`).
/// The library is an input of the link, so an edit of the request needs a full link.
#[test]
fn an_edited_request_for_a_library_is_linked_in_full() {
    let Some((mut t, main)) = replacement_main() else { return };
    for name in ["one", "two"] {
        let source = t.path(&format!("{name}.c"));
        let text = format!(
            "#include <unistd.h>\n__attribute__((constructor)) static void c(void) {{ write(1, \"{name} \", 4); }}\n"
        );
        std::fs::write(&source, text).unwrap();
        let library = t.path(&format!("lib{name}.so"));
        output_ok(Command::new("gcc").args(["-shared", "-fPIC", "-o"]).arg(&library).arg(&source), "gcc");
    }
    let asks = |name: &str, value: i32| {
        let request =
            format!("__asm__(\".section .deplibs,\\\"MS\\\",@0x6fff4c04,1\\n.asciz \\\"{name}\\\"\\n.text\");\n");
        let request = if name.is_empty() { String::new() } else { request };
        growing_library(&request, value, "hi")
    };
    let search = format!("-L{0} -Wl,-rpath,{0} -Wl,--no-as-needed", t.path("").display());
    let search: Vec<&str> = search.split(' ').collect();
    let mut previous = None;
    // The last edit grows the code alone, but the image has what the object asked for.
    for (name, value) in [("", 0), ("one", 1), ("two", 1), ("two", 2), ("", 3)] {
        let object = t.pie("lib.c", &asks(name, value));
        let (output, log) = personality_link(&t, "lld", &search, &[main.clone(), object], false);
        assert_eq!(route(&log), "full", "{previous:?} to {name:?}: {log}");
        let expected = if name.is_empty() { "hi".to_owned() } else { format!("{name} hi") };
        assert!(output.starts_with(&expected), "{previous:?} to {name:?}");
        previous = Some(name);
    }
}

/// A provider reached in one pass can call back into another dropped section
/// of a partially retained provider, whose new dependency must also be found.
#[test]
fn newly_reached_providers_form_a_transitive_closure() {
    let Some((mut t, main)) = replacement_main() else { return };
    let first = t.pie(
        "first.c",
        "int second(int); int fourth(int);\n\
         int keep(int x) { return x + 1; }\n\
         int first(int x) { return second(x) + 3; }\n\
         int third(int x) { return fourth(x) + 5; }\n",
    );
    let second = t.pie("second.c", "int third(int); int second(int x) { return third(x) * 7; }\n");
    let fourth = t.pie("fourth.c", "int fourth(int x) { return x - 2; }\n");
    t.pie("lib.c", &format!("int keep(int); int value(int x) {{ return keep(x); }}\n{GREET}"));
    let inputs = initial_link([main, t.path("lib.o"), first, second, fourth], &t);
    t.pie("lib.c", &format!("int keep(int); int first(int); int value(int x) {{ return keep(first(x)); }}\n{GREET}"));
    relink_and_compare(&t, &inputs, "replace");
    // All providers are now in the image: this edit needs no provider walk.
    t.pie(
        "lib.c",
        &format!("int keep(int); int second(int); int value(int x) {{ return keep(second(x)) + 1; }}\n{GREET}"),
    );
    relink_and_compare(&t, &inputs, "replace");
}

/// Links the `lib.c` of [`an_unchanged_objects_dropped_data_is_added`] as it
/// was before it used zero-filled data, loses the record of where that is,
/// and relinks with the use. Returns the relink's log.
fn inputs_without_zeroed_record(t: &mut TestDir, inputs: &[PathBuf]) -> String {
    let library = |body: &str| format!("int tally(int);\nint value(int x) {{ return {body}; }}\n{GREET}");
    std::fs::remove_file(t.path("cache")).unwrap();
    for body in ["x", "x + 1"] {
        t.pie("lib.c", &library(body));
        link(t, inputs, false);
    }
    std::fs::remove_file(t.path("cache.elf-zeroed")).unwrap();
    t.pie("lib.c", &library("tally(x)"));
    link(t, inputs, false).1
}

/// An edit first calls a function of an unchanged object the full link
/// dropped, whose data the image lacks too: it is added. So is zero-filled
/// data, which the link's own record shows the image lacks; without that
/// record the image may hold it unseen, and the edit links in full.
#[test]
fn an_unchanged_objects_dropped_data_is_added() {
    let Some((mut t, main)) = replacement_main() else { return };
    let util = t.pie(
        "util.c",
        "static int counter = 10;\nint bump(int x) { counter += x; return counter; }\n\
         static int zeros[4];\nint tally(int x) { zeros[x & 3] += x; return zeros[x & 3]; }\n",
    );
    let inputs = initial_link([main, t.pie("lib.c", &format!("int value(int x) {{ return x; }}\n{GREET}")), util], &t);
    t.pie("lib.c", &format!("int bump(int);\nint value(int x) {{ bump(x); return bump(x); }}\n{GREET}"));
    relink_and_compare(&t, &inputs, "replace");
    // A dead new function's reference must not make the missing BSS live.
    t.pie("lib.c",
        &format!("int bump(int);\nint tally(int);\nint dead(int x) {{ return tally(x); }}\nint value(int x) {{ return bump(x); }}\n{GREET}"));
    relink_without(&t, &inputs, "replace", "early writable-data refusal");
    t.pie(
        "lib.c",
        &format!("int bump(int);\nint tally(int);\nint value(int x) {{ return bump(x) + tally(x); }}\n{GREET}"),
    );
    relink_and_compare(&t, &inputs, "replace");
    let lost = inputs_without_zeroed_record(&mut t, &inputs);
    assert!(lost.contains("writable data would be added"), "{lost}");
    assert!(lost.contains("early writable-data refusal"), "{lost}");
    assert_runs_like_fresh(&t, &inputs, &lost, "full");
}

fn value_library(declarations: &str, body: &str) -> String {
    format!("{declarations}\nint value(int x) {{ {body} }}\n{GREET}")
}

fn counting_library(declarations: &str, result: &str) -> String {
    value_library(declarations, &format!("static int calls = 1; calls += x; return {result};"))
}

/// A changed object defines a function the full link dropped, which an
/// unchanged object refers to only from code it dropped too: no live code
/// bound the name elsewhere, so the edit is re-placed.
#[test]
fn a_dropped_definition_used_only_by_dropped_code_is_re_placed() {
    let Some((mut t, main)) = replacement_main() else { return };
    let user = t.pie("user.c", "int spare(int);\nint unused_caller(int x) { return spare(x) * 2; }\n");
    let lib = |body: &str| value_library("int spare(int x) { return x - 1; }", body);
    let inputs = initial_link([main, t.pie("lib.c", &lib("return x * 3;")), user], &t);
    relink_edit(&mut t, &inputs, "lib.c", &lib("static int calls = 1; calls += x; return calls * 3;"), "replace");
}

/// An edit first calls an inline function another object's copy of which
/// the image has: input order picks between plain weak copies, but a
/// COMDAT group's copies are one definition, so the edit is re-placed.
#[test]
fn a_new_copy_of_a_comdat_function_is_re_placed() {
    let Some((t, main)) = replacement_main() else { return };
    let twice = "inline int twice(int x) { return 2 * x + 1; }\n";
    let helper =
        compile_cxx(&t, "helper.cc", &format!("{twice}extern \"C\" int helped(int x) {{ return twice(x); }}\n"));
    let lib = |value: &str| {
        format!(
            "{twice}extern \"C\" int helped(int);\nextern \"C\" int value(int x) {{ {value} }}\n\
             extern \"C\" const char *greet(void) {{ return \"hi\"; }}\n"
        )
    };
    let inputs = initial_link([main, compile_cxx(&t, "lib.cc", &lib("return helped(x);")), helper], &t);
    compile_cxx(&t, "lib.cc", &lib("static int calls = 1; calls += x; return helped(x) + twice(calls);"));
    relink_and_compare(&t, &inputs, "replace");
}

/// An edit adds a weak copy of data another object's identical weak copy
/// of which the image has, as rustc gives each codegen unit its
/// `__rustc_debug_gdb_scripts_section__`: either copy is the same.
#[test]
fn an_identical_weak_copy_is_re_placed() {
    let Some((mut t, main)) = replacement_main() else { return };
    let tag = "__attribute__((weak)) const char tag[8] = \"shared!\";\n";
    let helper = t.pie("helper.c", &format!("{tag}const char *helped(void) {{ return tag; }}\n"));
    let lib = |extra: &str, body: &str| {
        format!(
            "{extra}const char *helped(void);\nint value(int x) {{ {body} }}\n\
             const char *greet(void) {{ return helped(); }}\n"
        )
    };
    let inputs = initial_link([main, t.pie("lib.c", &lib("", "return x;")), helper], &t);
    t.pie("lib.c", &lib(tag, "static int calls = 1; calls += x; return calls + tag[0];"));
    relink_and_compare(&t, &inputs, "replace");
}

/// An edit drops an object's copy of an inline function that an earlier
/// object's copy beat, and a selected archive member has too: the copy was
/// a definition, not what selected the member, so the edit is re-placed.
#[test]
fn a_dropped_comdat_copy_is_no_lost_archive_demand() {
    let Some((t, main)) = replacement_main() else { return };
    let twice = "inline int twice(int x) { return 2 * x + 1; }\n";
    let copy = |name: &str| format!("{twice}extern \"C\" int {name}(int x) {{ return twice(x); }}\n");
    let first = compile_cxx(&t, "first.cc", &copy("first"));
    let member = compile_cxx(&t, "h.cc", &copy("helped"));
    let archive = pack_archive(&t, "libh.a", &[member], "pack the archive");
    let lib = |value: &str| {
        format!(
            "{twice}extern \"C\" int helped(int), first(int);\n\
             extern \"C\" int value(int x) {{ {value} }}\n\
             extern \"C\" const char *greet(void) {{ return \"hi\"; }}\n"
        )
    };
    let lib_object = compile_cxx(&t, "lib.cc", &lib("return first(x) + helped(x) + twice(x);"));
    let inputs = initial_link([main, first, lib_object, archive], &t);
    compile_cxx(&t, "lib.cc", &lib("static int calls = 1; calls += x; return first(x) + helped(calls);"));
    relink_and_compare(&t, &inputs, "replace");
}

/// An edit drops the last call that had a member of a thin archive, or an
/// object between `--start-lib` and `--end-lib`, loaded, and changes that
/// input too. A full link no longer loads it, and a weak reference to it
/// finds nothing; one still asked for stays loaded.
#[test]
fn an_edited_input_nothing_asks_for_any_more_is_not_kept() {
    for thin in [false, true] {
        let mut t = TestDir::new();
        bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
        let main = t.pie(
            "main.c",
            "#include <stdio.h>\nint own(int);\nint asked(int) __attribute__((weak));\n\
             int main(int argc, char **argv) { printf(\"%d %d\\n\", asked ? asked(argc) : -1, own(argc)); return 0; }\n",
        );
        let own = |body: &str| format!("int asked(int), other(int);\nint own(int x) {{ return {body}; }}\n");
        let member = |add: i32| {
            format!("int asked(int x) {{ return x + {add}; }}\nint other(int x) {{ return x * {add} - 1; }}\n")
        };
        let objects = [main, t.pie("own.c", &own("asked(x) + other(x)"))];
        let mut inputs = objects.to_vec();
        let asked = t.pie("asked.c", &member(5));
        if thin {
            let archive = t.path("libasked.a");
            output_ok(Command::new("ar").arg("rcsT").arg(&archive).arg(&asked), "pack the thin archive");
            inputs.push(archive);
        } else {
            inputs.extend(["-Wl,--start-lib".into(), asked, "-Wl,--end-lib".into()]);
        }
        let inputs = initial_link(inputs, &t);
        for (body, add, verdict) in [("other(x)", 60, "replace"), ("x + 9", 700, "full")] {
            t.pie("asked.c", &member(add));
            t.pie("own.c", &own(body));
            relink_and_compare(&t, &inputs, verdict);
        }
    }
}

/// An edit gives an object a weak definition of a name that had an object
/// between `--start-lib` and `--end-lib` loaded. A full link no longer
/// loads that one, and takes the weak definition.
#[test]
fn a_new_weak_definition_unloads_the_input_that_had_the_name() {
    let mut t = TestDir::new();
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let main = "#include <stdio.h>\nint own(int), name(int);\n\
                int main(int argc, char **argv) { printf(\"%d %d\\n\", own(argc), name(argc)); return 0; }\n";
    let own = |weak: &str| format!("{weak}int own(int x) {{ return x + 1; }}\n");
    let objects = [t.pie("own.c", &own("")), t.pie("main.c", main), t.pie("name.c", "int name(int x) { return 5; }")];
    let [own_object, main, name] = objects;
    let inputs = [own_object, main, "-Wl,--start-lib".into(), name, "-Wl,--end-lib".into()];
    let inputs = initial_link(inputs, &t);
    let weak = "__attribute__((weak)) int name(int x) { return 9; }\n";
    relink_edit(&mut t, &inputs, "own.c", &own(weak), "full");
}

/// An edit stops calling one of an archive member's functions but still
/// calls another: a full link selects the member still, so the edit is
/// re-placed.
#[test]
fn a_member_still_demanded_stays_selected() {
    let Some((mut t, main)) = replacement_main() else { return };
    let member = t.pie("m.c", "int first(int x) { return x + 11; }\nint second(int x) { return x * 13; }\n");
    let archive = pack_archive(&t, "libm1.a", &[member], "pack the archive");
    // An unselected competitor in another input must not move ahead of the
    // selected provider when the shelf collects archives on different workers.
    let competitor =
        t.pie("competitor.c", "int first(int x) { return x + 99; }\nint second(int x) { return x * 77; }\n");
    let other = pack_archive(&t, "libm2.a", &[competitor], "pack the competing archive");
    let decl = "int first(int), second(int);";
    let client = t.pie("lib.c", &value_library(decl, "return first(x) + second(x);"));
    let inputs = initial_link([main, client, archive, other], &t);
    // Establish saved undefined names before testing a removed demand.
    for result in ["first(calls) + second(calls)", "second(calls)"] {
        relink_edit(&mut t, &inputs, "lib.c", &counting_library(decl, result), "replace");
    }
    // Losing the final demand uses the same refusal before member fingerprints.
    let log = relink_edit(&mut t, &inputs, "lib.c", &counting_library(decl, "calls"), "full");
    assert!(log.contains("no longer demands its selected archive member"), "{log}");
    assert!(!log.contains("bald: replace-inputs:"), "{log}");
}

/// An edit calls more of an unchanged archive: a function of a member the
/// link selected is found among members that do not name it, and one of a
/// member it did not select has that added.
#[test]
fn a_new_call_finds_its_member_of_an_unchanged_archive() {
    for call in ["second", "late"] {
        let Some((mut t, main)) = replacement_main() else { return };
        let members = [
            t.pie("other.c", "int other(int x) { return x - 3; }\n"),
            t.pie("m.c", "int first(int x) { return x + 11; }\nint second(int x) { return x * 13; }\n"),
            t.pie("late.c", "int late(int x) { return x * 77; }\n"),
        ];
        let archive = pack_archive(&t, "libm.a", &members, "pack the archive");
        let decl = "int other(int), first(int), second(int), late(int);";
        let client = t.pie("lib.c", &value_library(decl, "return other(x) + first(x);"));
        let inputs = initial_link([main, client, archive], &t);
        let result = format!("other(calls) + first(calls) + {call}(calls)");
        relink_edit(&mut t, &inputs, "lib.c", &counting_library(decl, &result), "replace");
    }
}

/// An earlier archive has a copy of one of a selected member's names, and
/// an edit stops calling another: GNU ld still meets the member's unique
/// name undefined at its archive and selects it, so the edit is re-placed.
#[test]
fn a_member_with_an_earlier_copy_of_another_name_stays_selected() {
    let Some((mut t, main)) = replacement_main() else { return };
    let early = t.pie("early.c", "__attribute__((weak)) int first(int x) { return x + 5; }\n");
    let earlier = pack_archive(&t, "libe.a", &[early], "pack the earlier archive");
    let member = t.pie("m.c",
        "int first(int x) { return x + 11; }\nint second(int x) { return x * 13; }\nint third(int x) { return x - 3; }\n");
    let archive = pack_archive(&t, "libm.a", &[member], "pack the archive");
    let decl = "int first(int), second(int), third(int);";
    let client = t.pie("lib.c", &value_library(decl, "return first(x) + second(x) + third(x);"));
    let inputs = initial_link([main, client, earlier, archive], &t);
    for result in ["first(calls) + second(calls) + third(calls)", "first(calls) + second(calls)"] {
        relink_edit(&mut t, &inputs, "lib.c", &counting_library(decl, result), "replace");
    }
}

#[cfg(target_os = "linux")]
#[test]
fn refused_restored_output_is_written_over_and_rearms() {
    use std::os::unix::fs::MetadataExt as _;

    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for unlink in [false, true] {
        let mut t = TestDir::new();
        deletes_outputs(&t);
        let rustc_main = rustc_main(&mut t);
        let member = t.pie("m.c", "int helped(int x) { return x * 7; }");
        let archive = pack_archive(&t, "libhelp.a", &[member], "pack helper");
        let lib = |body: &str| {
            format!("int helped(int); int value(int x) {{ {body} }} const char *greet(void) {{ return \"hi\"; }}")
        };
        let inputs = initial_link([rustc_main, t.pie("lib.c", &lib("return helped(x);")), archive], &t);
        t.pie("lib.c", &lib(r#"__asm__ volatile(".rept 512; nop; .endr"); volatile int y = x + 3; return helped(y);"#));
        relink_and_compare(&t, &inputs, "replace");
        let previous = std::fs::metadata(t.path(if unlink { "cache.output" } else { "out" })).unwrap().ino();
        if unlink {
            std::fs::remove_file(t.path("out")).unwrap();
        }
        t.pie("lib.c", &lib("return x + 9;"));
        let (image, log) = link(&t, &inputs, false);
        assert_runs_like_fresh(&t, &inputs, &log, "full");
        assert!(log.contains("no longer demands its selected archive member"), "{log}");
        assert_eq!(std::fs::metadata(&image).unwrap().ino(), previous);
        std::fs::remove_file(&image).unwrap();
        relink_and_compare(&t, &inputs, "null");
    }
}

/// A link no relink serves (here, of another command line) writes over the
/// copy kept of the output rustc deleted, whose pages are in memory, and
/// keeps a copy of what it wrote.
#[cfg(target_os = "linux")]
#[test]
fn a_full_link_writes_over_the_kept_copy_of_a_deleted_output() {
    use std::os::unix::fs::MetadataExt as _;

    let Some(mut t) = TestDir::x86_64() else { return };
    deletes_outputs(&t);
    let rustc_main = rustc_main(&mut t);
    t.pie("lib.c", "int value(int x) { return x + 2; } const char *greet(void) { return \"hi\"; }");
    let inputs = [rustc_main, t.path("lib.o")];
    let (image, log) = link(&t, &inputs, false);
    assert_eq!(route(&log), "full");
    let expected = stdout(&image, &[]);
    let kept = std::fs::metadata(t.path("cache.output")).unwrap().ino();
    let bound = || {
        std::fs::remove_file(t.path("out")).unwrap();
        checked_log(&mut pie_command(&t, "out", &["-Wl,-z,now"], &inputs))
    };
    assert_eq!(route(&bound()), "full");
    assert_eq!(std::fs::metadata(&image).unwrap().ino(), kept);
    assert_eq!(stdout(&image, &[]), expected);
    assert_eq!(route(&bound()), "null");
    assert_eq!(stdout(&image, &[]), expected);
}

/// An object compiled without a section for each function moves its code
/// whole when it grows, and each function leaves a jump where it was, by
/// itself: one that cannot (its address is taken through another, local
/// name of it) moves with what names it, and the others' callers stay as
/// they are. Two names of one function share its jump.
#[test]
fn each_function_of_a_whole_text_jumps_or_moves_by_itself() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let whole = ["-O0", "-fPIE", "-fasynchronous-unwind-tables"];
    let main = t.pie("main.c",
        "#include <stdio.h>\nint known(int);\nint (*taken(void))(int);\nint uses(int);\n\
         int main(int argc, char **argv) {\n  printf(\"%d %d %d\\n\", known(argc), taken() == known, uses(argc));\n  return 0;\n}\n");
    let user = t.pie("user.c", "int plain(int);\nint twin(int);\nint uses(int x) { return plain(x) * 3 + twin(x); }\n");
    let lib = |nops: usize| {
        format!(
            "int known(int x) {{ __asm__ volatile(\".rept {nops}; nop; .endr\"); return x + 5; }}\n\
             static int inner(int) __attribute__((alias(\"known\")));\n\
             int (*taken(void))(int) {{ return inner; }}\n\
             int plain(int x) {{ return x + 7; }}\n\
             int twin(int) __attribute__((alias(\"plain\")));\n"
        )
    };
    let inputs = initial_link([main, user, t.obj("lib.c", &lib(0), &whole)], &t);
    for nops in [600, 1200] {
        t.obj("lib.c", &lib(nops), &whole);
        let log = relink_and_compare(&t, &inputs, "replace");
        // `main` names what moved; `user` calls through the jumps.
        assert!(log.contains("1 objects changed, 1 added") && !log.contains("2 added"), "{log}");
    }
}

/// An object compiled without a section for each variable has its
/// zero-filled ones together in `.bss`. The link notes where that section
/// is, so an edit that leaves it as it was leaves it there, and what names
/// its variables alone.
#[test]
fn a_zero_filled_section_of_several_variables_stays_where_it_was() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let together = ["-O0", "-fPIE", "-fasynchronous-unwind-tables", "-ffunction-sections"];
    let main = t.pie(
        "main.c",
        "#include <stdio.h>\nextern int first[3], second[5];\nstatic int *const at = second;\nint value(int);\n\
         int main(int argc, char **argv) {\n  first[1] = argc; second[4] = 7;\n\
           printf(\"%d %d\\n\", value(argc), at == second);\n  return 0;\n}\n",
    );
    let lib = |add: i32| {
        format!(
            "int first[3];\nstatic int hidden[4];\nint second[5];\n\
             int value(int x) {{ hidden[x & 3] += first[1]; return hidden[x & 3] + second[4] + {add}; }}\n"
        )
    };
    let inputs = initial_link([main, t.obj("lib.c", &lib(0), &together)], &t);
    for add in [100, 200] {
        t.obj("lib.c", &lib(add), &together);
        let log = relink_and_compare(&t, &inputs, "replace");
        assert!(!log.contains("1 objects changed, 1 added"), "{log}");
    }
}

/// A jump table's words are measured from the table's base, which the
/// compiler's code takes, and name places inside a function. Measured as an
/// instruction's field is, from their own ends, one named the entry of the
/// function eight bytes after its target: that function then left no jump,
/// and whatever called it was laid out again (two of DuckDB's, whose callers
/// were 388 MiB).
#[test]
fn a_jump_tables_word_does_not_name_the_function_after_its_target() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.pie("main.c",
        "#include <stdio.h>\nint pick(long);\nint after(void);\nint grown(void);\n\
         int main(int argc, char **argv) {\n  printf(\"%d %d %d %d\\n\", pick(0), pick(1), after(), grown());\n  return 0;\n}\n");
    // The table's second word holds `.text + (.Lone + 4)`, less its own
    // place: `after` is at `.Lone + 8`.
    let lib = |nops: usize| {
        format!(
            ".text\n.globl pick\n.type pick,@function\npick:\n  lea .Ltable(%rip), %rax\n\
               movslq (%rax,%rdi,4), %rcx\n  add %rax, %rcx\n  jmp *%rcx\n\
             .Lzero:\n  mov $10, %eax\n  ret\n.Lone:\n  mov $20, %eax\n  ret\n  nop\n  nop\n.size pick, .-pick\n\
             .globl after\n.type after,@function\nafter:\n  mov $30, %eax\n  ret\n.size after, .-after\n\
             .globl grown\n.type grown,@function\ngrown:\n  .rept {nops}\n  nop\n  .endr\n  mov $40, %eax\n  ret\n.size grown, .-grown\n\
             .section .rodata\n.p2align 2\n.Ltable:\n  .long .Lzero - .Ltable\n  .long .Lone - .Ltable\n\
             .ident \"GCC: (a compiler wrote this)\"\n.section .note.GNU-stack,\"\",@progbits\n"
        )
    };
    let inputs = initial_link([main, t.object("lib.s", &lib(0))], &t);
    for nops in [600, 1200] {
        t.object("lib.s", &lib(nops));
        let log = relink_and_compare(&t, &inputs, "replace");
        assert!(!log.contains("1 objects changed, 1 added"), "{log}");
    }
}

/// A word of data that holds a function's distance from itself, by a
/// local label at its entry, is a way to its address that no name goes
/// through: the function moves with what names it, and leaves no jump for
/// the two addresses to differ by.
#[test]
fn a_function_a_data_word_finds_by_its_distance_keeps_one_address() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.pie("main.c",
        "#include <stdio.h>\nint known(void);\nint (*found(void))(void);\nint grown(void);\n\
         int main(int argc, char **argv) {\n  printf(\"%d %d %d\\n\", found() == known, found()(), grown());\n  return 0;\n}\n");
    let lib = |nops: usize| {
        format!(
            ".text\n.globl known\n.type known,@function\nknown:\n.Lknown:\n  mov $50, %eax\n  ret\n.size known, .-known\n\
             .globl found\n.type found,@function\nfound:\n  lea .Lword(%rip), %rax\n  movslq (%rax), %rcx\n\
               add %rcx, %rax\n  ret\n.size found, .-found\n\
             .globl grown\n.type grown,@function\ngrown:\n  .rept {nops}\n  nop\n  .endr\n  mov $60, %eax\n  ret\n.size grown, .-grown\n\
             .section .rodata\n.p2align 2\n.Lword:\n  .long .Lknown - .\n\
             .ident \"GCC: (a compiler wrote this)\"\n.section .note.GNU-stack,\"\",@progbits\n"
        )
    };
    let inputs = initial_link([main, t.object("lib.s", &lib(0))], &t);
    for nops in [600, 1200] {
        t.object("lib.s", &lib(nops));
        let (_, log) = link(&t, &inputs, false);
        assert_eq!(stdout(&t.path("out"), &[]), "1 50 60\n", "{log}");
        assert_runs_like_fresh(&t, &inputs, &log, route(&log));
    }
}

/// A function that leaves a jump where it was keeps that address for every
/// name it has, one an edit gives it too: a second name it gains is the
/// jump's, not where the code went, or the two names of one function would
/// compare unequal.
#[test]
fn a_name_an_edit_gives_a_function_that_jumps_has_the_functions_address() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = |twin: bool| {
        let (declared, same) = if twin { ("int twin(int);\n", "twin == known") } else { ("", "held() == known") };
        format!(
            "#include <stdio.h>\nint known(int);\nint (*held(void))(int);\n{declared}\
             int main(int argc, char **argv) {{ printf(\"%d %d\\n\", {same}, known(argc)); return 0; }}\n"
        )
    };
    let lib = |twin: bool| {
        let (more, alias) = if twin {
            ("  x = x * 7 + 3;\n", "__typeof__(known) twin __attribute__((alias(\"known\")));\n")
        } else {
            ("", "")
        };
        format!(
            "__attribute__((noinline)) int known(int x) {{\n{more}  return x + 50;\n}}\n{alias}\
             int (*held(void))(int) {{ static int (*volatile const at)(int) = known; return at; }}\n"
        )
    };
    let inputs = initial_link([t.pie("main.c", &main(false)), t.pie("lib.c", &lib(false))], &t);
    t.pie("main.c", &main(true));
    t.pie("lib.c", &lib(true));
    let (_, log) = link(&t, &inputs, false);
    assert_eq!(stdout(&t.path("out"), &[]), "1 60\n", "{log}");
    assert_runs_like_fresh(&t, &inputs, &log, "replace");
}

/// Of two archives that define a name, a link takes the member of the one
/// first on its command line, and what says which members a full link
/// would select takes it from there too: not from the one whose path sorts
/// first, nor from the unchanged one.
#[test]
fn a_name_two_archives_define_is_the_first_archives_on_the_command_line() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = |gone: bool| {
        let (declared, called) = if gone { ("int gone_name(int);\n", " + gone_name(argc)") } else { ("", "") };
        format!(
            "#include <stdio.h>\nint shared_helper(int);\n{declared}\
             int main(int argc, char **argv) {{ printf(\"%d\\n\", shared_helper(argc){called}); return 0; }}\n"
        )
    };
    // The first on the line sorts last by its path.
    let first = pie_archive(
        &mut t,
        "zfirst",
        "int shared_helper(int x) { return x + 1; }\nint gone_name(int x) { return x * 2; }\n",
    );
    let second = pie_archive(&mut t, "afterwards", "int shared_helper(int x) { return x + 100; }\n");
    let inputs = initial_link([t.pie("main.c", &main(true)), first, second], &t);
    // The edit stops asking for one of the member's names: it is still
    // selected for the other, in the archive it was selected from.
    relink_edit(&mut t, &inputs, "main.c", &main(false), "replace");
}

/// GNU ld takes a name from the first archive after the object that asks
/// for it; LLD, from the first archive on the line. An object between two
/// archives that both define its names gets the later one's member from
/// the one and the earlier one's from the other, and an edit to it is
/// patched, or linked in full, to what a full link of each makes.
#[test]
fn each_dialects_choice_between_two_archives_survives_an_edit() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for (dialect, verdict) in [("lld", "replace"), ("gnu", "full")] {
        let mut t = TestDir::new();
        let main = t.pie("main.c",
            "#include <stdio.h>\nint user(int);\nint main(int argc, char **argv) { printf(\"%d\\n\", user(argc)); return 0; }\n");
        let archive = |t: &mut TestDir, name: &str, add: i32| {
            let source = format!("int both(int x) {{ return x + {add}; }}\nint gone(int x) {{ return x * {add}; }}\n");
            pie_archive(t, name, &source)
        };
        let (early, late) = (archive(&mut t, "early", 1), archive(&mut t, "late", 1000));
        let user = |gone: bool| {
            let called = if gone { " + gone(x)" } else { "" };
            format!("int both(int);\nint gone(int);\nint user(int x) {{ return both(x){called}; }}\n")
        };
        let inputs = [main, early, t.pie("user.c", &user(true)), late];
        let link = |t: &TestDir, cold: bool| personality_link(t, dialect, &[], &inputs, cold);
        expect_route(link(&t, false).1, "full");
        t.pie("user.c", &user(false));
        let (patched, log) = link(&t, false);
        assert_eq!((route(&log), patched), (verdict, link(&t, true).0), "{dialect}: {log}");
    }
}

/// GNU ld takes a name from the first archive it comes to after something
/// asks for it. With a copy of a member in each of two archives, which copy
/// a link has follows from who asks: an object ahead of both archives has
/// the first archive's, and with only the second archive's own member
/// asking, the second's. An edit that starts or stops the object's asking
/// changes the copy, and is linked in full; LLD takes the first archive's
/// either way.
#[test]
fn the_copy_of_a_member_two_archives_hold_follows_who_asks_for_it() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for dialect in ["gnu", "lld"] {
        let mut t = TestDir::new();
        let main = t.pie(
            "main.c",
            "#include <stdio.h>\nint user(int);\nint keeper(int);\n\
             int main(int argc, char **argv) { printf(\"%d %d\\n\", user(argc), keeper(argc)); return 0; }\n",
        );
        let pack = |t: &mut TestDir, archive: &str, members: &[(&str, String)]| {
            let objects: Vec<_> = members.iter().map(|(name, source)| t.pie(&format!("{name}.c"), source)).collect();
            pack_archive(t, &format!("lib{archive}.a"), &objects, "pack")
        };
        let both = |add: i32| format!("int both(int x) {{ return x + {add}; }}\n");
        let first = pack(&mut t, "first", &[("first_both", both(1))]);
        let keeper = "int both(int);\nint keeper(int x) { return both(x) * 2; }\n".to_owned();
        let second = pack(&mut t, "second", &[("second_both", both(1000)), ("keeper", keeper)]);
        let user = |asks: bool, add: i32| {
            let asked = if asks { " + both(x)" } else { "" };
            format!("int both(int);\nint user(int x) {{ return x + {add}{asked}; }}\n")
        };
        let inputs = [main, t.pie("user.c", &user(false, 0)), first, second];
        let link = |t: &TestDir, cold: bool| personality_link(t, dialect, &[], &inputs, cold);
        expect_route(link(&t, false).1, "full");
        for (asks, add) in [(true, 10), (true, 20), (false, 30), (false, 40), (true, 50)] {
            t.pie("user.c", &user(asks, add));
            let (patched, log) = link(&t, false);
            assert_eq!(patched, link(&t, true).0, "{dialect}, asks {asks}: {log}");
        }
    }
}

/// `ar rcsT` over a regular archive takes that archive's members into the
/// thin one, which the link then records them under. An edit of the nested
/// archive alone was judged one of members no link selected, and the
/// relink kept the old image.
#[test]
fn an_edit_of_an_archive_a_thin_one_nests_reaches_the_image() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for metadata in [false, true] {
        let mut t = TestDir::new();
        let main = |add: i32| {
            format!(
                "#include <stdio.h>\nint inner(int);\n\
                 int main(int argc, char **argv) {{ printf(\"%d\\n\", inner(argc) + {add}); return 0; }}\n"
            )
        };
        let inner = |add: i32| format!("int inner(int x) {{ return x + {add}; }}\n");
        let mut member = vec![t.pie("inner.c", &inner(1))];
        if metadata {
            rlib_metadata(&mut t);
            member.insert(0, t.path("lib.rmeta"));
        }
        let nested = pack_archive(&t, "libinner.a", &member, "pack the nested archive");
        let outer = t.path("libouter.a");
        output_ok(Command::new("ar").arg("rcsT").arg(&outer).arg(&nested), "pack the thin archive");
        let inputs = initial_link([t.pie("main.c", &main(0)), outer], &t);
        relink_and_compare(&t, &inputs, "null");
        for add in [2, 3] {
            t.pie("inner.c", &inner(add));
            pack_archive(&t, "libinner.a", &member, "repack the nested archive");
            relink_and_compare(&t, &inputs, "full");
            // An edit of another object keeps its patch, and the next edit
            // of the nested archive is seen after it.
            t.pie("main.c", &main(add));
            let (_, log) = link(&t, &inputs, false);
            assert_runs_like_fresh(&t, &inputs, &log, route(&log));
            assert_ne!(route(&log), "full", "{log}");
        }
    }
}

/// The link records the members of an archive that a thin one nests under
/// the thin archive, where a patch did not look for them: an edit that moved
/// a weak definition out of one object found no other copy of it, and the
/// member that still called it jumped to a trap, or to what took its place.
#[test]
fn a_weak_definition_moves_to_a_member_of_a_nested_archive() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let mut t = TestDir::new();
    let main = t.pie(
        "main.c",
        "#include <stdio.h>\nint one(int), two(int);\n\
         int main(int argc, char **argv) { printf(\"%d\\n\", one(argc) + two(argc)); return 0; }\n",
    );
    let unit = |name: &str, shared: &str, add: i32| {
        format!(
            "__attribute__((weak, noinline)) int {shared}(int x) {{ return x + {add}; }}\n\
             int {name}(int x) {{ return {shared}(x) * 3; }}\n"
        )
    };
    let one = t.pie("one.c", &unit("one", "shared", 7));
    let two = t.pie("two.c", &unit("two", "shared", 7));
    let nested = pack_archive(&t, "libinner.a", &[two], "pack the nested archive");
    let outer = t.path("libouter.a");
    output_ok(Command::new("ar").arg("rcsT").arg(&outer).arg(&nested), "pack the thin archive");
    let inputs = initial_link([main, one, outer], &t);
    relink_edit(&mut t, &inputs, "one.c", &unit("one", "other", 700), "full");
}

/// `--shuffle-sections` orders a table's members by the seed, the table's
/// name and how many they are: an edit that gives another object a section
/// an earlier input did not have, so that the link meets its output
/// sections in another order, leaves the table as it was, and as the patch
/// leaves it.
#[test]
fn a_shuffled_table_keeps_its_order_when_another_object_changes() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.pie(
        "main.c",
        "#include <stdio.h>\nextern unsigned __start_tab[], __stop_tab[];\nint first(int);\n\
         int main(int argc, char **argv) {\n  unsigned h = first(argc);\n\
           for (unsigned *m = __start_tab; m < __stop_tab; m++) h = h * 31u + *m;\n\
           printf(\"%u\\n\", h);\n  return 0;\n}\n",
    );
    // With the table of addresses, this object is the first to have
    // relocated constants; without, a member of the table comes first.
    let first = |pointers: bool| {
        let table = if pointers { "static int one; static int *const at[] = {&one, &one};\n" } else { "" };
        let read = if pointers { " + (at[x & 1] != 0)" } else { " + 1" };
        format!("{table}int first(int x) {{ return x{read}; }}\n")
    };
    let member = |n: u32| {
        format!(
            "static int own{n};\nunsigned member{n} __attribute__((section(\"tab\"), used)) = {n};\n\
             int *const at{n}[] __attribute__((used)) = {{&own{n}}};\n"
        )
    };
    t.pie("first.c", &first(true));
    let mut inputs = vec![main, t.path("first.o")];
    inputs.extend((1..=5).map(|n| t.pie(&format!("m{n}.c"), &member(n))));
    let link = |t: &TestDir, cold: bool| {
        personality_link(t, "lld", &["-Wl,--shuffle-sections=*=3", "-Wl,-z,nostart-stop-gc"], &inputs, cold)
    };
    let (with, log) = link(&t, false);
    assert_eq!(route(&log), "full");
    t.pie("first.c", &first(false));
    let (patched, log) = link(&t, false);
    assert_eq!(route(&log), "replace", "{log}");
    assert_eq!((patched.as_str(), link(&t, true).0.as_str()), (with.as_str(), with.as_str()), "{log}");
}

/// An edit to code using thread-local variables, in each access model: the
/// variables stay where the full link put them, and each access becomes
/// local-exec, as a full link relaxes it. A thread of its own sees fresh
/// values. A new variable would change the template, so links in full.
#[test]
fn thread_local_accesses_are_re_placed() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let main = r#"
#include <pthread.h>
#include <stdio.h>
int value(int x);
const char *greet(void);
static void *run(void *arg) { return (void *)(long)value((int)(long)arg); }
int main(int argc, char **argv) {
    pthread_t thread;
    void *other;
    int here = value(argc);
    pthread_create(&thread, 0, run, (void *)5L);
    pthread_join(thread, &other);
    printf("%s %d %d %d\n", greet(), here, (int)(long)other, value(argc));
    return 0;
}
"#;
    let lib = |body: &str, extra: &str| {
        format!(
            "__thread int counter = 3;\n__thread int zeroed;\n{extra}\
             int helped(int);\nint value(int x) {{ {body} }}\n\
             const char *greet(void) {{ return \"hi\"; }}\n"
        )
    };
    for model in ["global-dynamic", "local-dynamic", "initial-exec", "local-exec"] {
        let mut t = TestDir::new();
        let flag = format!("-ftls-model={model}");
        let flags: Vec<&str> = FLAGS.iter().copied().chain(["-fPIC", &flag]).collect();
        let main = t.obj("main.c", main, &flags);
        let helper =
            t.obj("helper.c", "extern __thread int counter;\nint helped(int x) { return counter + x; }\n", &flags);
        t.obj("lib.c", &lib("counter += x; zeroed += 2; return helped(counter) * 10 + zeroed;", ""), &flags);
        let inputs = [main, t.path("lib.o"), helper];
        let link = |t: &TestDir, image: &str| checked_log(&mut pie_command(t, image, &["-pthread"], &inputs));
        expect_route(link(&t, "out"), "full");
        let relink = |t: &TestDir| {
            let log = link(t, "out");
            link(t, "fresh");
            for args in [&[][..], &["a", "b"]] {
                assert_eq!(stdout(&t.path("out"), args), stdout(&t.path("fresh"), args), "{model}");
            }
            assert_loads_like(&t.path("out"), &t.path("fresh"));
            log
        };
        t.obj(
            "lib.c",
            &lib(
                "static int calls = 1; calls += x; counter += x * 2; zeroed += 3; \
                 return helped(counter + calls) * 100 + zeroed;",
                "",
            ),
            &flags,
        );
        let log = relink(&t);
        assert_eq!(route(&log), "replace", "{model}: {log}");
        t.obj(
            "lib.c",
            &lib(
                "extra += x; counter += x; zeroed += 1; return helped(counter) + extra + zeroed;",
                "__thread int extra = 9;\n",
            ),
            &flags,
        );
        // A thread-local more: the template is laid out afresh.
        let log = relink(&t);
        assert_eq!(route(&log), "replace", "{model}: {log}");
    }
}

#[test]
fn replaced_bss_and_tls_symbols_describe_current_storage() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for mode in 0..3 {
        let tls = mode != 0;
        let initializer = if mode == 2 { "={1}" } else { "" };
        let mut t = TestDir::new();
        let main = t.pie("main.c", "int fa(int); int main(void){return fa(3)==0;}");
        let qualifier = if tls { "__thread" } else { "static" };
        let initial =
            format!("{qualifier} int counter[4]{initializer}; int fa(int x){{counter[x&3]+=x; return counter[x&3];}}");
        let object = t.pie("a.c", &initial);
        let inputs = [main, object];
        link(&t, &inputs, false);
        for count in [2, 1] {
            let source = format!(
                "{qualifier} int counter[{count}]{initializer}; int other[8]={{1}}; int fa(int x){{counter[x%{count}]+=x*2; for(int i=0;i<x;i++)counter[i%{count}]^=i; return counter[x%{count}]+other[0];}}"
            );
            t.pie("a.c", &source);
            let (image, log) = link(&t, &inputs, false);
            // A thread-local that changes size changes the block each
            // thread gets, which the loader reads from the image: the
            // patch lays the template out afresh, as a full link would.
            assert_runs_like_fresh(&t, &inputs, &log, "replace");
            let symbols = bald_test_support_base::elf_tools::readelf_stdout(&["-sW"], &image);
            let entries: Vec<_> =
                symbols.lines().filter(|line| line.split_whitespace().last() == Some("counter")).collect();
            assert_eq!(entries.len(), 1, "{symbols}");
            assert_eq!(entries[0].split_whitespace().nth(2).unwrap().parse::<usize>().unwrap(), count * 4, "{symbols}");
        }
    }
}

#[test]
fn new_linker_set_contribution_under_gc_requires_full_link() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.pie("main.c",
        "extern int __start_set_b[], __stop_set_b[]; int fa(void); int main(void){return fa()+(__stop_set_b-__start_set_b);}");
    let b = t.pie("b.c", r#"__attribute__((used,section("set_b"))) int b=9;"#);
    let a = t.pie("a.c", "int fa(void){return 1;}");
    let inputs = [main, a, b];
    link(&t, &inputs, false);
    t.pie("a.c", r#"__attribute__((used,section("set_b"))) int a=2; int fa(void){return 2;}"#);
    let (image, log) = link(&t, &inputs, false);
    assert_ne!(route(&log), "replace", "{log}");
    let fresh = link(&t, &inputs, true).0;
    assert_eq!(Command::new(image).status().unwrap().code(), Command::new(fresh).status().unwrap().code());
}

fn repack_null_proof_archive(t: &TestDir, marker: u8) {
    use std::os::unix::fs::FileExt as _;
    let metadata_path = t.path("lib.rmeta");
    let metadata = std::fs::File::create(&metadata_path).unwrap();
    // Force structural null proof rather than the ordinary patch route.
    metadata.set_len((64 << 20) + 4096).unwrap();
    metadata.write_all_at(&[marker], 0).unwrap();
    repack_rlib(t, &t.path("libproof.rlib"), [t.path("value.o"), t.path("greet.o")], "pack the null-proof rlib");
    // Let the 25 ms timestamp-race window expire before recording the
    // mapped archive's stamp; rehashing this large input exceeds the budget.
    std::thread::sleep(std::time::Duration::from_millis(50));
}

#[test]
fn structural_relinks_replay_the_stack_warning_once() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let mut t = TestDir::new();
    let inputs = [rustc_main(&mut t), t.path("libproof.rlib")];
    t.pie("value.c", "int value(int x) { return x * 5; }\n");
    t.pie("greet.c", GREET);
    let check = |t: &TestDir, image, expected, structural| {
        let mut command = pie_command(t, image, &["-Wl,-z,execstack,--warn-execstack"], &inputs);
        let log = expect_route(checked_log(command.env("BALD_INTERNAL_REPLACE_SPACING", "0")), expected);
        assert_eq!(log.contains("replace-prove:"), structural, "{log}");
        assert_eq!(log.matches("executable stack").count(), 1, "{log}");
    };
    repack_null_proof_archive(&t, 1);
    check(&t, "out", "full", false);
    check(&t, "out", "null", false);
    repack_null_proof_archive(&t, 2);
    check(&t, "out", "null", true);
    assert!(t.path("cache.elf-verified").is_file());
    // Match the output's stack policy so the code edit can be re-placed.
    t.obj("value.c", "int value(int x) { return x * 9 + 2; }\n", &[FLAGS, &["-Wa,--execstack"]].concat());
    repack_null_proof_archive(&t, 3);
    check(&t, "out", "replace", true);
    check(&t, "out", "null", false);
    // A mismatch declines the next attempt. Only the full link should warn.
    t.pie("value.c", "int value(int x) { return x * 8 + 1; }\n");
    repack_null_proof_archive(&t, 4);
    check(&t, "out", "full", true);
    check(&t, "fresh", "full", false);
}

#[test]
fn structural_edits_preserve_only_proven_warnings() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let common = [FLAGS, &["-fcommon"]].concat();
    let stack = [FLAGS, &["-Wa,--execstack"]].concat();
    let inputs = [
        t.obj(
            "main.c",
            "int shared; int value(int); int main(int argc, char **argv) { return value(argc) + shared; }",
            &common,
        ),
        t.obj("other.c", "int shared;", &common),
        t.obj("value.c", "int value(int x) { return x * 5; }", &stack),
    ];
    let warnings = |t: &TestDir, image, expected| {
        let mut command = pie_command(t, image, &["-Wl,--warn-common,--warn-execstack"], &inputs);
        let log = expect_route(checked_log(command.env("BALD_INTERNAL_REPLACE_SPACING", "0")), expected);
        log.lines().filter(|line| line.contains("warning:")).map(str::to_owned).collect::<Vec<_>>()
    };
    let initial = warnings(&t, "out", "full");
    assert_eq!(initial.len(), 2, "{initial:?}");
    assert!(initial.iter().any(|w| w.contains("multiple common of")), "{initial:?}");
    assert!(initial.iter().any(|w| w.contains("value.o")), "{initial:?}");
    t.obj("value.c", "int value(int x) { return x * 5 + (x > 3 ? x * x : 7); }", &stack);
    assert_eq!(warnings(&t, "out", "replace"), initial);
    assert_eq!(warnings(&t, "out", "null"), initial);
    assert_eq!(warnings(&t, "fresh", "full"), initial);
    assert_eq!(Command::new(t.path("out")).status().unwrap().code(), Some(12));

    // The same contributor still requests an executable stack, but symbol
    // resolution now selects a strong definition from the edited object.
    t.obj("value.c", "int shared = 7; int value(int x) { return x * 9; }", &stack);
    let fresh = warnings(&t, "fresh", "full");
    assert!(fresh.iter().any(|w| w.contains("overridden by definition")), "{fresh:?}");
    assert_eq!(warnings(&t, "out", "full"), fresh);
    assert_eq!(warnings(&t, "out", "null"), fresh);

    // An override is deliberately unclassified. One unproven warning
    // requires a fresh link even when its companion can be replayed.
    t.obj("value.c", "int shared = 7; int value(int x) { return x * 9 + (x > 5 ? x * x : 8); }", &stack);
    assert_eq!(warnings(&t, "out", "full"), fresh);
}

#[test]
fn loose_object_edits_refresh_stack_contributors() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let stack = [FLAGS, &["-Wa,--execstack"]].concat();
    let inputs = [
        t.obj("main.c", "int value(int); int main(void) { return value(1); }", &stack),
        t.pie("value.c", "int value(int x) { return x * 5; }"),
    ];
    let warning = |t: &TestDir, image, expected| {
        let mut command = pie_command(t, image, &["-Wl,--warn-execstack"], &inputs);
        let log = expect_route(checked_log(command.env("BALD_INTERNAL_REPLACE_SPACING", "0")), expected);
        assert_eq!(log.matches("requires executable stack").count(), 1, "{log}");
        log.lines().find(|line| line.contains("requires executable stack")).unwrap().to_owned()
    };
    let first = warning(&t, "out", "full");
    assert!(first.contains("main.o") && !first.contains("value.o"), "{first}");
    t.obj("value.c", "int value(int x) { return x * 9 + 2; }", &stack);
    let fresh = warning(&t, "fresh", "full");
    assert!(fresh.contains("main.o") && fresh.contains("value.o"), "{fresh}");
    assert_eq!(warning(&t, "out", "full"), fresh);
}

#[test]
fn changed_objects_refresh_the_list_of_stack_warning_sources() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let mut t = TestDir::new();
    let inputs = [rustc_main(&mut t), t.path("libproof.rlib")];
    let flags = [FLAGS, &["-Wa,--execstack"]].concat();
    t.pie("value.c", "int value(int x) { return x * 5; }\n");
    t.obj("greet.c", GREET, &flags);
    let link = |t: &TestDir, image, expected| {
        let mut command = pie_command(t, image, &["-Wl,--warn-execstack"], &inputs);
        let log = expect_route(checked_log(command.env("BALD_INTERNAL_REPLACE_SPACING", "0")), expected);
        let mut warnings = log.lines().filter(|line| line.contains("requires executable stack"));
        let warning = warnings.next().expect("expected stack warning").to_owned();
        assert!(warnings.next().is_none(), "{log}");
        warning
    };
    repack_null_proof_archive(&t, 1);
    let first = link(&t, "out", "full");
    assert!(first.contains("greet.o") && !first.contains("value.o"), "{first}");
    repack_null_proof_archive(&t, 2);
    assert_eq!(link(&t, "out", "null"), first);
    // The stack remains executable, but both members now require it.
    t.obj("value.c", "int value(int x) { return x * 9 + 2; }\n", &flags);
    repack_null_proof_archive(&t, 3);
    let fresh = link(&t, "fresh", "full");
    assert!(fresh.contains("greet.o") && fresh.contains("value.o"), "{fresh}");
    assert_eq!(link(&t, "out", "full"), fresh);
    assert_eq!(link(&t, "out", "null"), fresh);
}

fn first_null_proof_fixture() -> (TestDir, Vec<PathBuf>) {
    let mut t = TestDir::new();
    deletes_outputs(&t);
    let rustc_main = rustc_main(&mut t);
    t.pie("value.c", "int value(int x) { return x * 5; }\n");
    t.pie("greet.c", "const char *greet(void) { return \"hello\"; }\n");
    repack_null_proof_archive(&t, 1);
    let inputs = initial_link(vec![rustc_main, t.path("libproof.rlib")], &t);
    repack_null_proof_archive(&t, 2);
    let log = relink_and_compare(&t, &inputs, "null");
    assert!(t.path("cache.elf-verified").is_file(), "{log}");
    assert!(!t.path("cache.elf-replace").exists());
    (t, inputs)
}

#[test]
fn first_null_member_proofs_survive_without_activating_replacement_geometry() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let (mut t, inputs) = first_null_proof_fixture();
    t.pie("value.c", "int value(int x) { return x * 9 + 2; }\n");
    repack_null_proof_archive(&t, 3);
    relink_reporting(&t, &inputs, "replace", "archive member proofs: 2 retained hashes");
    assert!(t.path("cache.elf-replace").is_file());
}

#[test]
fn ordinary_nulls_preserve_member_proofs_with_and_without_output_restoration() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for restore in [false, true] {
        let (mut t, inputs) = first_null_proof_fixture();
        for _ in 0..2 {
            if restore {
                assert!(t.path("cache.output").is_file());
                std::fs::remove_file(t.path("out")).unwrap();
            }
            let log = relink_and_compare(&t, &inputs, "null");
            assert!(!log.contains("archive member proofs:"), "{log}");
            assert!(!t.path("cache.elf-replace").exists());
        }
        t.pie("value.c", "int value(int x) { return x * 9 + 2; }\n");
        repack_null_proof_archive(&t, 3);
        relink_reporting(&t, &inputs, "replace", "archive member proofs: 2 retained hashes");
    }
}

#[test]
fn ordinary_null_after_a_patch_does_not_revive_stale_member_proofs() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let (mut t, inputs) = first_null_proof_fixture();
    // An edit that keeps every size: only that is patched in place.
    let main = t.pie("main.c", &MAIN.replace("argc > 5", "argc > 6"));
    std::fs::copy(main, &inputs[0]).unwrap();
    relink_and_compare(&t, &inputs, "patch");
    relink_and_compare(&t, &inputs, "null");
    t.pie("value.c", "int value(int x) { return x * 9 + 2; }\n");
    repack_null_proof_archive(&t, 3);
    relink_without(&t, &inputs, "replace", "retained hashes");
}

#[test]
fn damaged_and_stale_first_null_ledgers_reprove_members() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for damage in ["checksum", "generation", "oversized"] {
        let (t, inputs) = first_null_proof_fixture();
        if damage == "generation" {
            std::fs::remove_file(t.path("cache")).unwrap();
            expect_route(link(&t, &inputs, false).1, "full");
        } else if damage == "oversized" {
            std::fs::OpenOptions::new()
                .write(true)
                .open(t.path("cache.elf-verified"))
                .unwrap()
                .set_len((8 << 20) + 1)
                .unwrap();
        } else {
            let ledger = t.path("cache.elf-verified");
            let mut bytes = std::fs::read(&ledger).unwrap();
            let last = bytes.len() - 1;
            bytes[last] ^= 1;
            std::fs::write(ledger, bytes).unwrap();
        }
        relink_and_compare(&t, &inputs, "null");
        repack_null_proof_archive(&t, 4);
        relink_without(&t, &inputs, "null", "retained hashes");
        assert!(!t.path("cache.elf-replace").exists());
    }
}

#[test]
fn unavailable_first_null_ledger_keeps_the_successful_null_link() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let (t, inputs) = first_null_proof_fixture();
    let ledger = t.path("cache.elf-verified");
    std::fs::remove_file(&ledger).unwrap();
    std::fs::create_dir(&ledger).unwrap();
    relink_and_compare(&t, &inputs, "null");
    repack_null_proof_archive(&t, 5);
    relink_and_compare(&t, &inputs, "null");
    assert!(ledger.is_dir());
    assert!(!t.path("cache.elf-replace").exists());
}

#[test]
fn shared_mapping_aliases_defer_occurrence_sensitive_replacement_proofs() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for padding in [0, 65536] {
        let mut t = TestDir::new();
        let main = t.pie(
            "main.c",
            &MAIN
                .replace("int value(int x);", "int observer(void); int value(int x);")
                .replace("value(argc)", "value(argc) + observer()"),
        );
        let observer = t.pie("observer.c", &format!("__attribute__((used,section(\".debug_padding\"))) static const char pad[{padding}] = {{}};\n__attribute__((weak)) int maybe(void) {{ return 1; }}\n__attribute__((weak)) int observer(void) {{ return 7; }}\n"));
        let alias = t.path("alias.o");
        std::fs::hard_link(&observer, &alias).unwrap();
        let base = "int spare(void) { return 1; } int value(int x) { return x + 2; } const char *greet(void) { return \"hi\"; }\n";
        let lib = t.pie("lib.c", base);
        let inputs = initial_link([main, lib, observer, alias], &t);
        // A name the edit newly uses is one the two define, in a section
        // the link dropped: they are read, and are one mapping.
        let uses = "__attribute__((weak)) int maybe(void); int value(int x) { return x + 2 + (maybe ? maybe() : 0); }";
        t.pie("lib.c", &base.replace("int value(int x) { return x + 2; }", uses));
        relink_reporting(&t, &inputs, "full", "shares an input mapping");
    }
}

/// An edit takes away an import's last use, whether or not it also makes
/// zero-filled data live that the link dropped: the import goes.
#[test]
fn an_import_goes_while_dropped_data_comes_back() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for writable in [true, false] {
        let mut t = TestDir::new();
        let main = t.pie("main.c", MAIN);
        let util =
            t.pie("util.c", "static int zeros[4]; int tally(int x) { zeros[x & 3] += x; return zeros[x & 3]; }\n");
        let uses = "#include <stdlib.h>\nint value(int x) { return x + (getenv(\"BALD_REFUSAL_UNSET\") != 0); }\n";
        let lib = t.pie("lib.c", &format!("{uses}{GREET}"));
        let inputs = initial_link([main, lib, util], &t);
        assert!(imports(&t, "getenv"));
        let extra = if writable { " + tally(x)" } else { "" };
        t.pie("lib.c", &format!("int tally(int); int value(int x) {{ return x{extra}; }}\n{GREET}"));
        relink_and_compare(&t, &inputs, "replace");
        assert!(!imports(&t, "getenv"));
    }
}

/// A hidden reference that comes or goes changes no visibility a full link
/// would give, where the image shows the name hidden already; one to a
/// default definition would hide it, and one that goes may export it.
#[test]
fn hidden_references_come_and_go_without_a_full_link() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for exported in [false, true] {
        let mut t = TestDir::new();
        let main = t.pie("main.c", MAIN);
        let util = t.pie(
            "util.c",
            "__attribute__((visibility(\"hidden\"))) int helper(int x) { return x + 5; }\n\
             int other(int x) { return helper(x) * 2; }\n",
        );
        let lib = |declared: &str, body: &str| {
            format!(
                "int other(int);\n{declared}\nint value(int x) {{ return {body}; }}\n\
                 const char *greet(void) {{ return \"hi\"; }}\n"
            )
        };
        let hidden = "__attribute__((visibility(\"hidden\"))) int helper(int);";
        let inputs = [main, t.pie("lib.c", &lib(hidden, "other(x) + helper(x)")), util];
        let flags = exported.then_some("-Wl,--export-dynamic");
        let relink = |t: &TestDir| checked_log(&mut pie_command(t, "out", flags.as_slice(), &inputs));
        let runs = |t: &TestDir, expected: &str| {
            assert_eq!(stdout(&t.path("out"), &[]), format!("hi {expected}\n"));
        };
        expect_route(relink(&t), "full");
        runs(&t, "18");
        // Without the reference `helper` is hidden still, by its definition.
        // A link that exports every default name writes hidden names as
        // plain locals, which do not show that: the object that defines
        // it does.
        t.pie("lib.c", &lib("", "other(x) + 1"));
        expect_route(relink(&t), "replace");
        runs(&t, "13");
        // A reference that comes finds `helper` hidden: the image says so,
        // or the object that defines it does.
        t.pie("lib.c", &lib(hidden, "other(x) + helper(x)"));
        expect_route(relink(&t), "replace");
        runs(&t, "18");
        // Hiding `other`, which the image holds default, is a full link's.
        t.pie(
            "lib.c",
            &lib("__attribute__((visibility(\"hidden\"))) int other(int);", "other(x) + 2").replacen(
                "int other(int);\n",
                "",
                1,
            ),
        );
        let log = expect_route(relink(&t), "full");
        assert!(log.contains("undefined visibility"), "{log}");
        runs(&t, "14");
    }
}

/// A program that calls each function its arguments name, found as a
/// plugin would find it: by name, in what the image exports.
const LOOKUP: &str = r#"
#include <dlfcn.h>
#include <stdio.h>
int value(int x);
int main(int argc, char **argv) {
    void *self = dlopen(NULL, RTLD_NOW);
    fprintf(stdout, "%d", value(argc));
    for (int i = 1; i < argc; i++) {
        int (*found)(int) = (int (*)(int))dlsym(self, argv[i]);
        fprintf(stdout, " %s=%d", argv[i], found ? found(i) : -1);
    }
    fputc('\n', stdout);
    return 0;
}
"#;

#[test]
fn exported_functions_come_and_go_without_a_full_link() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for gc in [false, true] {
        let mut t = TestDir::new();
        let main = t.pie("main.c", LOOKUP);
        let lib = |extra: &[(&str, i32)]| {
            let mut source = "int value(int x) { return x + 1; }\n".to_owned();
            for (name, add) in extra {
                source += &format!("int {name}(int x) {{ return x * 2 + {add}; }}\n");
            }
            source
        };
        let inputs = [main, t.pie("lib.c", &lib(&[("first", 100)]))];
        let relink = |t: &TestDir, image: &str| {
            let mut command = driver(t, "cc");
            command.args(["-pie", "-rdynamic", "-Wl,--incremental", "-Wl,--stats", "-Wl,--no-fork"]);
            command.args(gc.then_some("-Wl,--gc-sections")).arg("-o").arg(t.path(image)).args(&inputs);
            let cached = image == "out";
            checked_log(command.env("BALD_CACHE", if cached { t.path("cache") } else { "0".into() }))
        };
        let asked = ["first", "second", "third_function", "value", "absent"];
        let patched = |t: &TestDir, expected: &str| {
            let log = expect_route(relink(t, "out"), "replace");
            compare_fresh_loads(t, relink);
            assert_eq!(stdout(&t.path("out"), &asked), expected, "{log}");
            assert_eq!(stdout(&t.path("fresh"), &asked), expected);
        };
        expect_route(relink(&t, "out"), "full");
        assert_eq!(stdout(&t.path("out"), &asked), "7 first=102 second=-1 third_function=-1 value=5 absent=-1\n");
        // Two names more: the tables that say what is exported move.
        t.pie("lib.c", &lib(&[("first", 100), ("second", 200), ("third_function", 300)]));
        patched(&t, "7 first=102 second=204 third_function=306 value=5 absent=-1\n");
        // One fewer and one changed, in the tables where they moved.
        t.pie("lib.c", &lib(&[("second", 201), ("third_function", 300)]));
        patched(&t, "7 first=-1 second=205 third_function=306 value=5 absent=-1\n");
        // Enough names at once to fill every chain of the hash table.
        let names: Vec<String> = (0..300).map(|i| format!("generated_{i}")).collect();
        let mut many: Vec<(&str, i32)> = names.iter().map(|name| (name.as_str(), 7)).collect();
        many.push(("first", 100));
        t.pie("lib.c", &lib(&many));
        expect_route(relink(&t, "out"), "replace");
        let all: Vec<&str> = names.iter().map(String::as_str).chain(asked).collect();
        let found = stdout(&t.path("out"), &all);
        assert!(found.starts_with("307 generated_0=9 generated_1=11 "), "{found}");
        assert!(found.ends_with(" generated_299=607 first=702 second=-1 third_function=-1 value=305 absent=-1\n"));
        // The image is one a full link of the same inputs could follow.
        t.pie("lib.c", &lib(&[("first", 100)]));
        patched(&t, "7 first=102 second=-1 third_function=-1 value=5 absent=-1\n");
    }
}

#[test]
fn a_patch_changes_only_the_exports_its_link_says_it_may() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let lib = |names: &[&str]| {
        let mut source = "int value(int x) { return x + 1; }\n".to_owned();
        for name in names {
            source += &format!("int {name}(int x) {{ return x * 2 + 100; }}\n");
        }
        source
    };
    let asked = ["listed", "unlisted", "used"];
    for (policy, verdict, found) in [
        // A dynamic list exports the name it lists and no other.
        ("list", "replace", "5 listed=102 unlisted=-1 used=-1\n"),
        // A version script that names a version gives each export one: a
        // full link's to write.
        ("script", "full", "5 listed=102 unlisted=104 used=-1\n"),
    ] {
        let mut t = TestDir::new();
        let main = t.pie("main.c", LOOKUP);
        let inputs = [main, t.pie("lib.c", &lib(&[]))];
        t.write("list", "{ listed; };\n");
        t.write("script", "NAMED { global: *; };\n");
        let relink = |t: &TestDir| {
            let mut command = incremental_driver(t, "cc", &["-pie"], "out", "out");
            if policy == "list" {
                command.arg(format!("-Wl,--dynamic-list={}", t.path("list").display()));
            } else {
                command.arg("-rdynamic").arg(format!("-Wl,--version-script={}", t.path("script").display()));
            }
            checked_log(command.args(&inputs))
        };
        expect_route(relink(&t), "full");
        t.pie("lib.c", &lib(&["listed", "unlisted"]));
        let log = expect_route(relink(&t), verdict);
        assert_eq!(stdout(&t.path("out"), &asked), found, "{log}");
    }
    // A shared library that uses an export keeps it: without it a full
    // link decides what becomes of the library's reference.
    let mut t = TestDir::new();
    let main = t.pie("main.c", LOOKUP);
    t.pie("lib.c", &lib(&["used", "unlisted"]));
    let plugin = t.obj("plugin.c", "int used(int);\nint plugin(int x) { return used(x); }\n", &["-fPIC"]);
    output_ok(driver(&t, "cc").arg("-shared").arg("-o").arg(t.path("libplugin.so")).arg(&plugin), "plugin");
    let inputs = [main, t.path("lib.o"), t.path("libplugin.so")];
    let relink = |t: &TestDir| driver_relink(t, &["-pie", "-rdynamic"], "out", "out", &inputs);
    expect_route(relink(&t), "full");
    t.pie("lib.c", &lib(&["used"]));
    expect_route(relink(&t), "replace");
    t.pie("lib.c", &lib(&[]));
    let log = expect_route(relink(&t), "full");
    assert!(log.contains("a shared library uses used, which goes"), "{log}");
}

/// A link with no policy for exports exports what a shared library names.
/// An object with such an export may gain a definition none names, which
/// stays unexported; one a library names takes a full link.
#[test]
fn an_object_with_an_export_gains_definitions_no_library_names() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = "int plugin(int);\nint main(int argc, char **argv) { return plugin(argc) == 0; }\n";
    let main = t.pie("main.c", main);
    let lib = |more: &str| format!("int used(int x) {{ return x * 3; }}\n{more}");
    t.pie("lib.c", &lib(""));
    let plugin = "int used(int);\n__attribute__((weak)) int late(int);\nint plugin(int x) { return used(x) + (late ? late(x) : 0); }\n";
    let plugin = t.obj("plugin.c", plugin, &["-fPIC"]);
    output_ok(driver(&t, "cc").arg("-shared").arg("-o").arg(t.path("libplugin.so")).arg(&plugin), "plugin");
    let inputs = [main, t.path("lib.o"), t.path("libplugin.so")];
    let relink = |t: &TestDir, cold: bool| {
        let mut command = driver(t, "cc");
        command.args(["-pie", "-Wl,--incremental", "-Wl,--stats", "-Wl,--no-fork", "-Wl,-rpath,$ORIGIN", "-o"]);
        let (image, cache) = if cold { (t.path("fresh"), "0".into()) } else { (t.path("out"), t.path("cache")) };
        checked_log(command.arg(&image).args(&inputs).env("BALD_CACHE", cache))
    };
    expect_route(relink(&t, false), "full");
    t.pie("lib.c", &lib("int unnamed_by_any_library(int x) { return x + 1; }\n"));
    expect_route(relink(&t, false), "replace");
    relink(&t, true);
    assert_loads_like(&t.path("out"), &t.path("fresh"));
    t.pie("lib.c", &lib("int late(int x) { return x + 2; }\n"));
    let log = expect_route(relink(&t, false), "full");
    assert!(log.contains("the image would export late to a shared library"), "{log}");
}

#[test]
fn a_shared_librarys_thread_local_is_read_through_a_slot() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    // Initial-exec as a PIE's code reads it; general-dynamic, as a static
    // library built for shared use does, is a full link's.
    for model in ["-fPIE", "-fPIC"] {
        let mut t = TestDir::new();
        let main = t.pie("main.c", MAIN);
        let shared = t.obj(
            "shared.c",
            "__thread int counter = 40;\n__thread int other = 2;\nint bump(void) { return ++counter; }\n",
            &["-fPIC"],
        );
        output_ok(driver(&t, "cc").arg("-shared").arg("-o").arg(t.path("libshared.so")).arg(&shared), "library");
        // A patch adds no import: `keeper` has the image read both already.
        let keeper = t.pie(
            "keeper.c",
            "extern __thread int counter, other;\nint bump(void);\n\
             int keep(void) { return counter; }\nint unused(void) { return other + bump(); }\n",
        );
        let flags: Vec<&str> = FLAGS.iter().copied().filter(|flag| *flag != "-fPIE").chain([model]).collect();
        let lib = |body: &str| {
            format!(
                "extern __thread int counter, other;\nint bump(void);\nint keep(void);\n\
                 int value(int x) {{ return {body}; }}\nconst char *greet(void) {{ return \"hi\"; }}\n"
            )
        };
        t.obj("lib.c", &lib("x + keep()"), &flags);
        let inputs = [main, t.path("lib.o"), keeper, t.path("libshared.so")];
        let relink = |t: &TestDir, image: &str| {
            let mut command = incremental_driver(t, "cc", &["-pie"], "out", image);
            checked_log(command.arg(format!("-Wl,-rpath,{}", t.path("").display())).args(&inputs))
        };
        expect_route(relink(&t, "out"), "full");
        assert_eq!(stdout(&t.path("out"), &[]), "hi 41\n");
        for (body, expected) in [
            ("x + counter + bump()", "hi 82\n"),
            ("x + counter + other + bump() + keep()", "hi 125\n"),
            ("x + other", "hi 3\n"),
        ] {
            t.obj("lib.c", &lib(body), &flags);
            let log = relink(&t, "out");
            // A general-dynamic access calls `__tls_get_addr` in a full
            // link, which imports it from the loader: that is not a
            // patch's to add.
            let verdict = if model == "-fPIE" { "replace" } else { "full" };
            assert_eq!(route(&log), verdict, "{model} {body}: {log}");
            compare_fresh_loads(&t, relink);
            assert_eq!(stdout(&t.path("out"), &[]), expected, "{model} {body}");
            assert_eq!(stdout(&t.path("fresh"), &[]), expected, "{model} {body}");
        }
    }
}

#[test]
fn objects_built_without_function_sections_or_unwind_tables_are_re_placed() {
    let Some((mut t, main)) = replacement_main() else { return };
    // One `.text` whose functions call each other where the assembler put
    // them, `.debug_frame` in place of `.eh_frame`, name tables and macros.
    let flags = ["-O0", "-fPIE", "-g3", "-ggnu-pubnames", "-fno-asynchronous-unwind-tables", "-fno-exceptions"];
    let lib = |extra: &str, body: &str| {
        format!(
            "static int depth(int x) {{ return x <= 0 ? 0 : 1 + depth(x - 1); }}\n{extra}\n\
             int value(int x) {{ return {body}; }}\nconst char *greet(void) {{ return \"hi\"; }}\n"
        )
    };
    let inputs = initial_link([main, t.obj("lib.c", &lib("", "depth(x) + 1"), &flags)], &t);
    assert_eq!(stdout(&t.path("out"), &[]), "hi 2\n");
    for (extra, body) in [
        ("int added(int x) { return depth(x) * 3; }", "added(x) + depth(x + 4) + 1"),
        ("int added(int x) { return depth(x) * 5; }\nint more(int x) { return added(x) + 2; }", "more(x) + depth(x)"),
        ("", "depth(x) + 7"),
    ] {
        t.obj("lib.c", &lib(extra, body), &flags);
        let (image, log) = link(&t, &inputs, false);
        assert_runs_like_fresh(&t, &inputs, &log, "replace");
        // Each function's frame description is the one for where it is now.
        let frames = Command::new("readelf").arg("--debug-dump=frames").arg(&image).output().unwrap();
        let frames = String::from_utf8_lossy(&frames.stdout).into_owned();
        let symbols = Command::new("nm").arg(&image).output().unwrap();
        let value = String::from_utf8_lossy(&symbols.stdout)
            .lines()
            .find_map(|line| line.strip_suffix(" T value").map(str::to_owned))
            .expect("value is defined");
        let described = frames.lines().filter(|line| line.contains(&format!("pc={value}.."))).count();
        assert!(described <= 1, "{frames}");
    }
}

#[test]
fn an_objects_initializers_keep_their_place_among_the_others() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for pie in ["-pie", "-no-pie"] {
        let model = if pie == "-pie" { "-fPIE" } else { "-fno-pie" };
        let flags = ["-O0", model, "-fasynchronous-unwind-tables", "-ffunction-sections", "-fdata-sections"];
        let mut t = TestDir::new();
        // Each object's constructor multiplies or adds: the order shows.
        let main = t.obj(
            "main.c",
            "#include <stdio.h>\nextern int state;\nint value(int);\n\
             __attribute__((constructor)) static void first(void) { state += 1; }\n\
             int main(int argc, char **argv) { (void)argv; printf(\"%d %d\\n\", state, value(argc)); return 0; }\n",
            &flags,
        );
        let last = t.obj(
            "last.c",
            "extern int state;\n__attribute__((constructor)) static void third(void) { state *= 10; }\n",
            &flags,
        );
        let lib = |constructors: &str, body: &str| {
            format!("int state = 1;\n{constructors}\nint value(int x) {{ return {body}; }}\n")
        };
        let second = |by: i32| format!("__attribute__((constructor)) static void second(void) {{ state *= {by}; }}");
        let inputs = [main, t.obj("lib.c", &lib(&second(3), "x + 1"), &flags), last];
        let relink = |t: &TestDir, image: &str| driver_relink(t, &[pie], "out", image, &inputs);
        let check = |t: &TestDir, verdict: &str, expected: &str| {
            let log = relink(t, "out");
            assert_eq!(route(&log), verdict, "{pie}: {log}");
            compare_fresh_loads(t, relink);
            assert_eq!(stdout(&t.path("out"), &[]), expected, "{pie}: {log}");
            assert_eq!(stdout(&t.path("fresh"), &[]), expected);
        };
        check(&t, "full", "60 2\n");
        // The constructor changes and its function moves: its entry in
        // the array is still between the other two.
        t.obj("lib.c", &lib(&second(5), "x + state"), &flags);
        check(&t, "replace", "100 101\n");
        t.obj("lib.c", &lib(&second(7), "x + 2"), &flags);
        check(&t, "replace", "140 3\n");
        // One more or one fewer goes among them in the link's order.
        let two = format!("{}\n__attribute__((constructor)) static void extra(void) {{ state += 4; }}", second(7));
        t.obj("lib.c", &lib(&two, "x + 2"), &flags);
        check(&t, "replace", "180 3\n");
        t.obj("lib.c", &lib("", "x + 2"), &flags);
        check(&t, "replace", "20 3\n");
    }
}

/// GNU ld's symbol table names an import with its version, and LLD's
/// without: a patch that adds one names it as the image's link would.
#[test]
fn a_patch_names_a_new_import_as_the_images_linker_does() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for lld in [false, true] {
        let mut t = TestDir::new();
        let main = "int value(int);\nint main(int argc, char **argv) { (void)argv; return value(argc); }\n";
        let inputs = [t.pie("main.c", main), t.path("lib.o")];
        t.pie("lib.c", "int value(int x) { volatile int y = x; return y + 1; }\n");
        let relink = |t: &TestDir, image: &str| {
            let mut command = driver(t, "cc");
            if lld {
                bald_as(&t.path("bdir"), "ld.lld");
                command.arg("-fuse-ld=lld");
            }
            command.args(["-pie", "-Wl,--incremental", "-Wl,--stats", "-Wl,--no-fork"]);
            let cache = if image == "out" { t.path("cache") } else { "0".into() };
            checked_log(command.arg("-o").arg(t.path(image)).args(&inputs).env("BALD_CACHE", cache))
        };
        expect_route(relink(&t, "out"), "full");
        t.pie("lib.c", "#include <stdio.h>\nint value(int x) { puts(\"edited\"); return x + 1; }\n");
        expect_route(relink(&t, "out"), "replace");
        compare_fresh_loads(&t, relink);
        let named = |image: &str| {
            let symbols = bald_test_support_base::elf_tools::readelf_stdout(&["-sW"], &t.path(image));
            let table = symbols.split("'.symtab'").nth(1).unwrap_or_default();
            let name = table.lines().filter_map(|line| line.split_whitespace().nth(7)).find(|n| n.starts_with("puts"));
            name.map(str::to_owned)
        };
        assert_eq!(named("out"), named("fresh"));
        assert_eq!(named("out").is_some_and(|name| name.contains('@')), !lld);
    }
}

#[test]
fn a_patch_imports_what_its_objects_newly_use() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let main = "int value(int);\nint main(int argc, char **argv) { (void)argv; return value(argc); }\n";
    // Position-independent, so that data a library defines is read
    // through the GOT and not copied into the image.
    let flags = ["-O0", "-fPIC", "-fasynchronous-unwind-tables", "-ffunction-sections", "-fdata-sections"];
    let printing = "#include <math.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n\
        __attribute__((weak)) int abs(int);\n__attribute__((weak)) int defined_nowhere(int);\n\
        int value(int x) {\n    char text[64];\n    volatile double root = 16.0 * x;\n\
        snprintf(text, sizeof text, \"%s %d\", getenv(\"BALD_TEST_UNSET\") ? \"set\" : \"unset\", x);\n\
        puts(text);\n    fprintf(stdout, \"%d %d %d\\n\", abs ? abs(-7) : 0, defined_nowhere ? 1 : 0, (int)sqrt(root));\n\
        return (int)strlen(text);\n}\n";
    for needed in [true, false] {
        let mut t = TestDir::new();
        let inputs = [t.obj("main.c", main, &flags), t.path("lib.o")];
        t.obj("lib.c", "int value(int x) { volatile int y = x; return y + 1; }\n", &flags);
        let relink = |t: &TestDir, image: &str| {
            let mut command = driver(t, "cc");
            // Exporting, so that the imports are numbered among other symbols.
            command.args(["-pie", "-rdynamic", "-Wl,--incremental", "-Wl,--stats", "-Wl,--no-fork"]);
            // Without it the link drops the math library, which nothing uses yet.
            command.args(needed.then_some("-Wl,--no-as-needed")).arg("-o").arg(t.path(image)).args(&inputs).arg("-lm");
            let cached = image == "out";
            checked_log(command.env("BALD_CACHE", if cached { t.path("cache") } else { "0".into() }))
        };
        let run = |t: &TestDir, image: &str| {
            let out = Command::new(t.path(image)).env("LD_BIND_NOW", "1").output().unwrap();
            (out.status.code(), String::from_utf8_lossy(&out.stdout).into_owned())
        };
        expect_route(relink(&t, "out"), "full");
        assert_eq!(run(&t, "out"), (Some(2), String::new()));
        // Functions, a variable, a weak reference, a library the image
        // loads but used nothing of, and versions it did not require.
        t.obj("lib.c", printing, &flags);
        let log = expect_route(relink(&t, "out"), if needed { "replace" } else { "full" });
        assert_eq!(log.contains("sqrt is in a library the image does not load"), !needed, "{log}");
        compare_fresh_loads(&t, relink);
        assert_eq!(run(&t, "out"), (Some(7), "unset 1\n7 0 4\n".to_owned()), "{log}");
        assert_eq!(run(&t, "out"), run(&t, "fresh"));
        if !needed {
            continue;
        }
        // The loader's tables are as a full link's: every import with its
        // binding and the version its library defines it with, and the
        // versions required of each library.
        let listed = |t: &TestDir, image: &str| {
            let read = |arguments: &[&str]| {
                let out = Command::new("readelf").args(arguments).arg(t.path(image)).output().unwrap();
                String::from_utf8_lossy(&out.stdout).into_owned()
            };
            let mut lines: Vec<String> = (read(&["--dyn-syms", "-W"]).lines())
                .filter(|line| line.contains(" UND ") && !line.contains(" LOCAL "))
                .filter_map(|line| {
                    Some(format!("{} {}", line.split_whitespace().nth(4)?, line.split_whitespace().nth(7)?))
                })
                .collect();
            let versions = read(&["-V", "-W"]);
            let required = versions.lines().filter(|line| line.contains("File: ") || line.contains("Name: "));
            lines.extend(required.map(|line| line.split_whitespace().skip(1).take(3).collect::<Vec<_>>().join(" ")));
            lines.sort();
            lines
        };
        assert_eq!(listed(&t, "out"), listed(&t, "fresh"));
        assert!(listed(&t, "out").iter().any(|line| line == "WEAK defined_nowhere"), "{:?}", listed(&t, "out"));
        // What is loaded with the image may define the name nothing did.
        let late = t.obj("late.c", "int defined_nowhere(int x) { return x; }\n", &["-fPIC"]);
        output_ok(driver(&t, "cc").arg("-shared").arg("-o").arg(t.path("late.so")).arg(&late), "library");
        let preloaded = Command::new(t.path("out")).env("LD_PRELOAD", t.path("late.so")).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&preloaded.stdout), "unset 1\n7 1 4\n");
        // One more, in the tables where the last patch left them.
        let more = "return (int)strtol(text + 6, 0, 10) + 33 + (int)strlen(text);";
        t.obj("lib.c", &printing.replace("return (int)strlen(text);", more), &flags);
        let log = expect_route(relink(&t, "out"), "replace");
        assert_eq!(run(&t, "out"), (Some(41), "unset 1\n7 0 4\n".to_owned()), "{log}");
        compare_fresh_loads(&t, relink);
        assert_eq!(listed(&t, "out"), listed(&t, "fresh"));
        // Nothing uses them any more: the patch takes its imports out, and
        // the versions only they required.
        t.obj("lib.c", "int value(int x) { volatile int y = x; return y + 3; }\n", &flags);
        expect_route(relink(&t, "out"), "replace");
        compare_fresh_loads(&t, relink);
        assert_eq!(run(&t, "out"), (Some(4), String::new()));
        assert_eq!(listed(&t, "out"), listed(&t, "fresh"));
        assert!(!listed(&t, "out").iter().any(|line| line.contains("puts") || line.contains("GLIBC_2.4")));
        // And puts them back.
        t.obj("lib.c", printing, &flags);
        let log = expect_route(relink(&t, "out"), "replace");
        compare_fresh_loads(&t, relink);
        assert_eq!(run(&t, "out"), (Some(7), "unset 1\n7 0 4\n".to_owned()), "{log}");
        assert_eq!(listed(&t, "out"), listed(&t, "fresh"));
    }
}

#[test]
fn assembly_that_may_read_where_it_runs_leaves_no_jump_behind() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    // `value` calls a local routine the assembler binds without a
    // relocation. Compiled code may do that and leave a jump where it was;
    // assembly may be using the return address, so its section moves whole
    // and what calls it is laid out again, to call it where it is.
    let assembly = |pad: usize, add: i32| {
        format!(
            ".text\n.globl value\n.type value,@function\nvalue:\n  endbr64\n  call helper\n  add ${add}, %eax\n{}  ret\n\
             .type helper,@function\nhelper:\n  mov %edi, %eax\n  ret\n.size value, .-value\n\
             .section .note.GNU-stack,\"\",@progbits\n",
            "  nop\n".repeat(pad)
        )
    };
    let mut t = TestDir::new();
    let main = t.pie("main.c", MAIN);
    let greet = t.pie("greet.c", "const char *greet(void) { return \"hi\"; }\n");
    let assemble = |t: &TestDir, text: &str| {
        t.write("lib.s", text);
        output_ok(driver(t, "cc").arg("-c").arg(t.path("lib.s")).arg("-o").arg(t.path("lib.o")), "assemble");
    };
    assemble(&t, &assembly(0, 1));
    let inputs = initial_link([main, t.path("lib.o"), greet], &t);
    assert_eq!(stdout(&t.path("out"), &[]), "hi 2\n");
    // Grown past its place, `value` would have to move.
    assemble(&t, &assembly(64, 5));
    relink_reporting(&t, &inputs, "replace", "1 added from unchanged inputs");
    assert_eq!(stdout(&t.path("out"), &[]), "hi 6\n");
}

#[test]
fn the_loader_view_tells_images_apart() {
    let Some((mut t, main)) = replacement_main() else { return };
    let plain = t.pie("plain.c", "int value(int x) { return x; }\nconst char *greet(void) { return \"hi\"; }\n");
    let other = t.pie(
        "other.c",
        "#include <stdlib.h>\n__thread int counter;\n__attribute__((weak)) int nowhere(int);\n\
         __attribute__((constructor)) static void start(void) { counter = 1; }\n\
         int value(int x) { return x + counter + (getenv(\"BALD_UNSET\") != 0) + (nowhere ? 1 : 0); }\n\
         const char *greet(void) { return \"hi\"; }\n",
    );
    let (image, _) = link(&t, &[main.clone(), plain], true);
    let view = loader_view(&image);
    for expected in [
        "dynamic NEEDED Shared library: [libc.so.6]",
        "dynamic symbol puts@GLIBC_2.2.5 FUNC GLOBAL DEFAULT undefined",
        "version libc.so.6 GLIBC_2.2.5 none",
        "segment GNU_STACK RW",
        "segment INTERP",
        "relocation binds puts@GLIBC_2.2.5",
        "Type: DYN (Position-Independent Executable file)",
    ] {
        assert!(view.iter().any(|line| line == expected), "no {expected:?} in {view:#?}");
    }
    std::fs::rename(&image, t.path("plain")).unwrap();
    let (image, _) = link(&t, &[main, other], true);
    let (plain, other) = (loader_view(&t.path("plain")), loader_view(&image));
    let more: Vec<&String> = other.iter().filter(|line| !plain.contains(line)).collect();
    for expected in [
        "dynamic symbol getenv@GLIBC_2.2.5 FUNC GLOBAL DEFAULT undefined",
        "dynamic symbol nowhere NOTYPE WEAK DEFAULT undefined",
        "relocation binds getenv@GLIBC_2.2.5",
        "relocation binds nowhere",
        "segment TLS 0x000004 0x4",
    ] {
        assert!(more.iter().any(|line| *line == expected), "no {expected:?} in {more:#?}");
    }

    // What the program would only show by a fault it does not have: which
    // memory it may write, and the word a relocation fills.
    let lib = t.pie("lib.c", "int datum = 1;\nint *const table[2] = {0, &datum};\n");
    output_ok(driver(&t, "cc").arg("-shared").arg(&lib).arg("-o").arg(t.path("lib.so")), "link");
    let whole = std::fs::read(t.path("lib.so")).unwrap();
    let plain = loader_view(&t.path("lib.so"));
    let changed = |edit: &dyn Fn(&mut [u8])| {
        let mut bytes = whole.clone();
        edit(&mut bytes);
        std::fs::write(t.path("changed.so"), bytes).unwrap();
        let view = loader_view(&t.path("changed.so"));
        let only = |a: &[String], b: &[String]| a.iter().filter(|line| !b.contains(line)).cloned().collect::<Vec<_>>();
        (only(&view, &plain), only(&plain, &view))
    };
    let headers = Le::get_at::<u64>(&whole, 32) as usize;
    let header = |kind: u32, flags: u32| {
        (0..usize::from(Le::get_at::<u16>(&whole, 56)))
            .map(|index| headers + 56 * index)
            .find(|&at| Le::get_at::<u32>(&whole, at) == kind && Le::get_at::<u32>(&whole, at + 4) == flags)
            .unwrap()
    };
    let (more, _) = changed(&|bytes| Le::put_at(bytes, header(1, 5) + 4, 7u32));
    assert!(more.contains(&"segment LOAD lets .text be written".to_owned()), "{more:#?}");
    let (more, _) = changed(&|bytes| Le::put_at(bytes, header(1, 6) + 4, 7u32));
    assert!(more.contains(&"segment LOAD lets .data be run".to_owned()), "{more:#?}");
    let (more, fewer) = changed(&|bytes| Le::put_at(bytes, header(0x6474_e552, 4) + 40, 0u64));
    assert!(more.contains(&"segment GNU_RELRO leaves out .dynamic".to_owned()), "{more:#?}");
    assert!(fewer.contains(&"segment GNU_RELRO protects table".to_owned()), "{fewer:#?}");
    let view = Elf64View::parse(&whole).unwrap();
    let records = view.sections().find(|section| view.section_name_eq(*section, b".rela.dyn")).unwrap();
    let named = (records.file_range(whole.len()).unwrap().step_by(24))
        .find(|&at| Le::get_at::<u32>(&whole, at + 8) == 1)
        .unwrap();
    let (more, fewer) = changed(&|bytes| Le::put_at(bytes, named + 16, 8u64));
    assert_eq!(more, ["relocation R_X86_64_64 fills table+0x8 with datum+8 (1)"]);
    assert_eq!(fewer, ["relocation R_X86_64_64 fills table+0x8 with datum+0 (1)"]);
}

#[test]
fn a_definition_that_turns_weak_is_chosen_again() {
    let Some((mut t, main)) = replacement_main() else { return };
    // Two definitions of `pick`: the strong one wins. Once it is weak too,
    // the first in the link does, which only a full link finds.
    let first = t.pie("first.c", "__attribute__((weak, noinline)) int pick(int x) { return x + 10; }\n");
    let lib = |attribute: &str, add: i32| {
        format!(
            "{attribute} int pick(int x) {{ return x + {add}; }}\n\
             int value(int x) {{ return pick(x); }}\nconst char *greet(void) {{ return \"hi\"; }}\n"
        )
    };
    let inputs = initial_link([main, first, t.pie("lib.c", &lib("__attribute__((noinline))", 20))], &t);
    assert_eq!(stdout(&t.path("out"), &[]), "hi 21\n");
    // Still strong: it stays the image's.
    t.pie("lib.c", &lib("__attribute__((noinline))", 30));
    let (_, log) = link(&t, &inputs, false);
    assert_ne!(route(&log), "full", "{log}");
    assert_eq!(stdout(&t.path("out"), &[]), "hi 31\n");
    t.pie("lib.c", &lib("__attribute__((weak, noinline))", 40));
    relink_reporting(&t, &inputs, "full", "a definition that may have turned weak");
    assert_eq!(stdout(&t.path("out"), &[]), "hi 11\n");
}

#[test]
fn a_newly_used_name_binds_to_the_definition_a_link_chooses() {
    let Some((mut t, main)) = replacement_main() else { return };
    // Two definitions of `pick`, the weak one first and hidden, which
    // hides the name: an exporting link then holds it as a local, and a
    // patch finds its definition in the inputs. The strong one is the
    // link's choice.
    let weak = t.pie(
        "weak.c",
        "__attribute__((weak, visibility(\"hidden\"), noinline)) int pick(int x) { return x + 10; }\n\
         int through_weak(int x) { return pick(x); }\n",
    );
    let strong = t.pie("strong.c", "__attribute__((noinline)) int pick(int x) { return x + 20; }\n");
    let lib = |body: &str| {
        format!("int pick(int);\nint value(int x) {{ return {body}; }}\nconst char *greet(void) {{ return \"hi\"; }}\n")
    };
    let inputs = [main, t.pie("lib.c", &lib("x + 1")), weak, strong];
    let relink = |t: &TestDir, image: &str| driver_relink(t, &["-pie", "-rdynamic"], "out", image, &inputs);
    expect_route(relink(&t, "out"), "full");
    assert_eq!(stdout(&t.path("out"), &[]), "hi 2\n");
    t.pie("lib.c", &lib("pick(x)"));
    let log = relink(&t, "out");
    relink(&t, "fresh");
    assert_eq!(stdout(&t.path("fresh"), &[]), "hi 21\n");
    assert_eq!(stdout(&t.path("out"), &[]), "hi 21\n", "{log}");
    assert_loads_like(&t.path("out"), &t.path("fresh"));
}

/// Planning a larger TLS block restarts the patch with every object that
/// reads it. The attempt must not count as a previous refusal of itself.
#[test]
fn a_template_retry_does_not_consume_its_own_backoff() {
    let Some((mut t, main)) = replacement_main() else { return };
    let lib = |n| {
        format!(
            "__thread int data[{n}] = {{7}}; int value(int x) {{ return data[x % {n}]; }}\n\
         const char *greet(void) {{ return \"hi\"; }}\n"
        )
    };
    let inputs = [main, t.pie("lib.c", &lib(1))];
    link(&t, &inputs, false);
    t.pie("lib.c", &lib(3));
    assert_runs_like_fresh(&t, &inputs, &spaced_relink(&t, &inputs), "replace");
}

/// Growing one object's TLS also brings in the unchanged TLS owner. Only
/// that second plan sees the owner's custom section and must refuse it.
#[test]
fn a_template_retry_can_refuse_an_adopted_owner() {
    let Some((mut t, main)) = replacement_main() else { return };
    let other = t.pie(
        "other.c",
        r#"
        __thread int other_tls __attribute__((section(".private_tls"))) = 42;
        int read_other(void) { return other_tls; }
    "#,
    );
    let lib = |n| {
        format!(
            "int read_other(void); __thread int data[{n}] = {{7}};\n\
             int value(int x) {{ return data[x % {n}] + read_other(); }}\n{GREET}"
        )
    };
    let inputs = [main, t.pie("lib.c", &lib(1)), other];
    link(&t, &inputs, false);
    t.pie("lib.c", &lib(3));
    let log = spaced_relink(&t, &inputs);
    assert!(log.contains("1 objects changed, 1 added from unchanged inputs"), "{log}");
    assert!(log.contains("thread-local data in a section of its own name needs a full link"), "{log}");
    assert_runs_like_fresh(&t, &inputs, &log, "full");
}

#[test]
fn a_thread_locals_alignment_is_the_blocks() {
    let Some((mut t, main)) = replacement_main() else { return };
    // The same sixteen bytes, aligned to 4, to 64 and to 4 again: the
    // loader aligns each thread's block as the image says, and pads it.
    let lib = |aligned: &str, add: i32| {
        format!(
            "{aligned} __thread int counter[4] = {{1, 2, 3, 4}};\n\
             int value(int x) {{ return counter[x & 3] + {add} + (int)((unsigned long)counter & 63); }}\n\
             const char *greet(void) {{ return \"hi\"; }}\n"
        )
    };
    let inputs = initial_link([main, t.pie("lib.c", &lib("", 0))], &t);
    // Only the code changes: the block is what it was.
    t.pie("lib.c", &lib("", 100));
    let (_, log) = link(&t, &inputs, false);
    assert_ne!(route(&log), "full", "{log}");
    for (aligned, add) in [("_Alignas(64)", 200), ("", 300)] {
        t.pie("lib.c", &lib(aligned, add));
        // The loader aligns each thread's block as the image says: the
        // template is laid out afresh, with the alignment a full link's has.
        relink_and_compare(&t, &inputs, "replace");
    }
    Command::new(t.path("out")).checked_output();
}

/// What follows the thread-local template in memory starts at the address
/// of its zero-filled part, which takes no room there: a changed object's
/// relocated constants at such an address are not thread-local data of its
/// own, and its edit leaves each thread's block, and the objects that have
/// part in it, alone.
#[test]
fn what_shares_the_zeroed_templates_addresses_is_not_thread_local_data() {
    let Some((mut t, main)) = replacement_main() else { return };
    let other = t.pie("other.c", "__thread char zeros[512];\nchar *zero(void) { return zeros; }\n");
    let lib = |add: i32| {
        format!(
            "char *zero(void);\n__thread int seed = 7;\n\
             static const char *const names[] = {{\"a\", \"b\"}};\n\
             int value(int x) {{ return seed + zero()[x & 1] + names[x & 1][0] + {add}; }}\n\
             const char *greet(void) {{ return \"hi\"; }}\n"
        )
    };
    let inputs = initial_link([main, t.pie("lib.c", &lib(0)), other], &t);
    for add in [100, 200] {
        let log = relink_edit(&mut t, &inputs, "lib.c", &lib(add), "replace");
        // Laid out afresh, the template takes the other object with it.
        assert!(!log.contains("1 objects changed, 1 added"), "{log}");
    }
}

#[test]
fn a_changed_objects_weak_hidden_copy_yields_to_the_strong_one() {
    let Some((mut t, main)) = replacement_main() else { return };
    // The changed object holds the weak hidden `pick` itself. An exporting
    // link wrote the strong one as a local, so the image has no global of
    // the name: the patch must not take the changed object's copy for it.
    // Each change adds a function, which re-places the object.
    let weak = |add: i32| {
        let extra = if add == 0 { "" } else { "int extra_weak(int x) { return pick(x) * 3; }\n" };
        format!(
            "__attribute__((weak, visibility(\"hidden\"), noinline)) int pick(int x) {{ return x + 10; }}\n\
             int through_weak(int x) {{ return pick(x) + {add}; }}\n{extra}"
        )
    };
    t.pie("weak.c", &weak(0));
    let strong = t.pie("strong.c", "__attribute__((noinline)) int pick(int x) { return x + 20; }\n");
    // Another changed object calls it by name.
    let lib = |add: i32| {
        let extra = if add == 0 { "" } else { "int extra_lib(int x) { return pick(x) * 5; }\n" };
        format!(
            "int through_weak(int);\nint pick(int);\n\
             int value(int x) {{ return through_weak(x) + pick(x) + {add}; }}\n\
             const char *greet(void) {{ return \"hi\"; }}\n{extra}"
        )
    };
    let inputs = [main, t.pie("lib.c", &lib(0)), t.path("weak.o"), strong];
    let relink = |t: &TestDir, image: &str| driver_relink(t, &["-pie", "-rdynamic"], "out", image, &inputs);
    expect_route(relink(&t, "out"), "full");
    assert_eq!(stdout(&t.path("out"), &[]), "hi 42\n");
    t.pie("weak.c", &weak(100));
    t.pie("lib.c", &lib(1000));
    let log = relink(&t, "out");
    relink(&t, "fresh");
    assert_eq!(stdout(&t.path("fresh"), &[]), "hi 1142\n");
    assert_eq!(stdout(&t.path("out"), &[]), "hi 1142\n", "{log}");
    assert_loads_like(&t.path("out"), &t.path("fresh"));
}

/// A global whose data outgrows its place moves, and the unchanged objects
/// that read it are laid out again: nothing forwards a read of data.
#[test]
fn grown_data_moves_with_the_objects_that_read_it() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.pie(
        "main.c",
        "#include <stdio.h>\n\
         extern int table[]; extern int count; extern char zeroed[]; extern int zeros;\n\
         extern int *third; int doubled(void); int *where(void); int plugin(void);\n\
         int *kept = table;\n\
         int main(void) {\n\
           int sum = 0, clear = 1;\n\
           for (int i = 0; i < count; i++) sum += table[i];\n\
           for (int i = 0; i < zeros; i++) clear &= zeroed[i] == 0;\n\
           printf(\"%d %d %d %d %d %d %d\\n\", sum, doubled(), *third, kept[1], where() == table, clear, plugin());\n\
           return 0;\n\
         }\n",
    );
    let other = t.pie(
        "other.c",
        "extern int table[]; extern int count;\n\
         int *third = &table[2];\n\
         int doubled(void) { int sum = 0; for (int i = 0; i < count; i++) sum += 2 * table[i]; return sum; }\n",
    );
    // A shared library reads the table by name, through the image's export.
    let plugin = t.obj("plugin.c", "extern int table[]; int plugin(void) { return table[0] * 1000; }\n", &["-fPIC"]);
    output_ok(driver(&t, "cc").arg("-shared").arg("-o").arg(t.path("libplugin.so")).arg(&plugin), "plugin");
    let data = |values: &[i32], zeros: usize| {
        let values: Vec<String> = values.iter().map(i32::to_string).collect();
        format!(
            "int table[] = {{{}}};\nint count = sizeof table / sizeof *table;\n\
             char zeroed[{zeros}];\nint zeros = {zeros};\nint *where(void) {{ return table; }}\n",
            values.join(", ")
        )
    };
    t.pie("data.c", &data(&[1, 2, 3], 8));
    let inputs = [main, other, t.path("data.o"), t.path("libplugin.so")];
    let relink = |t: &TestDir, image: &str, more: &[&str]| {
        let mut command = driver(t, "cc");
        // (`-rdynamic` would export `_end` too, and a patch cannot move it.)
        command.args(["-pie", "-Wl,--incremental", "-Wl,--stats", "-Wl,--no-fork", "-Wl,-rpath,$ORIGIN"]);
        let cache = if image == "out" { t.path("cache") } else { "0".into() };
        let out = command.args(more).arg("-o").arg(t.path(image)).args(&inputs).env("BALD_CACHE", cache).output();
        let out = out.unwrap();
        assert_success(&out);
        String::from_utf8_lossy(&out.stderr).into_owned()
    };
    expect_route(relink(&t, "out", &[]), "full");
    assert_eq!(stdout(&t.path("out"), &[]), "6 12 3 2 1 1 1000\n");
    // Grown, grown again, and shrunk: initialized and zero-filled data.
    for (values, zeros, says) in [
        (&[7, 2, 3, 4, 5, 6][..], 8, "27 54 3 2 1 1 7000\n"),
        (&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12][..], 4096, "78 156 3 2 1 1 1000\n"),
        (&[4, 5, 6][..], 16, "15 30 6 5 1 1 4000\n"),
    ] {
        t.pie("data.c", &data(values, zeros));
        let log = expect_route(relink(&t, "out", &[]), "replace");
        relink(&t, "fresh", &[]);
        assert_eq!(stdout(&t.path("fresh"), &[]), says);
        assert_eq!(stdout(&t.path("out"), &[]), says, "{log}");
        assert_loads_like(&t.path("out"), &t.path("fresh"));
    }
    // Another name the link gave the data would be left where it was.
    let alias = ["-Wl,--defsym=alias=table"];
    t.pie("data.c", &data(&[1, 2, 3], 8));
    expect_route(relink(&t, "out", &alias), "full");
    t.pie("data.c", &data(&[1, 2, 3, 4, 5, 6, 7, 8, 9], 8));
    let log = relink(&t, "out", &alias);
    assert!(log.contains("a name the link itself refers to would move"), "{log}");
    assert_eq!(stdout(&t.path("out"), &[]), "45 90 3 2 1 1 1000\n");
}

/// An object's hidden definition hides the name for the whole link, even
/// where another object's wins. When that view goes, a full link exports
/// the name again; while another object still hides it, nothing changes.
#[test]
fn a_dropped_hidden_definition_no_longer_hides_the_name() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for still_hidden in [false, true] {
        let mut t = TestDir::new();
        let main = t.pie("main.c", MAIN);
        let strong = t.pie("strong.c", "__attribute__((noinline)) int pick(int x) { return x + 20; }\n");
        let hides = "__attribute__((weak, visibility(\"hidden\"), noinline)) int pick(int x) { return x + 10; }\n";
        let other = t.pie("other.c", &format!("{}int other(int x) {{ return pick(x); }}\n", hides));
        let lib = |hidden: bool, add: i32| {
            format!(
                "{}int value(int x) {{ return x + {add}; }}\n\
                 const char *greet(void) {{ return \"hi\"; }}\nint extra{add}(int x) {{ return x; }}\n",
                if hidden { hides } else { "" }
            )
        };
        t.pie("lib.c", &lib(true, 0));
        let mut inputs = vec![main, t.path("lib.o"), strong];
        inputs.extend(still_hidden.then_some(other));
        let relink = |t: &TestDir, image: &str| driver_relink(t, &["-pie", "-rdynamic"], "out", image, &inputs);
        expect_route(relink(&t, "out"), "full");
        t.pie("lib.c", &lib(false, 100));
        let log = expect_route(relink(&t, "out"), if still_hidden { "replace" } else { "full" });
        assert_eq!(log.contains("pick loses the view that hid it"), !still_hidden, "{log}");
        relink(&t, "fresh");
        assert_eq!(stdout(&t.path("out"), &[]), "hi 101\n", "{log}");
        assert_loads_like(&t.path("out"), &t.path("fresh"));
    }
}

/// A version script that keeps a few names global and makes the rest
/// local: the image holds those as plain locals, which a patch finds
/// through the link's records, exports only what the script keeps, and
/// writes the rest local again.
#[test]
fn a_version_scripts_local_names_are_found_and_stay_local() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for flavour in ["ld", "ld.lld"] {
        let clang = available("clang");
        if flavour == "ld.lld" && !clang {
            continue;
        }
        let mut t = TestDir::new();
        bald_as(t.dir.path(), "ld.lld");
        t.write("script", "{ global: keep*; local: *; };\n");
        let main = t.pie(
            "main.c",
            "#include <stdio.h>\nint value(int); int shared(int); int keep_shared(int);\n\
             int main(void) { printf(\"%d\\n\", value(1) + shared(1) + keep_shared(1)); return 0; }\n",
        );
        // Two objects define `shared` and `keep_shared` weakly: the first
        // one's wins, which the script makes local.
        let twin = "__attribute__((weak, noinline)) int shared(int x) { return x + 7; }\n\
                    __attribute__((weak, noinline)) int keep_shared(int x) { return x + 9; }\n";
        let first = t.pie("first.c", &format!("{twin}int first(int x) {{ return shared(x); }}\n"));
        let lib = |body: &str, more: &str| {
            format!(
                "{twin}int helper(int x) {{ return x * 2; }}\n\
                 __attribute__((visibility(\"hidden\"))) int hidden(int x) {{ return x * 3; }}\n\
                 __attribute__((visibility(\"protected\"))) int guarded(int x) {{ return x * 5; }}\n\
                 int keep_value(int x) {{ return x + 1; }}\n\
                 int first(int); int keep_more(int); int more(int);\n\
                 int value(int x) {{ return {body}; }}\n{more}"
            )
        };
        t.pie("lib.c", &lib("helper(x) + hidden(x) + guarded(x)", ""));
        let inputs = [main, first, t.path("lib.o")];
        let relink = |t: &TestDir, image: &str| {
            let mut command = driver(t, if flavour == "ld" { "cc" } else { "clang" });
            if flavour == "ld.lld" {
                command.arg("-fuse-ld=lld").arg(format!("--ld-path={}", t.path("ld.lld").display()));
            }
            command.args(["-pie", "-rdynamic", "-Wl,--incremental", "-Wl,--stats", "-Wl,--no-fork"]);
            command.arg(format!("-Wl,--version-script={}", t.path("script").display()));
            let cache = if image == "out" { t.path("cache") } else { "0".into() };
            checked_log(command.arg("-o").arg(t.path(image)).args(&inputs).env("BALD_CACHE", cache))
        };
        expect_route(relink(&t, "out"), "full");
        assert_eq!(stdout(&t.path("out"), &[]), "28\n");
        // New names the script keeps and makes local, a call to another
        // object's local-made name, and then all of them gone again.
        for (body, more, says) in [
            (
                "helper(x) + hidden(x) + guarded(x) + keep_more(x) + more(x) + first(x) + shared(x)",
                "int keep_more(int x) { return x + 100; }\nint more(int x) { return x + 1000; }\n\
                 int keep_data[3] = {1, 2, 3};\nint data[3] = {4, 5, 6};\n",
                "1146\n",
            ),
            ("helper(x) + hidden(x) + guarded(x) + 1", "", "29\n"),
        ] {
            t.pie("lib.c", &lib(body, more));
            let log = relink(&t, "out");
            assert_eq!(route(&log), "replace", "{flavour}: {log}");
            relink(&t, "fresh");
            assert_eq!(stdout(&t.path("fresh"), &[]), says);
            assert_eq!(stdout(&t.path("out"), &[]), says, "{flavour}: {log}");
            assert_loads_like(&t.path("out"), &t.path("fresh"));
        }
    }
}

/// One object without the CET property note leaves the image without it,
/// though every other object has it. A changed object whose note is what
/// it was changes nothing in what the link merges; one that gains the
/// note may, and links in full.
#[test]
fn an_unchanged_property_note_merges_as_it_did() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let noted = [FLAGS, &["-fcf-protection=full"]].concat();
    let plain = [FLAGS, &["-fcf-protection=none"]].concat();
    let main = t.obj("main.c", MAIN, &noted);
    let bare = t.obj("bare.c", "int bare(int x) { return x; }\n", &plain);
    let lib = |add: i32| {
        format!(
            "int value(int x) {{ return x + {add}; }}\nconst char *greet(void) {{ return \"hi\"; }}\n\
             int more{add}(int x) {{ return x; }}\n"
        )
    };
    let inputs = initial_link([main, t.obj("lib.c", &lib(1), &noted), bare], &t);
    t.obj("lib.c", &lib(2), &noted);
    relink_and_compare(&t, &inputs, "replace");
    // Without the note it is one more object that keeps the property off.
    t.obj("lib.c", &lib(3), &plain);
    relink_and_compare(&t, &inputs, "replace");
    // With it again, it may have been the last one without.
    t.obj("lib.c", &lib(4), &noted);
    relink_reporting(&t, &inputs, "full", "changed GNU properties need a full link");
}

/// A GNU link that exports dynamically writes a hidden name local with its
/// visibility cleared, so the image does not show what a hidden reference
/// that goes leaves behind. The other objects do: while one still hides
/// the name the patch is made, and when the reference was the only view
/// that hid it, the name is global and exported again, in a full link.
#[test]
fn a_dropped_hidden_reference_is_judged_by_the_other_views() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for hidden_definition in [true, false] {
        let mut t = TestDir::new();
        let main = t.pie("main.c", MAIN);
        let attribute = if hidden_definition { "__attribute__((visibility(\"hidden\"))) " } else { "" };
        let helper = t.pie("helper.c", &format!("{attribute}int helper(int x) {{ return x + 20; }}\n"));
        let lib = |calls: bool, add: i32| {
            let (declared, body) = if calls {
                ("__attribute__((visibility(\"hidden\"))) int helper(int);\n", "helper(x)")
            } else {
                ("", "x + 20")
            };
            format!(
                "{declared}int value(int x) {{ return {body} + {add}; }}\n\
                 const char *greet(void) {{ return \"hi\"; }}\nint extra{add}(int x) {{ return x; }}\n"
            )
        };
        let inputs = [main, t.pie("lib.c", &lib(true, 0)), helper];
        let relink = |t: &TestDir, image: &str| driver_relink(t, &["-pie", "-rdynamic"], "out", image, &inputs);
        expect_route(relink(&t, "out"), "full");
        t.pie("lib.c", &lib(false, 100));
        let log = expect_route(relink(&t, "out"), if hidden_definition { "replace" } else { "full" });
        relink(&t, "fresh");
        assert_eq!(stdout(&t.path("out"), &[]), "hi 121\n", "{log}");
        assert_loads_like(&t.path("out"), &t.path("fresh"));
    }
}

/// A thread-local that comes, changes shape or goes changes every thread's
/// block, and on x86-64 each variable's offset from the block's end. The
/// template is laid out afresh, with every object that has or reads
/// thread-local data, to the size and alignment a full link gives it.
#[test]
fn thread_locals_come_and_go_with_a_template_laid_out_afresh() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.pie(
        "main.c",
        "#include <stdio.h>\n#include <pthread.h>\n\
         extern __thread int counter; int bump(int); int other(void); int more(void);\n\
         static void *run(void *p) { counter = 100; return (void *)(long)(bump(1) + other() + more()); }\n\
         int main(void) {\n  pthread_t thread; void *result; counter = 5;\n\
           pthread_create(&thread, 0, run, 0); pthread_join(thread, &result);\n\
           printf(\"%d %ld %d %d\\n\", bump(2), (long)result, other(), more());\n  return 0;\n}\n",
    );
    let other = t.pie(
        "other.c",
        "__thread int counter = 1; static __thread char tag[3] = {7, 8, 9}; __thread long zero;\n\
         int other(void) { return tag[1] + (int)zero; }\n",
    );
    let lib = |declared: &str, added: &str, more: &str| {
        format!(
            "extern __thread int counter;\n{declared}\nint bump(int x) {{ counter += x; return counter {added}; }}\n\
             int more(void) {{ return {more}; }}\n"
        )
    };
    let inputs = initial_link([main, t.pie("lib.c", &lib("", "", "0")), other], &t);
    assert_eq!(stdout(&t.path("out"), &[]), "7 109 8 0\n");
    for (declared, added, more, says) in [
        (
            "static __thread int mine = 40; _Alignas(32) __thread char wide[5];",
            "+ mine++ + wide[0]",
            "mine",
            "47 190 8 40\n",
        ),
        ("static __thread long mine = 40;", "+ (int)mine++", "(int)mine", "47 190 8 40\n"),
        ("", "", "0", "7 109 8 0\n"),
    ] {
        t.pie("lib.c", &lib(declared, added, more));
        let (_, log) = link(&t, &inputs, false);
        assert_eq!(stdout(&t.path("out"), &[]), says, "{log}");
        assert_runs_like_fresh(&t, &inputs, &log, "replace");
        // The template is where the loader protects it once it has
        // relocated the image, as a full link's is.
        let segments = Command::new("readelf").args(["-W", "-l"]).arg(t.path("out")).output().unwrap();
        let segments = String::from_utf8_lossy(&segments.stdout).into_owned();
        let extent = |kind: &str| {
            let row = segments.lines().find(|line| line.trim_start().starts_with(kind)).expect(kind);
            let hex = |field: usize| {
                u64::from_str_radix(row.split_whitespace().nth(field).unwrap().trim_start_matches("0x"), 16).unwrap()
            };
            (hex(2), hex(2) + hex(4))
        };
        let (template, protected) = (extent("TLS"), extent("GNU_RELRO"));
        assert!(protected.0 <= template.0 && template.1 <= protected.1, "{template:x?} in {protected:x?}");
    }
}

/// A slot a patch makes for one object is that object's: it goes when the
/// object changes again. Another object patched in between does not read
/// it, though it holds the address the object wants: it gets its own.
#[test]
fn a_slot_a_patch_made_for_one_object_is_not_read_by_another() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let pic = [FLAGS, &["-fPIC"]].concat();
    let main = t.pie(
        "main.c",
        "#include <stdio.h>\n#include <dlfcn.h>\n\
         int main(void) {\n\
           void *library = dlopen(\"libuse.so\", RTLD_NOW);\n\
           if (!library) return 1;\n\
           int (*first)(int) = dlsym(library, \"first\");\n\
           int (*second)(int) = dlsym(library, \"second\");\n\
           if (!first || !second) return 2;\n\
           int a = first(1), b = second(2);\n\
           if (dlclose(library)) return 3;\n\
           printf(\"%d %d\\n\", a, b); return 0;\n}\n",
    );
    // An export of the library's own: what reads it loads its address
    // from a slot the loader fills, and at first nothing reads it.
    let unit = |name: &str, reads: bool, add: i32| {
        let read = if reads { " + shared_value" } else { "" };
        format!("extern int shared_value;\nint {name}(int x) {{ return x + {add}{read}; }}\n")
    };
    t.obj("value.c", "int shared_value = 500;\n", &pic);
    t.obj("first.c", &unit("first", false, 10), &pic);
    t.obj("second.c", &unit("second", false, 20), &pic);
    let inputs = [t.path("value.o"), t.path("first.o"), t.path("second.o")];
    let relink = |t: &TestDir| shared_link(t, &inputs);
    expect_route(relink(&t), "full");
    let mut program = driver(&t, "cc");
    // Release the library with dlclose before the child exits. A completed
    // process can leave its final mapped-file release pending beyond wait,
    // which correctly refuses the next patch's exclusive output lease.
    program.arg("-o").arg(t.path("program")).arg(&main).arg("-ldl");
    program.args(["-Wl,-rpath,$ORIGIN", "-Wl,--no-fork"]);
    output_ok(&mut program, "program");
    assert_eq!(stdout(&t.path("program"), &[]), "11 22\n");
    // The first object reads it, then the second too, then the first no more.
    for (name, reads, add, says) in [
        ("first", true, 10, "511 22\n"),
        ("second", true, 20, "511 522\n"),
        ("first", false, 30, "31 522\n"),
        ("second", true, 40, "31 542\n"),
    ] {
        t.obj(&format!("{name}.c"), &unit(name, reads, add), &pic);
        let log = expect_route(relink(&t), "replace");
        assert_eq!(stdout(&t.path("program"), &[]), says, "{log}");
    }
}

/// A link that takes one member of a name, and not the first of that name,
/// reads that member in a patch: one that lays the thread-local template
/// out again gives the member's function the data's new offset.
#[test]
fn a_member_taken_alone_of_its_name_is_the_one_a_patch_reads() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = |t: &mut TestDir, count: usize| {
        let values = (1..=count).map(|value| value.to_string()).collect::<Vec<_>>().join(", ");
        let source = format!(
            "#include <stdio.h>\n__thread int block[{count}] = {{ {values} }};\nint reads(void);\n\
             int main(void) {{ printf(\"%d %d\\n\", reads(), block[{count} - 1]); return 0; }}\n"
        );
        t.pie("main.c", &source)
    };
    let archive = t.path("liblib.a");
    for (directory, source) in [
        ("a", "int unused(int x) { return x + 1; }\n"),
        ("b", "extern __thread int block[];\nint reads(void) { return block[0]; }\n"),
    ] {
        std::fs::create_dir_all(t.path(directory)).unwrap();
        let object = t.pie("util.c", source);
        std::fs::rename(object, t.path(directory).join("util.o")).unwrap();
    }
    let mut ar = Command::new("ar");
    ar.arg("qcs").arg(&archive).args(["a", "b"].map(|directory| t.path(directory).join("util.o")));
    output_ok(&mut ar, "pack archive");
    let inputs = [main(&mut t, 2), archive];
    let (image, log) = link(&t, &inputs, false);
    assert_eq!(route(&log), "full");
    assert_eq!(stdout(&image, &[]), "1 2\n");
    main(&mut t, 23);
    let (image, log) = link(&t, &inputs, false);
    assert_eq!(route(&log), "replace", "{log}");
    assert_eq!(stdout(&image, &[]), "1 23\n", "{log}");
    assert_runs_like_fresh(&t, &inputs, &log, route(&log));
}

/// A library of objects from several directories holds members of one
/// name. Each is told from the others by its place among them, and an edit
/// of any member is patched: of one that shares its name, of the first of
/// the name, and of one that does not.
#[test]
fn members_of_one_name_are_told_apart() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.pie(
        "main.c",
        "#include <stdio.h>\nint first(int); int second(int); int third(int); int other(int);\n\
         int main(void) { printf(\"%d %d %d %d\\n\", first(1), second(1), third(1), other(1)); return 0; }\n",
    );
    let archive = t.path("liblib.a");
    // Three `util.o`, each from a directory of its own, and one `other.o`.
    let unit = |t: &mut TestDir, directory: &str, name: &str, add: i32| {
        std::fs::create_dir_all(t.path(directory)).unwrap();
        let source = format!("int {name}(int x) {{ volatile int y = x + {add}; return y; }}\n");
        let object = t.pie("util.c", &source);
        std::fs::rename(object, t.path(directory).join("util.o")).unwrap();
    };
    let pack = |t: &TestDir| {
        let _ = std::fs::remove_file(&archive);
        let mut ar = Command::new("ar");
        // `q` appends: `r` would replace the member of the same name.
        ar.arg("qcs").arg(&archive).arg(t.path("other.o"));
        ar.args(["a", "b", "c"].map(|directory| t.path(directory).join("util.o")));
        output_ok(&mut ar, "pack archive");
    };
    t.pie("other.c", "int other(int x) { return x - 1; }\n");
    for (directory, name, add) in [("a", "first", 10), ("b", "second", 20), ("c", "third", 30)] {
        unit(&mut t, directory, name, add);
    }
    pack(&t);
    let inputs = [main, archive.clone()];
    let (image, log) = link(&t, &inputs, false);
    assert_eq!(route(&log), "full");
    assert_eq!(stdout(&image, &[]), "11 21 31 0\n");
    let edits = [
        ("b", "second", 200, "11 201 31 0\n"),
        ("a", "first", 100, "101 201 31 0\n"),
        ("c", "third", 3, "101 201 4 0\n"),
    ];
    for (directory, name, add, says) in edits {
        unit(&mut t, directory, name, add);
        pack(&t);
        let (image, log) = link(&t, &inputs, false);
        assert!(matches!(route(&log), "patch" | "replace"), "{directory}: {log}");
        assert_eq!(stdout(&image, &[]), says, "{directory}: {log}");
        assert_runs_like_fresh(&t, &inputs, &log, route(&log));
    }
    // And of the member no other is named as.
    t.pie("other.c", "int other(int x) { volatile int y = x * 9; return y; }\n");
    pack(&t);
    let (image, log) = link(&t, &inputs, false);
    assert!(matches!(route(&log), "patch" | "replace"), "{log}");
    assert_eq!(stdout(&image, &[]), "101 201 4 9\n", "{log}");
    assert_runs_like_fresh(&t, &inputs, &log, route(&log));
}

/// A build whose patches were refused links some times without a try. All
/// of those links but the last are made as links no patch is asked of,
/// which keep nothing for one; the last keeps it, and the next is patched.
#[test]
fn links_no_patch_is_tried_for_keep_nothing_for_one_but_the_last() {
    let Some((mut t, main)) = replacement_main() else { return };
    // Each edit adds a function: none is patched where the last was.
    let lib = |add: i32| {
        let more: String = (0..add).map(|k| format!("int more{k}(int x) {{ return x * {k}; }}\n")).collect();
        let sum: String = (0..add).map(|k| format!(" + more{k}(x)")).collect();
        format!("{more}int value(int x) {{ return x{sum}; }} const char *greet(void) {{ return \"hi\"; }}")
    };
    let inputs = [main, t.pie("lib.c", &lib(2))];
    // As a build's links are: the attempts spaced by how the last went.
    let relink = |t: &TestDir, cold: bool| {
        let image = if cold { "fresh" } else { "out" };
        let mut command = pie_command(t, image, &[], &inputs);
        (t.path(image), checked_log(command.env_remove("BALD_INTERNAL_REPLACE_SPACING")))
    };
    expect_route(relink(&t, false).1, "full");
    // Five refusals, and three links not to try.
    write_refusals(&t, &[5, 3, 1, 0, 0]);
    let says = ["resting: 2 more links", "resting: 1 more link before", "were refused: 0 more links", ""];
    for (add, said) in (3..).zip(says) {
        t.pie("lib.c", &lib(add));
        let (image, log) = relink(&t, false);
        assert!(log.contains(said), "{add}: {log}");
        // Each is a link in full, and the one after the last is patched.
        assert_eq!(route(&log), if add == 6 { "replace" } else { "full" }, "{add}: {log}");
        assert_eq!(log.contains("incremental re-place"), add >= 5, "{add}: {log}");
        let (fresh, _) = relink(&t, true);
        assert_eq!(stdout(&image, &[]), stdout(&fresh, &[]), "{add}: {log}");
        assert_loads_like(&image, &fresh);
    }
}

/// The copy kept of a large output rustc drives is made in the file the
/// output before it was, once cargo's name for that file has gone: it is
/// the output's bytes in a file of its own, and the next link patches it.
#[cfg(target_os = "linux")]
#[test]
fn the_copy_of_a_large_output_is_kept_in_the_file_the_last_one_was() {
    use std::os::unix::fs::MetadataExt as _;

    let Some(mut t) = TestDir::x86_64() else { return };
    deletes_outputs(&t);
    let rustc_main = rustc_main(&mut t);
    let lib =
        |add: i32| format!("int value(int x) {{ return x + {add}; }} const char *greet(void) {{ return \"hi\"; }}");
    let inputs = [rustc_main, t.pie("lib.c", &lib(2))];
    // Pages of 64 MiB: the output is some of them, mostly holes.
    let link = |t: &TestDir, cold: bool| {
        let image = if cold { "fresh" } else { "out" };
        let mut command = pie_command(t, image, &["-Wl,-z,max-page-size=0x4000000"], &inputs);
        (t.path(image), checked_log(&mut command))
    };
    let (image, log) = link(&t, false);
    assert_eq!(route(&log), "full");
    assert!(std::fs::metadata(&image).unwrap().len() >= 64 << 20);
    let (kept, uplifted) = (t.path("cache.output"), t.path("uplifted"));
    let inode = |path: &Path| std::fs::metadata(path).unwrap().ino();
    let mut reused = Vec::new();
    for add in 3..7 {
        // cargo names the output; the compiler deletes it for the next link,
        // which this patches the copy for. cargo's name for the output
        // before goes with every second link here before the copy is made.
        let last = inode(&image);
        std::fs::hard_link(&image, &uplifted).unwrap();
        std::fs::remove_file(&image).unwrap();
        if add % 2 == 0 {
            std::fs::remove_file(&uplifted).unwrap();
        }
        t.pie("lib.c", &lib(add));
        let (_, log) = link(&t, false);
        assert!(matches!(route(&log), "patch" | "replace"), "{log}");
        let (fresh, _) = link(&t, true);
        assert_eq!(stdout(&image, &[]), stdout(&fresh, &[]));
        assert_loads_like(&image, &fresh);
        assert_eq!(std::fs::read(&kept).unwrap(), std::fs::read(&image).unwrap(), "{log}");
        assert_ne!(inode(&kept), inode(&image));
        if add % 2 != 0 {
            // What cargo names is not written.
            assert_ne!(inode(&kept), last);
            assert_ne!(std::fs::read(&uplifted).unwrap(), std::fs::read(&image).unwrap());
            std::fs::remove_file(&uplifted).unwrap();
        } else {
            reused.push(inode(&kept) == last);
        }
    }
    // Each time, where the file system grants a lease; or never.
    assert!(reused.iter().all(|&again| again) || reused.iter().all(|&again| !again), "{reused:?}");
    assert!(reused[0] || std::env::var_os("BALD_TEST_SPARE").is_none(), "the old output's file was not used");
}

/// A function another object's identical one was folded into stays where
/// it is when its object, unchanged, is laid out again for data that
/// moved: the bytes are the other's too. It is named there once, and the
/// next patch, which lays the object out again, leaves the bytes alone.
#[test]
fn a_function_others_were_folded_into_stays_through_two_patches() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.pie(
        "main.c",
        "#include <stdio.h>\nint same_b(void); int same_c(void); int reads(void); int size(void);\n\
         int main(void) { printf(\"%d %d %d %d\\n\", same_b(), same_c(), reads(), size()); return 0; }\n",
    );
    t.pie("b.c", "extern int table[];\nint same_b(void) { return 7; }\nint reads(void) { return table[1]; }\n");
    t.pie("c.c", "int same_c(void) { return 7; }\n");
    let table = |count: usize| {
        format!("int table[{count}] = {{ 3, {count} }};\nint size(void) {{ return sizeof table / sizeof *table; }}\n")
    };
    t.pie("a.c", &table(2));
    let inputs = [t.path("main.o"), t.path("b.o"), t.path("c.o"), t.path("a.o")];
    let relink = |t: &TestDir| checked_log(&mut pie_command(t, "out", &["-Wl,--icf=all"], &inputs));
    expect_route(relink(&t), "full");
    assert_eq!(stdout(&t.path("out"), &[]), "7 7 2 2\n");
    for count in [4000, 9000] {
        t.pie("a.c", &table(count));
        let log = expect_route(relink(&t), "replace");
        assert!(log.contains("1 added from unchanged inputs"), "{log}");
        assert_eq!(stdout(&t.path("out"), &[]), format!("7 7 {count} {count}\n"), "{log}");
        let names = output_ok(Command::new("readelf").arg("-sW").arg(t.path("out")), "readelf");
        let named = String::from_utf8_lossy(&names.stdout).lines().filter(|line| line.ends_with(" same_b")).count();
        assert_eq!(named, 1, "{log}");
    }
}

/// A function of a changed object that another object's identical one was
/// folded into keeps its name where it is: the patch does not lay it out
/// again, and the name the image has for it is the only one.
#[test]
fn a_changed_objects_function_others_were_folded_into_keeps_its_name() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.pie(
        "main.c",
        "#include <stdio.h>\nint same_b(void); int same_c(void); int value(int);\n\
         int main(void) { printf(\"%d %d %d\\n\", same_b(), same_c(), value(1)); return 0; }\n",
    );
    let edited = |add: i32| format!("int same_b(void) {{ return 7; }}\nint value(int x) {{ return x + {add}; }}\n");
    t.pie("b.c", &edited(1));
    t.pie("c.c", "int same_c(void) { return 7; }\n");
    let inputs = [t.path("main.o"), t.path("b.o"), t.path("c.o")];
    let relink = |t: &TestDir| checked_log(&mut pie_command(t, "out", &["-Wl,--icf=all"], &inputs));
    expect_route(relink(&t), "full");
    assert_eq!(stdout(&t.path("out"), &[]), "7 7 2\n");
    for add in [40, 500, 6000] {
        // A constant of another width: the function is laid out again.
        t.pie("b.c", &edited(add).replace("x + ", "x * 3 + x / 2 + "));
        let log = relink(&t);
        assert_ne!(route(&log), "full", "{log}");
        assert_eq!(stdout(&t.path("out"), &[]), format!("7 7 {}\n", 3 + add), "{log}");
        let names = output_ok(Command::new("readelf").arg("-sW").arg(t.path("out")), "readelf");
        let names = String::from_utf8_lossy(&names.stdout).into_owned();
        // (A link in full leaves a folded function's own name out.)
        assert_eq!(names.lines().filter(|line| line.ends_with(" same_b")).count(), 1, "{log}");
    }
}

/// A shared library is re-placed. Its default-visibility exports may be
/// defined by whatever is loaded before it, so its own references to them
/// go through slots and procedure linkage entries the loader binds: a
/// patch keeps to that, for the exports the image has and the ones it adds.
#[test]
fn a_shared_library_is_re_placed_with_its_exports_interposable() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let pic = [FLAGS, &["-fPIC"]].concat();
    let main = t.pie("main.c",
        "#include <stdio.h>\nint api(int); int twice(int); extern int counter; int added(int) __attribute__((weak));\n\
         int main(void) { counter += 1; printf(\"%d %d %d\\n\", api(1), twice(2), added ? added(3) : -1); return 0; }\n");
    let first = t.obj("first.c", "int api(int x) { return 1000 + x; }\n", &pic);
    output_ok(driver(&t, "cc").arg("-shared").arg("-o").arg(t.path("libfirst.so")).arg(&first), "library");
    let lib = |add: i32, more: &str, length: usize| {
        format!(
            "int counter = 3; static int own = 4; int table[{length}] = {{5}};\n\
             __attribute__((visibility(\"hidden\"))) int helper(int x) {{ return x + own + table[0]; }}\n\
             int api(int x) {{ return helper(x) + counter + {add}; }}\nint twice(int x) {{ return api(x) * 2; }}\n{more}\n"
        )
    };
    let inputs = [t.obj("lib.c", &lib(0, "", 1), &pic)];
    let relink =
        |t: &TestDir, image: &str| driver_relink(t, &["-shared", "-Wl,-soname,libuse.so"], "libuse.so", image, &inputs);
    expect_route(relink(&t, "libuse.so"), "full");
    // Child exit can precede the kernel's final mapped-file release. Keep
    // all compiler, loader, and readelf readers off the inode being patched.
    let snapshot = |t: &TestDir| {
        let dir = tempfile::tempdir_in(t.dir.path()).unwrap();
        std::fs::copy(t.path("libuse.so"), dir.path().join("libuse.so")).unwrap();
        dir
    };
    let initial = snapshot(&t);
    let mut program = driver(&t, "cc");
    program.arg("-o").arg(t.path("program")).arg(&main).arg(initial.path().join("libuse.so"));
    program.arg("-Wl,--no-fork");
    output_ok(&mut program, "program");
    // Alone, and with a library loaded first that defines `api`.
    let runs = |t: &TestDir| {
        let image = snapshot(t);
        let run = |preload: bool| {
            let mut command = Command::new(t.path("program"));
            command.env("LD_LIBRARY_PATH", image.path());
            if preload {
                command.env("LD_PRELOAD", t.path("libfirst.so"));
            }
            let out = command.checked_output();
            String::from_utf8(out.stdout).unwrap()
        };
        format!("{}{}", run(false), run(true))
    };
    assert_eq!(runs(&t), "14 30 -1\n1001 2004 -1\n");
    for (add, more, length, says) in [
        (10, "", 1, "24 50 -1\n1001 2004 -1\n"),
        // A new export that calls old ones, new data, a pointer to an export.
        (
            20,
            "int added(int x) { return twice(x) + counter + helper(x); }\nint fresh = 9; int *to = &counter;",
            1,
            "34 70 88\n1001 2004 2022\n",
        ),
        // The new export goes, and exported data grows out of its place.
        (30, "", 9, "44 90 -1\n1001 2004 -1\n"),
        (40, "int added(int x) { return twice(x); }", 9, "54 110 112\n1001 2004 2006\n"),
    ] {
        t.obj("lib.c", &lib(add, more, length), &pic);
        let log = expect_route(relink(&t, "libuse.so"), "replace");
        assert_eq!(runs(&t), says, "{log}");
        relink(&t, "fresh.so");
        let observed = snapshot(&t);
        assert_loads_like(&observed.path().join("libuse.so"), &t.path("fresh.so"));
    }
    // Its thread-locals are found by module and offset, where the loader
    // is told they are: one more is a full link's to tell it of.
    t.obj("lib.c", &lib(50, "__thread int each = 1; int added(int x) { return each + x; }", 9), &pic);
    let log = relink(&t, "libuse.so");
    assert!(log.contains("the image has no thread-local segment to lay out again"), "{log}");
    assert_eq!(runs(&t), "64 130 4\n1001 2004 4\n", "{log}");
}

/// A link that folds identical sections is re-placed. The image does not
/// show what was folded into what, so the full link records it. A changed
/// function that others were folded into leaves its old bytes to them and
/// goes elsewhere with no jump from there: the objects that name it are
/// laid out again. The patch folds nothing anew, which `--icf=all` allows.
#[test]
fn a_folding_link_is_re_placed_around_what_it_folded() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.pie(
        "main.c",
        "#include <stdio.h>\nint a1(int); int a2(int); int b1(int); int b2(int); int c1(int);\n\
         int main(void) { printf(\"%d %d %d %d %d\\n\", a1(1), a2(2), b1(3), b2(4), c1(5)); return 0; }\n",
    );
    // `b1` and `b2` are `a1` and `a2` again: one copy of each is kept.
    let b = t.pie(
        "b.c",
        "int b1(int x) { return x * 7 + 1; }\nint b2(int x) { return x * 9 + 2; }\n\
         int c1(int x) { return b1(x) + 100; }\n",
    );
    let a = |add: i32, more: &str| {
        format!("int a1(int x) {{ return x * 7 + {add}; }}\nint a2(int x) {{ return x * 9 + 2; }}\n{more}\n")
    };
    t.pie("a.c", &a(1, ""));
    let inputs = [main, t.path("a.o"), b];
    let relink = |t: &TestDir, image: &str| driver_relink(t, &["-pie", "-Wl,--icf=all"], "out", image, &inputs);
    expect_route(relink(&t, "out"), "full");
    assert_eq!(stdout(&t.path("out"), &[]), "8 20 22 38 136\n");
    for (add, more, says) in [
        (5, "int extra(int x) { return a2(x) + 1; }", "12 20 22 38 136\n"),
        (6, "int extra(int x) { return a1(x) + 2; }", "13 20 22 38 136\n"),
        (1, "", "8 20 22 38 136\n"),
    ] {
        t.pie("a.c", &a(add, more));
        let log = expect_route(relink(&t, "out"), "replace");
        assert_eq!(stdout(&t.path("out"), &[]), says, "{log}");
        relink(&t, "fresh");
        assert_eq!(stdout(&t.path("fresh"), &[]), says);
        bald_test_support_incremental::loader_view::loads_like_folded(&t.path("out"), &t.path("fresh")).unwrap();
    }
}

/// An object whose relocation tables are compact (`SHT_CREL`, as Chromium's
/// are) is re-placed by them, as it is by `SHT_RELA` ones: read as no
/// relocations at all, its code would be placed as the assembler left it.
#[test]
fn an_object_with_compact_relocation_tables_is_re_placed() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let lib = |extra: &str, body: &str| {
        format!(
            "extern int printf(const char *, ...);\nstatic int twice(int x) {{ return x * 2; }}\n{extra}\n\
             int value(int x) {{ return {body}; }}\nconst char *greet(void) {{ return \"hi\"; }}\n"
        )
    };
    for unwind in ["-fasynchronous-unwind-tables", "-fno-asynchronous-unwind-tables"] {
        let mut t = TestDir::new();
        let main = t.pie("main.c", MAIN);
        let flags = ["-O0", "-fPIE", "-ffunction-sections", unwind];
        let compact = |t: &mut TestDir, source: &str| {
            let object = t.obj("lib.c", source, &flags);
            bald_test_support_incremental::crel::rela_to_crel(&object);
            object
        };
        let inputs = initial_link([main, compact(&mut t, &lib("", "twice(x) + 1"))], &t);
        for (extra, body) in [
            ("int added(int x) { return twice(x) * 3 + (printf(\"\") != 0); }", "added(x) + twice(x + 4) + 1"),
            ("", "twice(x) + 7"),
        ] {
            compact(&mut t, &lib(extra, body));
            relink_and_compare(&t, &inputs, "replace");
        }
    }
}

/// A function the link folded into another object's stays folded while it
/// is what the image has there, though the patch places the string it
/// returns again: the two are still one function, as a full link has them.
#[test]
fn a_folded_function_that_reads_a_constant_stays_folded() {
    let Some(mut t) = TestDir::x86_64() else { return };
    // Optimized, the compiler puts the text where equal ones are merged.
    let flags = ["-O1", "-fPIE", "-fasynchronous-unwind-tables", "-ffunction-sections", "-fdata-sections"];
    let main = t.obj(
        "main.c",
        "#include <stdio.h>\nconst char *a1(void); const char *b1(void); int a2(int);\n\
         const char *(*volatile first)(void) = a1, *(*volatile second)(void) = b1;\n\
         int main(void) { printf(\"%s %d %d\\n\", a1(), first == second, a2(2)); return 0; }\n",
        &flags,
    );
    // The first of the two is the one kept: `a1` is folded into `b1`.
    let b = t.obj("b.c", "const char *b1(void) { return \"one folded text\"; }\n", &flags);
    let a = |add: i32| {
        format!("const char *a1(void) {{ return \"one folded text\"; }}\nint a2(int x) {{ return x + {add}; }}\n")
    };
    t.obj("a.c", &a(1), &flags);
    let inputs = [main, b, t.path("a.o")];
    let relink = |t: &TestDir, image: &str| driver_relink(t, &["-pie", "-Wl,--icf=all"], "out", image, &inputs);
    expect_route(relink(&t, "out"), "full");
    assert_eq!(stdout(&t.path("out"), &[]), "one folded text 1 3\n");
    for add in [5, 9] {
        t.obj("a.c", &a(add), &flags);
        let log = expect_route(relink(&t, "out"), "replace");
        assert_eq!(stdout(&t.path("out"), &[]), format!("one folded text 1 {}\n", 2 + add), "{log}");
        relink(&t, "fresh");
        bald_test_support_incremental::loader_view::loads_like_folded(&t.path("out"), &t.path("fresh")).unwrap();
    }
}

const TABLE_MAIN: &str = "#include <stdio.h>\nextern int __start_mytab[], __stop_mytab[]; int value(int); int other(int);\n\
     int main(void) { int sum = 0; for (int *e = __start_mytab; e < __stop_mytab; e++) sum += *e;\n\
     printf(\"%d %d %d %d\\n\", (int)(__stop_mytab - __start_mytab), sum, value(1), other(2)); return 0; }\n";

/// A link that collects unused sections keeps a table's members by what
/// refers to them, and records one chain of references to each. An edit
/// to an object on no chain cannot take a member away, and is re-placed;
/// an edit to one on a chain links in full.
#[test]
fn a_collecting_links_table_keeps_its_members_through_an_unrelated_edit() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.pie("main.c", TABLE_MAIN);
    let member = t.pie("member.c", "__attribute__((section(\"mytab\"))) int first = 5, second = 6;\n");
    let other = |add: i32| format!("int other(int x) {{ return x + {add}; }}\n");
    let lib = |add: i32| format!("int value(int x) {{ return x + {add}; }}\n");
    t.pie("other.c", &other(1));
    let inputs = initial_link([main, member, t.path("other.o"), t.pie("lib.c", &lib(10))], &t);
    assert_eq!(stdout(&t.path("out"), &[]), "2 11 11 3\n");
    for add in [2, 3] {
        t.pie("other.c", &format!("{}int more{add}(int x) {{ return x; }}\n", other(add)));
        relink_and_compare(&t, &inputs, "replace");
    }
    // `main` is what refers to the table.
    t.pie("main.c", &TABLE_MAIN.replace("value(1)", "value(2)").replace("sum = 0", "sum = 1, grown = 0"));
    let (_, log) = link(&t, &inputs, false);
    assert_ne!(route(&log), "replace", "{log}");
    assert_eq!(stdout(&t.path("out"), &[]), "2 12 12 5\n");
}

/// Under `-z start-stop-gc` a member is kept only by a reference to what
/// is in it. An edit that takes the last one away, through a function of
/// another object, links in full, and the table is one member shorter;
/// an edit beside the chain is re-placed.
#[test]
fn an_edit_that_stops_reaching_a_table_member_links_in_full() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.pie("main.c", TABLE_MAIN);
    let member = t.pie("member.c", "__attribute__((section(\"mytab\"))) int first = 5;\n");
    let reached = t.pie(
        "reached.c",
        "__attribute__((section(\"mytab\"))) int second = 6;\nint touch(void) { return second; }\n\
         extern int first; int keep(void) { return first; }\n",
    );
    let other = |add: i32| format!("int keep(void); int other(int x) {{ return x + {add} + keep() * 0; }}\n");
    let lib = |body: &str| format!("int touch(void); int value(int x) {{ return x + {body}; }}\n");
    t.pie("other.c", &other(1));
    let inputs = [main, member, reached, t.path("other.o"), t.pie("lib.c", &lib("touch()"))];
    let relink = |t: &TestDir, image: &str| checked_log(&mut pie_command(t, image, &["-Wl,-z,start-stop-gc"], &inputs));
    expect_route(relink(&t, "out"), "full");
    assert_eq!(stdout(&t.path("out"), &[]), "2 11 7 3\n");
    // `lib` reaches `second` through `touch`: without it the member goes.
    t.pie("lib.c", &lib("4"));
    let log = relink(&t, "out");
    assert!(log.contains("keeps a table's member"), "{log}");
    assert_eq!(stdout(&t.path("out"), &[]), "1 5 5 3\n");
    compare_fresh_loads(&t, relink);
    // Now on no chain, it is re-placed.
    t.pie("lib.c", &format!("{}int more(int x) {{ return x; }}\n", lib("9")));
    expect_route(relink(&t, "out"), "replace");
    assert_eq!(stdout(&t.path("out"), &[]), "1 5 10 3\n");
    compare_fresh_loads(&t, relink);
}

/// An object between `--start-lib` and `--end-lib` is loaded when a name
/// it defines is first asked for, and its initializers run from where it
/// was loaded. An edit that stops asking leaves a full link without the
/// object and its initializers, so it links in full; an edit that asks
/// for nothing else is re-placed.
#[test]
fn an_edit_that_stops_asking_for_a_lazily_loaded_object_links_in_full() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = |uses: &str, add: i32| {
        format!(
            "#include <stdio.h>\nint lazy(void);\nint added{add}(int x) {{ return x + {add}; }}\n\
             int main(void) {{ printf(\"main %d\\n\", {uses} + added{add}(1)); return 0; }}\n"
        )
    };
    t.pie("main.c", &main("lazy()", 1));
    let lazy = t.pie(
        "lazy.c",
        "#include <stdio.h>\n__attribute__((constructor)) static void init(void) { puts(\"init lazy\"); }\n\
         int lazy(void) { return 7; }\n",
    );
    let relink = |t: &TestDir, image: &str| {
        let mut command = pie_command(t, image, &[], &[t.path("main.o")]);
        checked_log(command.arg("-Wl,--start-lib").arg(&lazy).arg("-Wl,--end-lib"))
    };
    expect_route(relink(&t, "out"), "full");
    assert_eq!(stdout(&t.path("out"), &[]), "init lazy\nmain 9\n");
    t.pie("main.c", &main("lazy()", 2));
    expect_route(relink(&t, "out"), "replace");
    assert_eq!(stdout(&t.path("out"), &[]), "init lazy\nmain 10\n");
    t.pie("main.c", &main("3", 3));
    expect_route(relink(&t, "out"), "full");
    assert_eq!(stdout(&t.path("out"), &[]), "main 7\n");
}

/// An object the command line names loads where it is named, whatever
/// asks for what it defines: an edit that first asks for one of its names
/// leaves its initializers where they were, and is re-placed.
#[test]
fn an_edit_that_first_asks_for_a_named_objects_definition_is_re_placed() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = |uses: &str, add: i32| {
        format!(
            "#include <stdio.h>\nint named(void);\nint added{add}(int x) {{ return x + {add}; }}\n\
             int main(void) {{ printf(\"main %d\\n\", {uses} + added{add}(1)); return 0; }}\n"
        )
    };
    t.pie("main.c", &main("3", 1));
    let named = t.pie(
        "named.c",
        "#include <stdio.h>\n__attribute__((constructor)) static void init(void) { puts(\"init named\"); }\n\
         int named(void) { return 7; }\n",
    );
    let inputs = [t.path("main.o"), named];
    let relink = |t: &TestDir, image: &str| checked_log(&mut pie_command(t, image, &[], &inputs));
    expect_route(relink(&t, "out"), "full");
    assert_eq!(stdout(&t.path("out"), &[]), "init named\nmain 5\n");
    t.pie("main.c", &main("named()", 2));
    expect_route(relink(&t, "out"), "replace");
    assert_eq!(stdout(&t.path("out"), &[]), "init named\nmain 10\n");
    compare_fresh_loads(&t, relink);
}

/// Where the loader binds on the first call, an import's slot holds its
/// own entry's address until the function is called. Code a patch lays
/// out that reads the function's address reads a slot the loader fills
/// at once, as a full link gives it, and the address is the function's.
#[test]
fn an_imports_address_is_not_read_from_a_slot_bound_on_the_first_call() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.pie(
        "main.c",
        "#define _GNU_SOURCE\n#include <dlfcn.h>\n#include <stdio.h>\n#include <unistd.h>\nvoid *taken(void);\n\
         int main(void) { void *early = taken(), *real = dlsym(RTLD_DEFAULT, \"getppid\");\n\
         printf(\"%d %d %d\\n\", getppid() > 0, early == real, taken() == real); return 0; }\n",
    );
    let inputs = [main, t.pie("lib.c", "void *taken(void) { return 0; }\n")];
    for binding in ["-Wl,-z,lazy", "-Wl,-z,now"] {
        let relink = |t: &TestDir, image: &str| {
            let mut command = driver(t, "cc");
            command.args(LINK).arg(binding).arg("-o").arg(t.path(image)).args(&inputs);
            let cache = if image == "out" { t.path(binding) } else { "0".into() };
            checked_log(command.env("BALD_CACHE", cache))
        };
        t.pie("lib.c", "void *taken(void) { return 0; }\n");
        expect_route(relink(&t, "out"), "full");
        assert_eq!(stdout(&t.path("out"), &[]), "1 0 0\n");
        t.pie("lib.c", "#include <unistd.h>\nvoid *taken(void) { return (void *)getppid; }\n");
        let log = expect_route(relink(&t, "out"), "replace");
        assert_eq!(stdout(&t.path("out"), &[]), "1 1 1\n", "{binding}\n{log}");
        compare_fresh_loads(&t, relink);
    }
}

/// An object between `--start-lib` and `--end-lib` that the link loaded
/// is recorded as any object is. A patch then knows what it uses: a
/// definition it reads that an edit drops is not taken from under it, and
/// it is itself re-placed when it changes.
#[test]
fn a_lazily_loaded_objects_uses_are_known_to_a_patch() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.pie("main.c",
        "#include <stdio.h>\nint lz(void); int f(void);\nint main(void) { printf(\"%d %d\\n\", lz(), f()); return 0; }\n");
    let lazy =
        |other: &str| format!("__attribute__((weak)) int g(void);\n{other}\nint lz(void) {{ return g ? g() : -1; }}\n");
    t.pie("lazy.c", &lazy(""));
    let inputs = [main, t.pie("lib.c", "int g(void) { return 5; }\nint f(void) { return 1; }\n")];
    let relink = |t: &TestDir, image: &str| {
        let mut command = pie_command(t, image, &[], &inputs);
        checked_log(command.arg("-Wl,--start-lib").arg(t.path("lazy.o")).arg("-Wl,--end-lib"))
    };
    expect_route(relink(&t, "out"), "full");
    assert_eq!(stdout(&t.path("out"), &[]), "5 1\n");
    // The lazily loaded object changes: it is laid out again.
    t.pie("lazy.c", &lazy("int more(int x) { return x + 1; }"));
    expect_route(relink(&t, "out"), "replace");
    assert_eq!(stdout(&t.path("out"), &[]), "5 1\n");
    // What it reads goes: a patch that freed it would leave a trap there.
    t.pie("lib.c", "int f(void) { return 2; }\nint added(int x) { return x * 3; }\n");
    expect_route(relink(&t, "out"), "full");
    assert_eq!(stdout(&t.path("out"), &[]), "-1 2\n");
}

/// A link that collects unused sections imports a name only for a section
/// it keeps, and gives each thread a block for the thread-local data it
/// keeps. A patch keeps every definition the image has, used or not: what
/// only code a full link drops refers to is not imported for it, and an
/// import the edit leaves with no other use goes, unless code the patch
/// keeps and a full link drops still names it. Thread-local data with no
/// other use links in full.
#[test]
fn a_collecting_links_imports_follow_the_sections_it_keeps() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    const PLAIN: &str = "int value(int x) { return x * 3 + 1; }\nint more(int x) { return x + 9; }\n";
    const OTHER: &str = "int other(void) { return 1; }\n";
    let cases = [
        // A new function nothing calls names an import the image lacks.
        (
            "int value(int x) { return x * 3; }\n",
            "int value(int x) { return x * 3; }\nint idle(void) { return getpgrp(); }\n",
            OTHER,
            "replace",
        ),
        // The last call to a function that uses an import goes, and the
        // function stays.
        (
            "int helper(void) { return getpgrp() > 0; }\nint value(int x) { return x * 3 + helper(); }\n",
            "int helper(void) { return getpgrp() > 0; }\nint value(int x) { return x * 3 + 1; }\nint more(int x) { return x + 9; }\n",
            OTHER,
            "full",
        ),
        // The only use left is in code of an unchanged object the link dropped.
        (
            "int value(int x) { return x * 3 + (getpgrp() > 0); }\n",
            PLAIN,
            "int other(void) { return 1; }\nint dropped(void) { return getpgrp(); }\n",
            "replace",
        ),
        // An unchanged object's kept code still uses it.
        (
            "int value(int x) { return x * 3 + (getpgrp() > 0); }\n",
            PLAIN,
            "int other(void) { return getpgrp() > 0; }\n",
            "replace",
        ),
        // Thread-local data only an uncalled function reads.
        (
            "__thread int tv = 5;\nint helper(void) { return tv; }\nint value(int x) { return x * 3 + helper(); }\n",
            "__thread int tv = 5;\nint helper(void) { return tv; }\nint value(int x) { return x * 3 + 1; }\nint more(int x) { return x + 9; }\n",
            OTHER,
            "full",
        ),
    ];
    // The unchanged object is named outright, or is an archive's member.
    for ((before, after, other, verdict), archived) in cases.into_iter().flat_map(|case| [(case, false), (case, true)])
    {
        let mut t = TestDir::new();
        let main = t.pie("main.c",
            "#include <stdio.h>\nint value(int); int other(void);\nint main(void) { printf(\"%d %d\\n\", value(2), other()); return 0; }\n");
        let unit = |text: &str| format!("#include <unistd.h>\n{text}");
        let mut inputs = [main, t.pie("lib.c", &unit(before)), t.pie("other.c", &unit(other))];
        if archived {
            inputs[2] = pack_archive(&t, "libother.a", std::slice::from_ref(&inputs[2]), "pack the archive");
        }
        expect_route(link(&t, &inputs, false).1, "full");
        relink_edit(&mut t, &inputs, "lib.c", &unit(after), verdict);
    }
}

/// The address ranges the unwinder can find in `image`, and the words the
/// loader adds its base to: their addresses are layout, but code or data a
/// full link collects takes its own with it (issue #32).
fn unwound_and_relocated(image: &Path) -> (usize, usize) {
    let readelf = |args: &[&str]| {
        let out = Command::new("readelf").arg("-W").args(args).arg(image).output().unwrap();
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let frames = readelf(&["--debug-dump=frames"]);
    let ranges = (frames.lines())
        .filter_map(|line| line.split_once(" FDE ")?.1.split_once("pc=")?.1.split_once(".."))
        .filter(|(start, end)| start != end)
        .count();
    let relocations = readelf(&["-r"]);
    let relative = relocations.lines().filter(|line| line.contains("_RELATIVE ")).count();
    let packed: usize = (relocations.lines())
        .filter_map(|line| line.split_once("which relocate ")?.1.split_whitespace().next()?.parse::<usize>().ok())
        .sum();
    (ranges, relative + packed)
}

/// An edit takes the last use of an archive member's function and of its
/// data that points at code: a full link drops both, with the function's
/// unwind records and the word the loader relocates (issue #32). No model
/// of the whole link covers it, an empty archive being on the command
/// line: the member is laid out again without them.
#[test]
fn an_edit_that_drops_unwound_code_and_relocated_data_is_laid_out_as_a_full_link_would() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = |uses: &str| {
        format!(
            "#include <stdio.h>\nint gone(int), kept(int);\nextern int (*const pointer)(int);\n\
             int main(int argc, char **argv) {{ printf(\"%d\\n\", kept(argc){uses}); return 0; }}\n"
        )
    };
    let member = t.pie(
        "member.c",
        "int gone(int x) { return x * 7; }\nint kept(int x) { return x + 1; }\n\
         int (*const pointer)(int) = kept;\n",
    );
    let archive = pack_archive(&t, "libmember.a", &[member], "pack the archive");
    let empty = t.path("libempty.a");
    output_ok(Command::new("ar").arg("rc").arg(&empty), "make an empty archive");
    let inputs = initial_link([t.pie("main.c", &main(" + gone(argc) + pointer(argc)")), archive, empty], &t);
    t.pie("main.c", &main(""));
    relink_reporting(&t, &inputs, "replace", "1 added from unchanged inputs");
}

/// A link that collects unused sections keeps a definition for what uses
/// it. An edit that leaves an unchanged object's definition with no use in
/// a section the link keeps takes the definition out and what only that
/// uses (here an import): whether the changed object is as the full link
/// had it or as an earlier patch placed it. A definition its own object
/// still uses stays, with its import. Code a full link would drop has
/// unwind records the loader finds, which a full link drops with it: its
/// object is laid out again without it, and the image has what a full
/// link's has.
#[test]
fn a_definition_an_edit_stops_using_is_collected_as_a_full_link_would() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    const CALLS: &str = "int deep(void);\nint value(int x) { return x * 3 + deep(); }\n";
    const GROWN: &str =
        "int deep(void);\nint value(int x) { return x * 3 + deep(); }\nint more(int x) { return x + 9; }\n";
    const DROPS: &str = "int value(int x) { return x * 3 + 1; }\nint further(int x) { return x + 5; }\n";
    const DEEP: &str = "#include <unistd.h>\nint deep(void) { return getpgrp() > 0; }\nint other(void) { return 1; }\n";
    const KEPT: &str =
        "#include <unistd.h>\nint deep(void) { return getpgrp() > 0; }\nint other(void) { return deep(); }\n";
    const PLAIN: &str = "int deep(void) { return 1; }\nint other(void) { return 1; }\n";
    for (steps, other, flags) in [
        (&[CALLS, DROPS][..], DEEP, FLAGS),
        (&[CALLS, GROWN, DROPS], DEEP, FLAGS),
        (&[CALLS, DROPS], KEPT, FLAGS),
        (&[CALLS, DROPS], PLAIN, FLAGS),
        (&[CALLS, DROPS], PLAIN, NO_UNWIND),
    ] {
        let mut t = TestDir::new();
        let main = t.pie("main.c",
            "#include <stdio.h>\nint value(int); int other(void);\nint main(void) { printf(\"%d %d\\n\", value(2), other()); return 0; }\n");
        let inputs = initial_link([main, t.pie("lib.c", steps[0]), t.obj("other.c", other, flags)], &t);
        for text in &steps[1..] {
            t.pie("lib.c", text);
            relink_and_compare(&t, &inputs, "replace");
        }
        assert_eq!(imports(&t, "getpgrp"), other == KEPT);
    }
}

/// GCC's driver asks for no unwind search table in a static link. An
/// incremental link makes one all the same, where a patch tells an
/// unwinder of the records it adds: a static program is re-placed, and an
/// exception unwinds through the code a patch laid out.
#[test]
fn a_static_program_is_re_placed_with_its_unwind_records() {
    bald_test_support_host_tools::skip_unless!(
        elf_x86_64_host() && bald_test_support_base::elf_libc::glibc_static_available()
    );
    let Some(t) = TestDir::with_tools(&["g++"]) else { return };
    let compile = |t: &TestDir, name: &str, text: &str| {
        t.write(name, text);
        let object = t.path(name).with_extension("o");
        let mut command = Command::new("g++");
        command.args(["-O0", "-c", "-o"]).arg(&object).arg(t.path(name));
        output_ok(&mut command, "compile");
        object
    };
    let main = "#include <cstdio>\nint f(int);\nint main() { try { return f(2); } catch (int e) { std::printf(\"caught %d\\n\", e); } return 0; }\n";
    let inputs =
        [compile(&t, "main.cc", main), compile(&t, "lib.cc", "int f(int x) { if (x > 1) throw x * 3; return x; }\n")];
    let link = |image: &str| checked_log(incremental_driver(&t, "c++", &["-static"], "out", image).args(&inputs));
    expect_route(link("out"), "full");
    assert_eq!(stdout(&t.path("out"), &[]), "caught 6\n");
    compile(
        &t,
        "lib.cc",
        "int g(int x) { if (x > 3) throw x + 7; return x; }\nint f(int x) { return g(x * 2) * 3 + 1; }\n",
    );
    expect_route(link("out"), "replace");
    link("fresh");
    assert_eq!(stdout(&t.path("out"), &[]), "caught 11\n");
    assert_loads_like(&t.path("out"), &t.path("fresh"));
}

/// Two functions that call each other keep neither: a link that collects
/// unused sections drops both once their one outside caller goes, with
/// the import one of them uses. A patch takes an unchanged section for a
/// use only while the chain of references that kept it holds, so it sees
/// that each was kept through the object that changes, and drops them too.
#[test]
fn sections_that_keep_only_each_other_are_no_use() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.pie(
        "main.c",
        "#include <stdio.h>\nint value(int);\nint main(void) { printf(\"%d\\n\", value(2)); return 0; }\n",
    );
    let ping = t.pie("ping.c", "int pong(int);\nint ping(int n) { return n > 0 ? pong(n - 1) : 0; }\n");
    let pong = "#include <unistd.h>\nint ping(int);\nint pong(int n) { return (getpgrp() > 0) + (n > 0 ? ping(n - 1) : 0); }\n";
    let pong = t.pie("pong.c", pong);
    let lib = t.pie("lib.c", "int ping(int);\nint value(int x) { return x * 3 + ping(1); }\n");
    let inputs = initial_link([main, lib, ping, pong], &t);
    t.pie("lib.c", "int value(int x) { return x * 3 + 1; }\nint more(int x) { return x + 5; }\n");
    relink_and_compare(&t, &inputs, "replace");
    assert!(!imports(&t, "getpgrp"));
}

/// A link loads an archive's member where something first asks for a name
/// it defines, and members with constructors run them in that order. An
/// edit that asks one for another name after the first, or asks a member
/// that an object before the archive asks for anyway, loads them as before
/// and is re-placed; one that asks them in another order links in full.
#[test]
fn asking_more_of_a_member_with_constructors_keeps_its_place() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let member = |n: u32| {
        format!(
            "#include <stdio.h>\nint f{n}(int x) {{ return x + {n}; }}\nint g{n}(int x) {{ return x * {n}; }}\n\
             __attribute__((constructor)) static void init{n}(void) {{ puts(\"init {n}\"); }}\n"
        )
    };
    let lib = |body: &str| format!("int f1(int), g1(int), f2(int), g2(int);\nint value(int x) {{ return {body}; }}\n");
    // (what main asks for itself, the library before, the library after, the route)
    let cases = [
        ("0", "f1(x) + f2(x)", "f1(x) + f2(x) + g1(x) + g2(x)", "replace"),
        ("0", "f1(x) + f2(x)", "f2(x) + f1(x)", "full"),
        ("0", "f1(x)", "f1(x) + f2(x)", "full"),
        ("f1(1)", "f2(x)", "f2(x) + g2(x)", "replace"),
        // The object before the archive asks for the member, the only one
        // of its archive with a constructor: the edit's request is not
        // what loads it.
        ("f1(1)", "x", "g1(x)", "replace"),
        ("0", "x", "g1(x)", "full"),
    ];
    for (asks, before, after, verdict) in cases {
        let mut t = TestDir::new();
        let main = format!(
            "#include <stdio.h>\nint value(int); int f1(int);\nint main(void) {{ printf(\"%d %d\\n\", {asks}, value(2)); return 0; }}\n"
        );
        let main = t.pie("main.c", &main);
        let members = [t.pie("m1.c", &member(1)), t.pie("m2.c", &member(2))];
        // The last two cases' archive holds the first member alone.
        let held = if before == "x" { &members[..1] } else { &members[..] };
        let archive = pack_archive(&t, "libreg.a", held, "pack the archive");
        let inputs = initial_link([main, t.pie("lib.c", &lib(before)), archive], &t);
        relink_edit(&mut t, &inputs, "lib.c", &lib(after), verdict);
    }
}

/// What an object has that no global name pins (a table of addresses, a
/// table of constants) goes where the object had such a section before,
/// while it fits: each patch took new room for it in a patch segment once,
/// and the second or the sixth such edit linked in full.
#[test]
fn unnamed_tables_go_where_they_were_patch_after_patch() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let lib = |n: usize| {
        let count = 25_000 - 8 * n;
        format!(
            "static int a = 1, b = 2;\n\
             static int *const places[{count}] = {{ [0 ... {last}] = &a, [{n}] = &b }};\n\
             static const long numbers[{count}] = {{ [0 ... {last}] = 7, [{n}] = {n} }};\n\
             int value(int i) {{ return *places[i] + (int)numbers[i]; }}\n",
            last = count - 1
        )
    };
    let mut t = TestDir::new();
    let main = "#include <stdio.h>\nint value(int);\n\
                int main(int argc, char **argv) { printf(\"%d %d\\n\", value(argc), value(20)); return 0; }\n";
    let inputs = initial_link([t.pie("main.c", main), t.pie("lib.c", &lib(0))], &t);
    for n in 1..=8 {
        relink_edit(&mut t, &inputs, "lib.c", &lib(n), "replace");
    }
}

/// A hidden reference that goes, to a name the image does not hold (its
/// definition was collected with the code that used it), changes nothing
/// when nothing refers to the name any more: the edit that removes a
/// function's last use, with the function or without, is re-placed in a
/// link that exports nothing. While another object still refers to it, a
/// full link decides what the name is without that view.
#[test]
fn a_hidden_reference_that_goes_with_its_last_use_is_re_placed() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let helper = "int helper(void) { return 1; }\n";
    let other = "int other(void) { return 2; }\n";
    let unused = "extern int helper(void) __attribute__((visibility(\"hidden\")));\n\
                  int unused(void) { return helper(); }\n";
    let value = "int value(void) { return 3; }\n";
    let main = "#include <stdio.h>\nint value(void), other(void);\n\
                int main(void) { printf(\"%d %d\\n\", value(), other()); return 0; }\n";
    let user = "int helper(void);\nint also_unused(void) { return helper(); }\n";
    // (the definer after the edit, whether another object refers to the name, the route)
    let cases = [
        (other.to_string(), false, "replace"),
        (format!("{helper}{other}\n"), false, "replace"),
        (format!("{helper}{other}\n"), true, "full"),
    ];
    for (definer, used, verdict) in cases {
        let mut t = TestDir::new();
        let mut inputs = vec![
            t.pie("main.c", main),
            t.pie("a.c", &format!("{helper}{other}")),
            t.pie("b.c", &format!("{unused}{value}")),
        ];
        if used {
            inputs.push(t.pie("c.c", user));
        }
        expect_route(link(&t, &inputs, false).1, "full");
        t.pie("a.c", &definer);
        relink_edit(&mut t, &inputs, "b.c", value, verdict);
    }
}

/// A name another view hides still is what it was when one hidden view of
/// it goes: the definition's own, as rustc's items have, or an unchanged
/// object's reference.
#[test]
fn a_hidden_reference_that_goes_leaves_a_name_another_view_hides() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let hidden = "__attribute__((visibility(\"hidden\")))";
    let unused = format!("extern int helper(void) {hidden};\nint unused(void) {{ return helper(); }}\n");
    let value = "int value(void) { return 3; }\n";
    let main = "#include <stdio.h>\nint value(void), other(void);\n\
                int main(void) { printf(\"%d %d\\n\", value(), other()); return 0; }\n";
    let user = format!("extern int helper(void) {hidden};\nint also_unused(void) {{ return helper(); }}\n");
    // (how the definer has the name, whether an unchanged object refers to it hidden)
    for (how, used) in [(hidden, false), ("", true)] {
        let definer = |n: u32| format!("{how} int helper(void) {{ return 1; }}\nint other(void) {{ return {n}; }}\n");
        let mut t = TestDir::new();
        let mut inputs =
            vec![t.pie("main.c", main), t.pie("a.c", &definer(2)), t.pie("b.c", &format!("{unused}{value}"))];
        if used {
            inputs.push(t.pie("c.c", &user));
        }
        expect_route(link(&t, &inputs, false).1, "full");
        t.pie("a.c", &definer(4));
        relink_edit(&mut t, &inputs, "b.c", value, "replace");
    }
}

/// A full link notes what each archive member it read hashes to, and the
/// first patch tells a rebuilt archive's unchanged members by that: it
/// proves none of them against the image.
#[test]
fn the_first_patch_knows_a_rebuilt_archives_unchanged_members_by_hash() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = "#include <stdio.h>\nint value(int), other(int);\n\
                int main(int argc, char **argv) { printf(\"%d %d\\n\", value(argc), other(argc)); return 0; }\n";
    let main = t.pie("main.c", main);
    archive_edits(&mut t, "rcs", main, |n, log| {
        // The first patch has the link's hashes; the second has its own state.
        assert_eq!(log.contains("archive member hashes: 2 noted by the link"), n == 1, "{log}");
    });
}

/// A function too short to hold a jump (rustc's empty functions are one
/// `ret`) that grows has nowhere to leave one: it moves as data does, and
/// the objects that call it are laid out again.
#[test]
fn a_function_with_no_room_for_a_jump_moves_with_its_callers() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = "#include <stdio.h>\nint tiny(int);\nint (*taken)(int) = tiny;\n\
                int main(int argc, char **argv) { printf(\"%d %d\\n\", tiny(argc), taken(4)); return 0; }\n";
    let inputs =
        [t.pie("main.c", main), t.pie("lib.c", "__attribute__((naked)) int tiny(int x) { __asm__(\"ret\"); }\n")];
    expect_route(link(&t, &inputs, false).1, "full");
    t.pie("lib.c", "int tiny(int x) { return x * 3 + 1; }\n");
    relink_reporting(&t, &inputs, "replace", "1 added from unchanged inputs");
    assert_eq!(stdout(&t.path("out"), &[]), "4 13\n");
}

/// An unchanged object a patch added a section to (one the link had
/// collected, which an edit elsewhere came to use) is laid out again whole
/// when it changes itself, unless the link's record says it keeps a
/// table's member: it linked in full whenever the link collected sections.
#[test]
fn an_object_placed_in_part_is_laid_out_again_when_it_changes() {
    let Some((mut t, main)) = replacement_main() else { return };
    let util = |n: u32| format!("int one(int x) {{ return x + {n}; }}\nint two(int x) {{ return x * 2 + {n}; }}\n");
    let lib = |body: &str| format!("int one(int), two(int);\nint value(int x) {{ return {body}; }}\n{GREET}");
    let inputs = initial_link([main, t.pie("lib.c", &lib("one(x)")), t.pie("util.c", &util(1))], &t);
    t.pie("lib.c", &lib("one(x) + two(x)"));
    relink_reporting(&t, &inputs, "replace", "1 added from unchanged inputs");
    for n in [300, 70_000] {
        relink_edit(&mut t, &inputs, "util.c", &util(n), "replace");
    }
}

/// An edit that asks an archive's member for another name is re-placed
/// though a patch has placed the member since the link, as when none has:
/// only a member with a part in a section ordered by place (an
/// initializer) is one whose loading the request could move.
#[test]
fn asking_more_of_a_member_a_patch_has_placed_is_re_placed() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for (constructor, verdict) in
        [("", "replace"), ("__attribute__((constructor)) static void init(void) {}\n", "full")]
    {
        let mut t = TestDir::new();
        let main = "#include <stdio.h>\nint value(int);\n\
                    int main(int argc, char **argv) { printf(\"%d\\n\", value(argc)); return 0; }\n";
        let member = |more: &str| {
            // The member uses the other name itself: it has that section already.
            format!("{constructor}int g1(int x) {{ return x * 3; }}\nint f1(int x) {{ return g1(x) + {more}; }}\n")
        };
        let lib = |body: &str| format!("int f1(int), g1(int);\nint value(int x) {{ return {body}; }}\n");
        let archive = t.path("libu.a");
        let pack = |t: &mut TestDir, more: &str| {
            let member = t.pie("m1.c", &member(more));
            let _ = std::fs::remove_file(&archive);
            output_ok(Command::new("ar").arg("rcs").arg(&archive).arg(member), "pack the archive");
        };
        pack(&mut t, "2");
        let inputs = initial_link([t.pie("main.c", main), t.pie("lib.c", &lib("f1(x)")), archive.clone()], &t);
        // A patch places the member.
        pack(&mut t, "(x > 3 ? g1(x + 1) : 7) + 9");
        relink_and_compare(&t, &inputs, "replace");
        relink_edit(&mut t, &inputs, "lib.c", &lib("f1(x) + g1(x)"), verdict);
    }
}

/// With `--gc-sections`, only what an edited object's kept sections use
/// pulls in the objects that define it: a reference only a collected
/// function makes leaves the definition the link collected where it was
/// (a Rust edit's codegen units hold much dead code, whose references
/// pulled objects in, and theirs more). One a kept function makes places
/// it, and one to an archive member the link did not load loads it, as a
/// full link loads a member for any reference.
#[test]
fn only_kept_sections_of_an_edited_object_pull_in_collected_definitions() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let mut t = TestDir::new();
    let main = t.pie("main.c", MAIN);
    let lib = |body: &str, dead: &str| {
        format!(
            "int helper(int), loaded(int);\nint value(int x) {{ return {body}; }}\n\
             int unused(int x) {{ return {dead}; }}\n{GREET}"
        )
    };
    let helper = t.pie("helper.c", "int helper(int x) { return x * 7; }\nint other(int x) { return x; }\n");
    let member = "#include <stdio.h>\n__attribute__((constructor)) static void hello(void) { puts(\"loaded\"); }\n\
                  int loaded(int x) { return x + 100; }\n";
    let archive = pie_archive(&mut t, "loaded", member);
    let inputs = initial_link([main, t.pie("lib.c", &lib("x + 1", "x")), helper, archive], &t);
    t.pie("lib.c", &lib("x + 2", "helper(x)"));
    relink_reporting(&t, &inputs, "replace", "1 objects changed, 0 added from unchanged inputs");
    t.pie("lib.c", &lib("helper(x)", "helper(x)"));
    relink_reporting(&t, &inputs, "replace", "1 objects changed, 1 added from unchanged inputs");
    t.pie("lib.c", &lib("helper(x)", "loaded(x)"));
    let (_, log) = link(&t, &inputs, false);
    assert!(stdout(&t.path("out"), &[]).starts_with("loaded\n"), "{log}");
    let (fresh, _) = link(&t, &inputs, true);
    assert_eq!(stdout(&t.path("out"), &[]), stdout(&fresh, &[]), "{log}");
    assert_loads_like(&t.path("out"), &fresh);
}

/// A function that moves takes the objects that call it with it, one a
/// patch placed in part among them (an unchanged object given a section
/// the link had collected), in an earlier patch or in this one: it is laid
/// out again whole.
#[test]
fn what_moves_takes_an_object_placed_in_part_with_it() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for together in [false, true] {
        let mut t = TestDir::new();
        let main = t.pie("main.c", MAIN);
        let util = "int tiny(int);\nint one(int x) { return tiny(x) + 1; }\nint two(int x) { return tiny(x) * 2; }\n";
        let lib = |body: &str| format!("int one(int), two(int);\nint value(int x) {{ return {body}; }}\n{GREET}");
        let short = "__attribute__((naked)) int tiny(int x) { __asm__(\"mov %edi, %eax; ret\"); }\n";
        let inputs = [main, t.pie("lib.c", &lib("one(x)")), t.pie("util.c", util), t.pie("tiny.c", short)];
        expect_route(link(&t, &inputs, false).1, "full");
        t.pie("lib.c", &lib("one(x) + two(x)"));
        if !together {
            relink_reporting(&t, &inputs, "replace", "1 added from unchanged inputs");
        }
        relink_edit(&mut t, &inputs, "tiny.c", "int tiny(int x) { return x * 5 + 3; }\n", "replace");
    }
}

/// A first strong reference to a name the image defines weak is re-placed
/// while nothing a link could still load defines the name. Where an
/// archive's member the link did not take defines it, a full link would
/// take the member for a reference that comes before the weak definition,
/// and bind to it.
#[test]
fn a_new_reference_to_a_weak_definition_minds_what_a_link_could_load() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for (provider, verdict, printed) in [(false, "replace", "6 1\n"), (true, "full", "105 100\n")] {
        let mut t = TestDir::new();
        let main = "#include <stdio.h>\nint value(void), g(void);\n\
                    int main(void) { printf(\"%d %d\\n\", value(), g()); return 0; }\n";
        let lib = |body: &str| format!("int used(void), f(void);\nint value(void) {{ return {body}; }}\n");
        let weak = "__attribute__((weak)) int f(void) { return 1; }\nint g(void) { return f(); }\n";
        let mut members = vec![t.pie("u.c", "int used(void) { return 5; }\n")];
        if provider {
            members.push(t.pie("s.c", "int f(void) { return 100; }\n"));
        }
        let archive = pack_archive(&t, "liba.a", &members, "pack the archive");
        let inputs = [t.pie("main.c", main), t.pie("lib.c", &lib("used()")), archive, t.pie("weak.c", weak)];
        expect_route(link(&t, &inputs, false).1, "full");
        assert_eq!(stdout(&t.path("out"), &[]), "5 1\n");
        relink_edit(&mut t, &inputs, "lib.c", &lib("used() + f()"), verdict);
        assert_eq!(stdout(&t.path("out"), &[]), printed);
    }
}

/// The addresses `name` and the image's read-only-after-relocation range
/// have in `image`.
fn protected(image: &Path, name: &str) -> (u64, std::ops::Range<u64>) {
    let run = |tool: &str, flag: &str| {
        let out = Command::new(tool).arg(flag).arg(image).output().unwrap();
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let hex = |word: &str| u64::from_str_radix(word.trim_start_matches("0x"), 16).unwrap();
    let symbols = run("nm", "--defined-only");
    let at = symbols.lines().find(|line| line.split_whitespace().nth(2) == Some(name)).expect("the symbol");
    let headers = run("readelf", "-lW");
    let range: Vec<&str> =
        headers.lines().find(|line| line.contains("GNU_RELRO")).unwrap().split_whitespace().collect();
    (hex(at.split_whitespace().next().unwrap()), hex(range[2])..hex(range[2]) + hex(range[5]))
}

/// What the loader makes read-only once it has relocated it stays so in a
/// patched image: a table of addresses that outgrows its place and a slot
/// the patch adds to the global offset table go to the room the full link
/// left at the table's end, inside the protected range, and not to a patch
/// segment that stays writable. A full link after the patches clears it.
#[test]
fn relocated_data_a_patch_moves_stays_protected() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = "#include <stdio.h>\nint value(int);\nextern int *const table[];\n\
                int main(int argc, char **argv) { printf(\"%d %d\\n\", value(argc), *table[0]); return 0; }\n";
    let lib = |count: usize, extra: &str| {
        format!(
            "extern int other;\nint a = 4, b = 6;\nint *const table[{count}] = {{ &a, &b }};\n\
             int value(int x) {{ return *table[x & 1] + x{extra}; }}\n"
        )
    };
    let inputs = [t.pie("main.c", main), t.pie("lib.c", &lib(2, "")), t.pie("other.c", "int other = 9;\n")];
    expect_route(link(&t, &inputs, false).1, "full");
    for (count, extra) in [(300, ""), (500, " + other"), (800, " + other")] {
        relink_edit(&mut t, &inputs, "lib.c", &lib(count, extra), "replace");
        let (at, range) = protected(&t.path("out"), "table");
        assert!(range.contains(&at) && range.contains(&(at + 8 * count as u64 - 1)), "{at:#x} {range:#x?}");
    }
    // The same objects linked in full over the patched output: as a fresh link.
    std::fs::remove_file(t.path("cache")).unwrap();
    expect_route(link(&t, &inputs, false).1, "full");
    let (fresh, _) = link(&t, &inputs, true);
    assert!(std::fs::read(t.path("out")).unwrap() == std::fs::read(fresh).unwrap(), "a patch's bytes stay in the room");
}

/// A link that takes a shared library only as needed names it while an
/// object refers strongly to a name it defines. An edit that drops the
/// last such reference, or adds the first, changes the libraries a full
/// link names: it is linked in full, and re-placed while another strong
/// import of the library stays.
#[test]
fn an_edit_that_changes_the_libraries_a_link_needs_links_in_full() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for (other, verdict) in [("0", "full"), ("xother()", "replace")] {
        let mut t = TestDir::new();
        let library = t.obj("x.c", "int xvalue(void) { return 40; }\nint xother(void) { return 2; }\n", &["-fPIC"]);
        output_ok(Command::new("cc").arg("-shared").arg("-o").arg(t.path("libx.so")).arg(library), "link the library");
        let main = format!(
            "#include <stdio.h>\nint value(void), xother(void);\n\
             int main(void) {{ printf(\"%d %d\\n\", value(), {other}); return 0; }}\n"
        );
        // The reference is in code the link collects: it imports nothing
        // for it, and still takes the library for it.
        let lib = |body: &str| {
            format!("int xvalue(void);\nint unused(void) {{ return {body}; }}\nint value(void) {{ return 7; }}\n")
        };
        let inputs = [
            t.pie("main.c", &main),
            t.pie("lib.c", &lib("xvalue()")),
            "-Wl,--as-needed".into(),
            t.path("libx.so"),
            format!("-Wl,-rpath,{}", t.dir.path().display()).into(),
        ];
        expect_route(link(&t, &inputs, false).1, "full");
        // The last reference goes, and then comes again.
        for body in ["7", "xvalue()"] {
            relink_edit(&mut t, &inputs, "lib.c", &lib(body), verdict);
        }
    }
}

/// An archive's member goes when the one name that selected it does: the
/// edit that removes a function from the member and its call from the
/// program leaves nothing a link would take the member for, though no
/// member defines the name any more to say which it was.
#[test]
fn a_member_whose_selecting_name_is_removed_is_selected_no_longer() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = |call: &str| {
        format!(
            "#include <stdio.h>\nint sel(void);\nvoid p_rep(void) __attribute__((weak));\n\
             int main(void) {{ printf(\"%d\\n\", {call}); if (p_rep) p_rep(); return 0; }}\n"
        )
    };
    let member = |sel: &str| format!("#include <stdio.h>\n{sel}void p_rep(void) {{ puts(\"p linked\"); }}\n");
    let archive = t.path("libp.a");
    let pack = |t: &mut TestDir, sel: &str| {
        let member = t.pie("p.c", &member(sel));
        let _ = std::fs::remove_file(&archive);
        output_ok(Command::new("ar").arg("rcs").arg(&archive).arg(member), "pack the archive");
    };
    pack(&mut t, "int sel(void) { return 5; }\n");
    let inputs = initial_link([t.pie("main.c", &main("sel()")), archive.clone()], &t);
    assert_eq!(stdout(&t.path("out"), &[]), "5\np linked\n");
    pack(&mut t, "");
    relink_edit(&mut t, &inputs, "main.c", &main("0"), "full");
    assert_eq!(stdout(&t.path("out"), &[]), "0\n");
}

/// An object with several initializer sections (a C++ object has one for
/// its own initializers and one for each inline variable's) is re-placed
/// when it has as many as it had, each of its size: each takes the place
/// the one before it had among the program's initializers, in turn.
#[test]
fn an_object_with_several_initializer_sections_is_re_placed() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let lib = |n: u32, more: &str| {
        format!(
            "#include <stdio.h>\nvoid second(void) {{ printf(\"second {n}\\n\"); }}\n\
             __asm__(\".pushsection .init_array,\\\"aw\\\",@init_array,unique,7\\n.quad second\\n.popsection\");\n\
             __attribute__((constructor)) static void first(void) {{ printf(\"first {n}\\n\"); }}\n\
             int value(int x) {{ return x + {n}{more}; }}\nconst char *greet(void) {{ return \"hi\"; }}\n"
        )
    };
    let mut t = TestDir::new();
    let early = "#include <stdio.h>\n__attribute__((constructor)) static void early(void) { puts(\"early\"); }\n";
    let late = "#include <stdio.h>\n__attribute__((constructor)) static void late(void) { puts(\"late\"); }\n";
    let inputs = [t.pie("main.c", MAIN), t.pie("early.c", early), t.pie("lib.c", &lib(1, "")), t.pie("late.c", late)];
    expect_route(link(&t, &inputs, false).1, "full");
    for (n, more) in [(2, " + (x > 2 ? 40 : 4)"), (3, ""), (4, " * 3 + (x & 1)")] {
        relink_edit(&mut t, &inputs, "lib.c", &lib(n, more), "replace");
        assert!(stdout(&t.path("out"), &[]).starts_with(&format!("early\nsecond {n}\nfirst {n}\nlate\n")));
    }
}

/// An inline function one object compiles hidden is hidden in the image
/// whatever the others say of it. An edit to an object that leaves its own
/// copy default, as it was, is re-placed: the image differs from that
/// object's view, and did before.
#[test]
fn a_name_another_object_hides_does_not_stop_an_edit() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let shared = |how: &str| format!("{how} __attribute__((weak, noinline)) int inlined(int x) {{ return x + 1; }}\n");
    let lib = |body: &str| format!("{}int value(int x) {{ return {body}; }}\n", shared(""));
    let hider =
        format!("{}int hides(int x) {{ return inlined(x); }}\n", shared("__attribute__((visibility(\"hidden\")))"));
    let main = "#include <stdio.h>\nint value(int), hides(int);\n\
                int main(int argc, char **argv) { printf(\"%d %d\\n\", value(argc), hides(argc)); return 0; }\n";
    let mut t = TestDir::new();
    let inputs = [t.pie("main.c", main), t.pie("hider.c", &hider), t.pie("lib.c", &lib("inlined(x) * 3"))];
    expect_route(link(&t, &inputs, false).1, "full");
    for body in ["inlined(x) * 5 + (x > 1 ? inlined(x + 2) : 9)", "inlined(x)"] {
        relink_edit(&mut t, &inputs, "lib.c", &lib(body), "replace");
    }
    // An inline function of C++ is in a group, and the edited object's
    // copy is the image's, a local there: the other object's view hid it.
    let shared = |how: &str| format!("{how} inline __attribute__((noinline)) int inlined(int x) {{ return x + 1; }}\n");
    let lib = |body: &str| format!("{}extern \"C\" int value(int x) {{ return {body}; }}\n", shared(""));
    let hider = format!(
        "{}extern \"C\" int hides(int x) {{ return inlined(x); }}\n",
        shared("__attribute__((visibility(\"hidden\")))")
    );
    let mut t = TestDir::new();
    let plus = [FLAGS, &["-fno-exceptions"]].concat();
    let inputs =
        [t.pie("main.c", main), t.obj("lib.cc", &lib("inlined(x) * 3"), &plus), t.obj("hider.cc", &hider, &plus)];
    // As GNU ld leaves a hidden name global, and as LLD makes it local.
    for personality in ["gnu", "lld"] {
        let relink = |t: &TestDir, cold: bool| {
            let mut command = driver(t, "cc");
            command.args(LINK).arg("-o").arg(t.path(if cold { "fresh" } else { "out" })).args(&inputs);
            command.arg(if personality == "lld" { "-fuse-ld=lld" } else { "-fuse-ld=bfd" });
            let cache = if cold { "0".into() } else { t.path(&format!("cache-{personality}")) };
            checked_log(command.env("BALD_CACHE", cache))
        };
        let named = |t: &TestDir, image: &str| {
            let symbols = Command::new("readelf").arg("-Ws").arg(t.path(image)).output().unwrap();
            let symbols = String::from_utf8_lossy(&symbols.stdout).into_owned();
            let row = symbols.lines().find(|line| line.ends_with(" _Z7inlinedi")).expect("no inlined").to_owned();
            row.split_whitespace().skip(4).take(2).collect::<Vec<_>>().join(" ")
        };
        t.obj("lib.cc", &lib("inlined(x) * 3"), &plus);
        let _ = std::fs::remove_file(t.path("out"));
        assert_eq!(route(&relink(&t, false)), "full", "{personality}");
        for body in ["inlined(x) * 5 + (x > 1 ? inlined(x + 2) : 9)", "inlined(x)"] {
            t.obj("lib.cc", &lib(body), &plus);
            let log = relink(&t, false);
            assert_eq!(route(&log), "replace", "{personality}: {log}");
            relink(&t, true);
            assert_eq!(stdout(&t.path("out"), &[]), stdout(&t.path("fresh"), &[]));
            assert_loads_like(&t.path("out"), &t.path("fresh"));
            assert_eq!(named(&t, "out"), named(&t, "fresh"), "{personality}");
        }
    }
}

#[track_caller]
fn shared_link(t: &TestDir, inputs: &[PathBuf]) -> String {
    driver_relink(t, &["-shared"], "libuse.so", "libuse.so", inputs)
}

#[track_caller]
fn compare_shared(t: &TestDir, inputs: &[PathBuf]) {
    driver_relink(t, &["-shared"], "libuse.so", "fresh.so", inputs);
    assert_loads_like(&t.path("libuse.so"), &t.path("fresh.so"));
}

#[track_caller]
fn check_shared_replacement(t: &TestDir, inputs: &[PathBuf]) {
    expect_route(shared_link(t, inputs), "replace");
    compare_shared(t, inputs);
}

/// A library without a global offset table has no room for a patch at the
/// end of one. A constant table, a slot and a thread-local block's first
/// contents then came to be writable for good, where a full link has the
/// loader protect them.
#[test]
fn what_the_loader_protects_stays_so_without_a_global_offset_table() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let pic = [FLAGS, &["-fPIC", "-ftls-model=local-dynamic"]].concat();
    let table = "static int one;\nint *const table[] = { &one, &one, &one };\n";
    let block = "static __thread int block[4] = { 1, 2, 3, 4 };\nint *where(int x) { return &block[x]; }\n";
    let slot = "extern int other(int);\nint (*pick(void))(int) { return other; }\n";
    for added in [table, block, slot] {
        let mut t = TestDir::new();
        let source = |more: &str| {
            format!("static int zero;\nint *const first[] = {{ &zero }};\nint kept(int x) {{ return x + 1; }}\n{more}")
        };
        let lib = t.obj("lib.c", &source(""), &pic);
        let flags = ["-shared", "-nostdlib"];
        let inputs = [lib];
        expect_route(driver_relink(&t, &flags, "libuse.so", "libuse.so", &inputs), "full");
        assert!(!readelf("-S", &t.path("libuse.so")).contains(" .got "), "a global offset table");
        t.obj("lib.c", &source(added), &pic);
        driver_relink(&t, &flags, "libuse.so", "libuse.so", &inputs);
        driver_relink(&t, &flags, "libuse.so", "fresh.so", &inputs);
        assert_loads_like(&t.path("libuse.so"), &t.path("fresh.so"));
    }
}

/// The segments a patch adds have the page size that the link chose, as its
/// others do. A section's alignment may not exceed its segment's.
#[test]
fn added_segments_have_the_image_s_page_size() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for page in ["0x1000", "0x4000", "0x200000"] {
        let mut t = TestDir::new();
        let main = t.obj("main.c", "int value(int); int main(void) { return value(3) != 4; }", FLAGS);
        let inputs = [main, t.obj("lib.c", "int value(int x) { return x + 1; }", FLAGS)];
        let option = format!("-Wl,-z,max-page-size={page}");
        let flags = [option.as_str()];
        expect_route(driver_relink(&t, &flags, "out", "out", &inputs), "full");
        let grown = "static int calls = 1; int value(int x) { return x * calls++ - x * (calls - 2) + 1; }";
        t.obj("lib.c", grown, FLAGS);
        expect_route(driver_relink(&t, &flags, "out", "out", &inputs), "replace");
        let segments = readelf("-l", &t.path("out"));
        let aligned: Vec<_> = (segments.lines().filter(|line| line.trim_start().starts_with("LOAD")))
            .filter_map(|line| line.split_whitespace().last())
            .collect();
        assert!(aligned.len() > 4 && aligned.iter().all(|&align| align == page), "{segments}");
        assert!(Command::new(t.path("out")).status().unwrap().success());
    }
}

/// A place that an object has among a patch's own data is writable for good.
/// Pointers that the loader protects must not take it over.
#[test]
fn what_the_loader_protects_takes_no_place_of_a_patch_s_data() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let pic = [FLAGS, &["-fPIC"]].concat();
    let source = |more: &str| {
        format!("extern int other(int);\nint (*pick(void))(int) {{ return other; }}\nstatic int zero;\n{more}")
    };
    let first = "int *const first[] = { &zero };\n";
    let added = "static int words[8] = { 1, 2, 3, 4 };\nint word(int x) { return words[x]++; }\n";
    let grown = "int *const first[] = { &zero, &zero };\n";
    let mut t = TestDir::new();
    let flags = ["-shared", "-nostdlib"];
    let inputs = [t.obj("lib.c", &source(first), &pic)];
    expect_route(driver_relink(&t, &flags, "libuse.so", "libuse.so", &inputs), "full");
    for source in [source(&format!("{first}{added}")), source(grown)] {
        t.obj("lib.c", &source, &pic);
        expect_route(driver_relink(&t, &flags, "libuse.so", "libuse.so", &inputs), "replace");
        driver_relink(&t, &flags, "libuse.so", "fresh.so", &inputs);
        assert_loads_like(&t.path("libuse.so"), &t.path("fresh.so"));
    }
}

/// A GNU link of a shared library binds a protected export locally (GNU ld
/// PR 33260), its address included: an edit to an object that takes one is
/// re-placed, as one that only calls it is, and loads as a full link does.
#[test]
fn the_address_of_a_protected_export_is_re_placed() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let pic = [FLAGS, &["-fPIC"]].concat();
    let guarded = "__attribute__((visibility(\"protected\")))";
    let lib = |taken: bool, body: &str| {
        let table = if taken { "int (*const table[2])(int) = { kept, kept };\n" } else { "" };
        format!("{guarded} int kept(int x) {{ return x + 1; }}\n{table}int api(int x) {{ return {body}; }}\n")
    };
    for taken in [false, true] {
        let mut t = TestDir::new();
        let inputs = [t.obj("lib.c", &lib(taken, "kept(x) * 2"), &pic)];
        expect_route(shared_link(&t, &inputs), "full");
        t.obj("lib.c", &lib(taken, "kept(x) * 5 + (x > 3 ? kept(x + 2) * kept(x) : 3)"), &pic);
        check_shared_replacement(&t, &inputs);
    }
}

/// A shared library binds a reference to its own export as it does one to
/// an import, and the last reference to go takes the binding with it. An
/// object that defines the name refers to it too where its code reads it:
/// every object that uses a C++ class defines its table of virtual
/// functions, and none leaves it undefined. An edit of one of them that
/// does not read the name leaves the others' references, and is re-placed.
#[test]
fn an_object_that_defines_a_name_refers_to_it_too() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let pic = [FLAGS, &["-fPIC"]].concat();
    let mut t = TestDir::new();
    let table = "__attribute__((weak)) int table[2] = { 40, 2 };\n";
    let quiet = |body: &str| format!("{table}int quiet(int x) {{ return {body}; }}\n");
    t.obj("quiet.c", &quiet("x + 1"), &pic);
    t.obj("reads.c", &format!("{table}int reads(int i) {{ return table[i]; }}\n"), &pic);
    let inputs = [t.path("quiet.o"), t.path("reads.o")];
    expect_route(shared_link(&t, &inputs), "full");
    for body in ["x * 5 + (x > 3 ? x * x : 7)", "x - 9"] {
        t.obj("quiet.c", &quiet(body), &pic);
        check_shared_replacement(&t, &inputs);
    }
}

/// A shared library's code reaches a thread-local through slots the loader
/// fills: a pair for a variable another module may define, the library's
/// own module for one it alone names, an offset from the thread pointer
/// for one read initial-exec. Its link made one for each access some
/// object has. An edit that leaves an object's accesses what they were is
/// re-placed, and its code reads those slots; one that reads another
/// thread-local so, or stops reading one, has a full link make other
/// slots.
#[test]
fn a_shared_librarys_code_reads_thread_locals_through_the_slots_its_link_made() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let pic = [FLAGS, &["-fPIC"]].concat();
    let mut t = TestDir::new();
    let main = t.pie("main.c", replace_tls::MAIN);
    t.obj("value.c", &replace_tls::value(500, 0, ""), &pic);
    let optimized = [&pic[..], &["-O2"]].concat();
    t.obj("first.c", &replace_tls::first(10, "counter++ + quiet"), &pic);
    t.obj("second.c", &replace_tls::second(20), &pic);
    t.obj("third.c", &replace_tls::third(5), &optimized);
    let inputs = [t.path("value.o"), t.path("first.o"), t.path("second.o"), t.path("third.o")];
    expect_route(shared_link(&t, &inputs), "full");
    let mut program = driver(&t, "cc");
    program.arg("-o").arg(t.path("program")).arg(&main).arg("-ldl");
    program.args(["-Wl,-rpath,$ORIGIN", "-Wl,--no-fork"]);
    output_ok(&mut program, "program");
    assert_eq!(stdout(&t.path("program"), &[]), "581 3022 584 79\n");
    for (file, source, verdict, says) in replace_tls::edits() {
        t.obj(file, &source, if file == "third.c" { &optimized } else { &pic });
        let log = shared_link(&t, &inputs);
        // (An edit of data alone is patched where the data is.)
        let verdict = if verdict == "patched" && route(&log) != "full" { route(&log) } else { verdict };
        assert_eq!(route(&log), verdict, "{says}: {log}");
        assert_eq!(stdout(&t.path("program"), &[]), says, "{log}");
        compare_shared(&t, &inputs);
    }
}

/// A link makes a slot for each thread-local that only its object names
/// and reads through the loader. An edit that reads one fewer leaves a
/// slot, and what tells the loader to fill it, that a full link would not
/// have; so it links in full, though every slot the edit reads is there.
#[test]
fn a_local_thread_local_no_longer_read_through_the_loader_takes_a_full_link() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let pic = ["-O0", "-fPIC"];
    let unit = |both: bool, add: i32| {
        let reads = if both { "one + two" } else { "one" };
        format!(
            "static __thread long one = 1;\n__attribute__((used)) static __thread long two = 2;\n\
             int reads(int x) {{ return (int)({reads}) + x + {add}; }}\n"
        )
    };
    let mut t = TestDir::new();
    t.obj("unit.c", &unit(true, 0), &pic);
    let inputs = [t.path("unit.o")];
    expect_route(shared_link(&t, &inputs), "full");
    for (both, add, patched) in [(true, 100, true), (false, 100, false), (false, 2000, true), (true, 2000, false)] {
        t.obj("unit.c", &unit(both, add), &pic);
        let log = shared_link(&t, &inputs);
        assert_eq!(route(&log) != "full", patched, "{both} {add}: {log}");
        if !patched {
            // (One fewer is a slot too many; one more has no slot.)
            let why = if both { "the link made no slot" } else { "an edit changes which thread-locals" };
            assert!(log.contains(why), "{log}");
        }
        compare_shared(&t, &inputs);
    }
}

/// An object compiled without a section for each variable has its
/// zero-filled thread-locals in one, which the image's symbols show only
/// the named parts of: the link notes where the whole of it is, so an edit
/// of the object's code finds its thread-local data where it was.
#[test]
fn zero_filled_thread_locals_in_one_section_stay_where_they_are() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let unit = |add: i32| {
        format!(
            "static __thread long tally;\nstatic __thread char started;\n__thread long shown[4];\n\
             int bump(int x) {{\n  if (!started) {{ started = 1; tally = 5; }}\n\
               tally += x; shown[1] += tally;\n  return (int)shown[1] + {add};\n}}\n"
        )
    };
    let main = "#include <stdio.h>\nint bump(int);\nextern __thread long shown[4];\n\
                int main(void) { int a = bump(1), b = bump(2); printf(\"%d %d %ld\\n\", a, b, shown[1]); return 0; }\n";
    for shared in [true, false] {
        let mut t = TestDir::new();
        let pic: &[&str] = if shared { &["-O1", "-fPIC"] } else { &["-O1", "-fPIE"] };
        let main = t.obj("main.c", main, pic);
        t.obj("unit.c", &unit(10), pic);
        let image = if shared { "libunit.so" } else { "program" };
        let relink = |t: &TestDir, name: &str| {
            let mut command = incremental_driver(t, "cc", &[], image, name);
            if shared {
                command.arg("-shared").arg(t.path("unit.o"));
            } else {
                command.arg("-pie").arg(&main).arg(t.path("unit.o"));
            }
            checked_log(&mut command)
        };
        expect_route(relink(&t, image), "full");
        if shared {
            let mut program = driver(&t, "cc");
            program.arg("-o").arg(t.path("program")).arg(&main).arg(t.path("libunit.so"));
            program.args(["-Wl,-rpath,$ORIGIN", "-Wl,--no-fork"]);
            output_ok(&mut program, "program");
        }
        assert_eq!(stdout(&t.path("program"), &[]), "16 24 14\n");
        for (add, says) in [(1000, "1006 1014 14\n"), (20, "26 34 14\n")] {
            t.obj("unit.c", &unit(add), pic);
            let log = relink(&t, image);
            assert_eq!(route(&log), "replace", "shared {shared}: {log}");
            assert!(!log.contains("thread-local"), "shared {shared}: {log}");
            assert_eq!(stdout(&t.path("program"), &[]), says, "shared {shared}: {log}");
            relink(&t, "fresh");
            assert_loads_like(&t.path(image), &t.path("fresh"));
        }
    }
}

/// So is the address of one the edit adds, taken by another object than the
/// one that defines it, though that object sees a name not its own and the
/// image does not export it yet.
#[test]
fn the_address_of_a_protected_export_an_edit_adds_is_re_placed() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    let pic = [FLAGS, &["-fPIC"]].concat();
    let def = |added: bool| {
        let more = "__attribute__((visibility(\"protected\"))) int added(int x) { return x * 3; }\n";
        format!("int kept(int x) {{ return x + 1; }}\n{}", if added { more } else { "" })
    };
    let user = |added: bool| {
        let table = "int added(int);\nint (*const table[2])(int) = { added, added };\n";
        format!("int kept(int);\n{}int api(int x) {{ return kept(x) * 2; }}\n", if added { table } else { "" })
    };
    let mut t = TestDir::new();
    t.obj("def.c", &def(false), &pic);
    t.obj("user.c", &user(false), &pic);
    let inputs = [t.path("def.o"), t.path("user.o")];
    expect_route(shared_link(&t, &inputs), "full");
    t.obj("def.c", &def(true), &pic);
    t.obj("user.c", &user(true), &pic);
    check_shared_replacement(&t, &inputs);
}

/// Relink `main.o` and `edit.o` through gcc and bald `--incremental` into
/// `out` with the cache, or `cold` without it. The link's stderr.
fn gcc_relink(t: &TestDir, cold: bool) -> String {
    let mut command = driver(t, "gcc");
    command.arg(t.path("main.o")).arg(t.path("edit.o")).arg("-Wl,--incremental,--stats,--no-fork,--threads=1");
    command.arg("-o").arg(t.path(if cold { "cold" } else { "out" }));
    command.env("BALD_CACHE", if cold { "0".into() } else { t.path("cache") });
    checked_log(&mut command)
}

fn readelf(flag: &str, image: &Path) -> String {
    let out = Command::new("readelf").args([flag, "-W"]).arg(image).checked_output();
    String::from_utf8_lossy(&out.stdout).into_owned()
}

#[test]
fn renamed_and_removed_static_functions_leave_the_symbol_table() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.obj("main.c", "int g(int); int main(void){return g(3)==13 ? 0 : 1;}", &["-O0"]);
    let names = ["old_helper", "fresh_func", "last_helper"];
    for (step, name) in names.into_iter().enumerate() {
        let edit = format!(
            "static int {name}(int x){{volatile int y=x; return y*y+3;}} int g(int x){{volatile int y=x;return {name}(y)+1;}}"
        );
        t.obj("edit.c", &edit, &["-O0"]);
        let log = gcc_relink(&t, false);
        if step > 0 {
            assert!(log.contains("replace-link:"), "{log}");
        }
        let symbols = readelf("-s", &t.path("out"));
        for dead in names {
            assert_eq!(symbols.contains(dead), dead == name, "step {step}: {dead}");
        }
        assert!(run(&t.path("out")).status.success(), "step {step}");
    }
}

#[test]
fn removed_thread_locals_leave_the_geometry_of_a_cold_link() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for keep_template in [true, false] {
        let mut t = TestDir::new();
        let main = if keep_template {
            "__thread int retained_tls=1; int g(int); int main(void){return g(3)<0 || retained_tls!=1;}"
        } else {
            "int g(int); int main(void){return g(3)<0;}"
        };
        t.obj("main.c", main, &["-O1"]);
        let edits = [
            "__thread int tl_a=3; __thread int tl_z; int g(int x){volatile int y=x;tl_z+=y;return y+1+tl_a+tl_z;}",
            "__thread int tl_a=3; __thread int tl_z; int g(int x){volatile int y=x;tl_z+=y;y=y*y*7+5;return y+1+tl_a+tl_z;}",
            "int g(int x){volatile int y=x;y=y*y*3+1;return y+x;}",
        ];
        for (step, edit) in edits.into_iter().enumerate() {
            t.obj("edit.c", edit, &["-O1"]);
            let log = gcc_relink(&t, false);
            if step == 1 || (step == 2 && keep_template) {
                assert!(log.contains("replace-link:"), "step {step}: {log}");
            } else if step == 2 {
                assert!(!log.contains("replace-link:"), "{log}");
                assert!(log.contains("the last thread-local data goes, and its segment with it"), "{log}");
            }
        }
        gcc_relink(&t, true);
        for image in [t.path("out"), t.path("cold")] {
            let symbols = readelf("-s", &image);
            assert!(!symbols.contains("tl_z") && !symbols.contains("tl_a"), "{}", image.display());
            let has_tls = readelf("-l", &image).lines().any(|line| line.trim_start().starts_with("TLS "));
            assert_eq!(has_tls, keep_template, "{}", image.display());
            assert!(run(&image).status.success(), "{}", image.display());
        }
    }
}

/// A non-PIE executable hashes its canonical PLT entries, imports whose
/// addresses it publishes, before the names it defines: an edit that
/// exports a name more rebuilds the table with them among the hashed
/// entries, where the loader still finds them.
#[test]
fn a_non_pie_images_canonical_plt_entries_stay_hashed() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let flags = ["-O0", "-fno-pie", "-fasynchronous-unwind-tables", "-ffunction-sections", "-fdata-sections"];
    let main = "#include <stdio.h>\nint value(int);\nint main(int argc, char **argv) {\n\
                int (*volatile say)(const char *) = puts; (void)argv;\n\
                say(\"hi\"); printf(\"%d %d\\n\", value(argc), say == puts); return 0; }\n";
    let value = |extra: &str| format!("{extra}int value(int x) {{ return x * 3; }}\n");
    let inputs = [t.obj("main.c", main, &flags), t.obj("value.c", &value(""), &flags)];
    let link_flags = ["-no-pie", "-rdynamic"];
    expect_route(driver_relink(&t, &link_flags, "out", "out", &inputs), "full");
    t.obj("value.c", &value("int exported_too(int y) { return y + 1; }\n"), &flags);
    expect_route(driver_relink(&t, &link_flags, "out", "out", &inputs), "replace");
    driver_relink(&t, &link_flags, "out", "fresh", &inputs);
    assert_eq!(stdout(&t.path("out"), &[]), stdout(&t.path("fresh"), &[]));
    assert_loads_like(&t.path("out"), &t.path("fresh"));
}

/// A patch reads changed objects with its own reader. One a full link
/// refuses (here a pointer past its string section, which a full link finds
/// in no merged piece) is not patched in: the relink fails as a full link
/// does, rather than writing a program that reads past the strings.
#[test]
fn a_changed_object_a_full_link_refuses_is_not_patched_in() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main =
        "#include <stdio.h>\nextern const char *tab[];\nint main(void) { puts(tab[0]); puts(tab[1]); return 0; }\n";
    // Optimized, without -fdata-sections: the pointers name the merged
    // string section itself.
    let flags = ["-O1", "-fPIE"];
    let inputs = [t.obj("a.c", main, &flags), t.obj("b.c", "const char *tab[] = {\"hello\", \"world\"};\n", &flags)];
    expect_route(driver_relink(&t, &["-pie"], "out", "out", &inputs), "full");
    let mut bytes = std::fs::read(&inputs[1]).unwrap();
    let view = Elf64View::parse(&bytes).unwrap();
    let relocations = view
        .sections()
        .find(|&s| {
            s.section_type() == bald_elf_types::SHT_RELA && view.section_name(s).unwrap().starts_with(b".rela.data.rel")
        })
        .expect("no .rela.data.rel RELA section");
    // The addend of the second Elf64_Rela.
    let at = relocations.file_range(bytes.len()).unwrap().start + 24 + 16;
    bytes[at..at + 8].copy_from_slice(&0x4000_0000i64.to_le_bytes());
    std::fs::write(&inputs[1], &bytes).unwrap();
    for image in ["out", "fresh"] {
        let out = incremental_driver(&t, "cc", &["-pie"], "out", image).args(&inputs).output().unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && stderr.contains("merge fragment"), "{image}: {stderr}");
    }
}

/// A changed object's `.note.GNU-stack` of a type PROGBITS cannot join
/// is no stack marker: a GNU link makes the stack executable (an LLD one
/// refuses the clash), which the image, where the marker is not, cannot
/// tell. The relink lays the program out as a full link does.
#[test]
fn a_changed_objects_stack_marker_of_another_type_is_not_patched_in() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = "int value(int x);\nint main(int argc, char **argv) { (void)argv; return value(argc); }\n";
    let inputs = [t.pie("a.c", main), t.pie("b.c", "int value(int x) { return x - 1; }\n")];
    expect_route(driver_relink(&t, &["-pie"], "out", "out", &inputs), "full");
    let mut bytes = std::fs::read(&inputs[1]).unwrap();
    let view = Elf64View::parse(&bytes).unwrap();
    let index = view.sections().position(|s| view.section_name_eq(s, b".note.GNU-stack")).expect("a stack marker");
    let marker = view.section_table_offset() + 64 * index;
    // SHT_GNU_verneed, which no PROGBITS section can join.
    bytes[marker + 4..marker + 8].copy_from_slice(&bald_elf_types::SHT_GNU_VERNEED.to_le_bytes());
    std::fs::write(&inputs[1], &bytes).unwrap();
    let log = driver_relink(&t, &["-pie"], "out", "out", &inputs);
    driver_relink(&t, &["-pie"], "out", "fresh", &inputs);
    let stack = |image: &str| {
        let segments = bald_test_support_base::elf_tools::readelf_stdout(&["-lW"], &t.path(image));
        segments.lines().find(|l| l.contains("GNU_STACK")).map(|l| l.split_whitespace().nth(6).unwrap_or("").to_owned())
    };
    assert_eq!(stack("fresh").as_deref(), Some("RWE"));
    assert_eq!(stack("out"), stack("fresh"), "{log}");
}

/// An edit that drops a unit's last reference to a name an `--as-needed`
/// library alone provides drops that import and the library, as a full
/// link does, also where the unit's name carries rustc's session, which the
/// patch's records leave out.
#[test]
fn a_session_named_unit_that_stops_using_a_library_drops_it() {
    let Some(mut t) = TestDir::x86_64() else { return };
    for (name, body) in [("dA", "int dA_f(int x) { return x + 100; }\n"), ("dB", "int dB_f(int x) { return x + 1; }\n")]
    {
        t.write(&format!("{name}.c"), body);
        Command::new("cc")
            .args(["-fPIC", "-shared", "-o"])
            .arg(t.path(&format!("lib{name}.so")))
            .arg(t.path(&format!("{name}.c")))
            .checked_output();
    }
    let main = "#include <stdio.h>\nint u(int);\nint main(void) { printf(\"%d\\n\", u(1)); return 0; }\n";
    fn link(t: &TestDir, inputs: &[PathBuf], image: &str) -> String {
        let mut command = incremental_driver(t, "cc", &["-pie", "-Wl,--as-needed"], "out", image);
        checked_log(command.args(inputs).arg(format!("-L{}", t.path("").display())).args(["-ldA", "-ldB"]))
    }
    let both = "int dA_f(int), dB_f(int);\nint u(int x) { return dA_f(x) + dB_f(x) + 10; }\n";
    let inputs = rcgu_build(&mut t, "aaaaaaa", &[("m", main), ("u", both)]);
    expect_route(link(&t, &inputs, "out"), "full");
    let one = "int dA_f(int);\nint u(int x) { return dA_f(x) + 20; }\n";
    let inputs = rcgu_build(&mut t, "bbbbbbb", &[("m", main), ("u", one)]);
    let log = link(&t, &inputs, "out");
    link(&t, &inputs, "fresh");
    let needed = |image: &str| {
        let dynamic = bald_test_support_base::elf_tools::readelf_stdout(&["-dW"], &t.path(image));
        dynamic.lines().filter(|l| l.contains("NEEDED")).map(str::to_owned).collect::<Vec<_>>()
    };
    assert_eq!(needed("out"), needed("fresh"), "{log}");
    assert!(!needed("out").iter().any(|l| l.contains("libdB.so")), "{log}");
}

/// An input that comes from another directory from one link to the next is
/// one input renamed: what the cache records of it goes by its new name, or
/// a later link back to the old path would re-place it over a record of
/// code no longer there.
#[test]
fn an_input_that_moves_between_directories_relinks_as_a_fresh_link_would() {
    let Some(t) = TestDir::x86_64() else { return };
    std::fs::create_dir_all(t.path("a")).unwrap();
    std::fs::create_dir_all(t.path("b")).unwrap();
    let compile = |source: &str, path: &str| {
        t.write("src.c", source);
        Command::new("cc").args(["-c", "-o"]).arg(t.path(path)).arg(t.path("src.c")).checked_output();
    };
    compile("#include <stdio.h>\nint f(int);\nint main(void) { printf(\"%d\\n\", f(2)); return 0; }\n", "main.o");
    let f = |dir: &str, body: &str| compile(&format!("int f(int x) {{ {body} return x; }}\n"), &format!("{dir}/f.o"));
    let link = |dir: &str, image: &str| {
        let mut command = incremental_driver(&t, "cc", &[], "out", image);
        run_linked(command.arg(t.path("main.o")).arg(t.path(&format!("{dir}/f.o"))), &t.path(image))
    };
    f("a", "");
    link("a", "out");
    f("b", "x = x * 2 + 1;");
    link("b", "out");
    f("a", "x = x * 2 + 1; x = x * 3;");
    link("a", "out");
    let (output, log) = link("b", "out");
    assert_eq!(output, link("b", "fresh").0, "{log}");
}

/// GCC compiles into `/tmp/ccXXXXXX.o`: every link names every input anew.
/// The patch's record of an object follows it through links that change
/// another object, or none. One left under the old name, the object's next
/// edit was written over what the full link put there, which nothing runs
/// any more: the program kept the edit that was undone.
#[test]
fn inputs_named_anew_by_every_link_relink_as_a_fresh_link_would() {
    let Some(t) = TestDir::x86_64() else { return };
    let compile = |source: &str, path: &str| {
        t.write("src.c", source);
        Command::new("cc").args(["-c", "-o"]).arg(t.path(path)).arg(t.path("src.c")).checked_output();
    };
    let f = |name: &str, body: &str| compile(&format!("int {name}(int x) {{ {body} return x; }}\n"), name);
    let main = "#include <stdio.h>\nint f(int); int g(int); int h(int);\n\
        int main(void) { printf(\"%d %d %d\\n\", f(1), g(2), h(3)); return 0; }\n";
    compile(main, "main");
    let count = std::cell::Cell::new(0);
    // `f` and `g` are objects, `h` the member of an archive.
    let link = |image: &str| {
        count.set(count.get() + 1);
        let at = |name: &str| t.path(&format!("cc{:03}{name}", count.get()));
        for name in ["main", "f", "g"] {
            std::fs::copy(t.path(name), at(&format!("{name}.o"))).unwrap();
        }
        std::fs::copy(t.path("h"), t.path("h.o")).unwrap();
        Command::new("ar").arg("rcsD").arg(at("h.a")).arg(t.path("h.o")).checked_output();
        let mut command = incremental_driver(&t, "cc", &[], "out", image);
        run_linked(command.args(["main.o", "f.o", "g.o", "h.a"].map(at)), &t.path(image))
    };
    const GROWN: &str = "x = x * 2 + 1; x = x * 3; x = x * 5 + 2;";
    for edited in ["f", "h"] {
        for unrelated in [None, Some("g")] {
            for name in ["f", "g", "h"] {
                f(name, "");
            }
            let _ = std::fs::remove_file(t.path("out"));
            link("out");
            f(edited, GROWN);
            let grown = expect_route(link("out").1, "replace");
            if let Some(name) = unrelated {
                f(name, "x = x + 7;");
            }
            let (between, second) = link("out");
            assert_eq!(between, link("fresh").0, "{edited} {unrelated:?}\n{grown}{second}");
            f(edited, "");
            let (output, log) = link("out");
            assert_eq!(output, link("fresh").0, "{edited} {unrelated:?}\n{second}{log}");
        }
    }
}

/// A function identical code folding put at its twin's address keeps that
/// address in its unit's debug information when a patch re-places the
/// unit: it is not a dropped section.
#[test]
fn a_re_placed_unit_describes_its_folded_function_at_its_twin() {
    let Some(t) = TestDir::x86_64() else { return };
    let big =
        |name: &str| format!("int {name}(int x) {{ volatile int r = x; r = r * 3 + 1; r = r * 5 + 2; return r; }}\n");
    let unit = |unit: &str, source: &str| {
        t.write(&format!("{unit}.c"), source);
        let object = t.path(&format!("prog-0123456789abcdef.{unit}.rcgu.o"));
        let mut command = Command::new("cc");
        command.args(FLAGS).args(["-g", "-c", "-o"]).arg(&object).arg(t.path(&format!("{unit}.c")));
        command.checked_output();
        object
    };
    let main = "#include <stdio.h>\nint a_f(int), c_f(int);\nint main(void) { printf(\"%d %d\\n\", a_f(1), c_f(2)); return 0; }\n";
    let inputs = [
        unit("m", main),
        unit("a", &(big("a_big") + "int a_f(int x) { return a_big(x) + 5; }\n")),
        unit("c", &(big("c_big") + "int c_f(int x) { return c_big(x) + 2; }\n")),
    ];
    let link = |image: &str| driver_relink(&t, &["-pie", "-Wl,--icf=all"], "out", image, &inputs);
    link("out");
    unit("a", &(big("a_big") + "int a_f(int x) { return a_big(x) + 6; }\n"));
    let log = expect_route(link("out"), "replace");
    link("fresh");
    // The address of each description of `a_big` that has one.
    let described = |image: &str| {
        let info = bald_test_support_base::elf_tools::readelf_stdout(&["-wi"], &t.path(image));
        let lines: Vec<&str> = info.lines().collect();
        let starts = lines.iter().enumerate().filter(|(_, l)| l.contains("DW_AT_name") && l.ends_with(": a_big"));
        let low = starts.filter_map(|(i, _)| {
            lines[i..].iter().take_while(|l| !l.contains("Abbrev Number")).find(|l| l.contains("DW_AT_low_pc"))
        });
        low.map(|l| l.rsplit(':').next().unwrap().trim().to_owned()).collect::<Vec<_>>()
    };
    assert_eq!(described("out"), described("fresh"), "{log}");
}

/// An object a patch re-placed with its own copy of an inline function the
/// image keeps another object's copy of holds that copy spare. When the
/// other object stops defining the function, the spare copy is what a link
/// has: the function is still named, and the program runs as a fresh link.
#[test]
fn an_inline_function_whose_kept_copy_goes_stays_for_its_spare_copy() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host() && available("g++"));
    let t = TestDir::new();
    let compile = |name: &str, source: &str| {
        t.write(&format!("{name}.cpp"), source);
        let mut command = Command::new("g++");
        command.args(["-c", "-o"]).arg(t.path(&format!("{name}.o"))).arg(t.path(&format!("{name}.cpp")));
        command.checked_output();
    };
    let uses = |name: &str| compile(name, &format!("inline int f() {{ return 10; }} int {name}() {{ return f(); }}\n"));
    let plain = |name: &str, value: i32| compile(name, &format!("int {name}() {{ return {value}; }}\n"));
    let link = |image: &str| {
        let mut command = incremental_driver(&t, "c++", &[], "out", image);
        run_linked(command.args(["m.o", "ua.o", "ub.o"].map(|o| t.path(o))), &t.path(image))
    };
    compile(
        "m",
        "#include <cstdio>\nint ua(); int ub();\nint main() { int a = ua(); std::printf(\"%d %d\\n\", a, ub()); }\n",
    );
    plain("ua", 7);
    uses("ub");
    link("out");
    uses("ua");
    link("out");
    plain("ub", 8);
    let (output, log) = link("out");
    assert_eq!(output, "10 8\n", "{log}");
}

/// rustc renames a dependency's codegen unit when its items move: the
/// rlib's member is another. After a patch placed the binary's unit from a
/// later session, the full link's tables say nothing of what that unit
/// uses: the patch's record does, and the renamed member is placed for it.
#[test]
fn a_renamed_rlib_member_after_a_patch_still_serves_the_binary() {
    let Some(mut t) = TestDir::x86_64() else { return };
    std::fs::create_dir_all(t.path("dep")).unwrap();
    let rlib = t.path("libdep-21022ada7620830a.rlib");
    let dep = |t: &TestDir, unit: &str, source: &str| {
        let member = t.path(&format!("dep/dep-21022ada7620830a.{unit}.1k1xlcs.rcgu.o"));
        t.write("dep/dep.c", source);
        let mut compile = Command::new("cc");
        compile.args(FLAGS).args(["-c", "-o"]).arg(&member).arg(t.path("dep/dep.c"));
        compile.checked_output();
        t.write("dep/lib.rmeta", b"rust metadata");
        let _ = std::fs::remove_file(&rlib);
        let mut ar = Command::new("ar");
        ar.arg("rcs").arg(&rlib).arg(t.path("dep/lib.rmeta")).arg(&member);
        ar.checked_output();
        std::fs::remove_file(member).unwrap();
    };
    fn link(t: &TestDir, inputs: &[PathBuf], rlib: &Path, image: &str) -> (String, String) {
        let mut command = incremental_driver(t, "cc", &["-pie"], "out", image);
        run_linked(command.args(inputs).arg(rlib), &t.path(image))
    }
    // One unit, as rustc makes of a crate with one codegen unit: the edit
    // re-places the unit that uses the dependency.
    let main = |extra: &str| {
        format!(
            "#include <stdio.h>\nint report(void); int get(int);\n\
             __attribute__((noinline)) int f4(int x) {{ return x * 32 + 50{extra}; }}\n\
             int main(void) {{ printf(\"%d %d\\n\", report(), f4(2)); return 0; }}\n"
        )
    };
    let library = |extra: &str| {
        format!(
            "int get(int x) {{ return x * 5 + 1; }}\n__attribute__((noinline)) int f3(int x) {{ return x * 63 + 49; }}\n\
             int f1(int x) {{ return x * 56 + 46{extra}; }}\nint report(void) {{ return f1(1) * 31 + f3(1); }}\n"
        )
    };
    dep(&t, "24p2y6weh7g6el3jrhb3skbre", &library(""));
    let inputs = rcgu_build(&mut t, "aaaaaaa", &[("m", &main(""))]);
    link(&t, &inputs, &rlib, "out");
    // The binary alone changes, and rustc names its unit anew: a patch
    // places it, with no entry in the full link's tables.
    let inputs = rcgu_build(&mut t, "bbbbbbb", &[("n", &main(" + get(x)"))]);
    link(&t, &inputs, &rlib, "out");
    // The dependency's unit is renamed.
    dep(&t, "dgobza48uyv8zhxd4tq1pbww3", &library(" + 56"));
    let (output, log) = link(&t, &inputs, &rlib, "out");
    assert_eq!(output, link(&t, &inputs, &rlib, "fresh").0, "{log}");
}

/// An archive member the image has, whose other function the full link
/// collected, comes to have that function used: the patch adds its section
/// to the member, and the C library function it calls, which the image never
/// imported, is imported as a full link imports it. (rustc's std member
/// whose `read_dir` a test starts to use, needing `readdir64`.)
#[test]
fn a_collected_function_coming_into_use_imports_what_it_calls() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let helper = t.pie(
        "h.c",
        "#include <pwd.h>\n#include <stddef.h>\nint used(int x) { return x + 1; }\n\
         int lookup(int x) { return getpwnam(\"root\") != NULL ? x * 2 : x; }\n",
    );
    let archive = pack_archive(&t, "libhelp.a", &[helper], "pack helper");
    let lib = |call: &str| {
        format!(
            "int {call}(int); int value(int x) {{ return {call}(x); }} const char *greet(void) {{ return \"hi\"; }}"
        )
    };
    let main = t.pie("main.c", MAIN);
    let inputs = initial_link([main, t.pie("lib.c", &lib("used")), archive], &t);
    t.pie("lib.c", &lib("lookup"));
    relink_without(&t, &inputs, "replace", "needs a new strong definition");
}

fn write_refusals(t: &TestDir, words: &[u32]) {
    let record: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
    t.write("cache.elf-refused", record);
}

fn read_refusals(t: &TestDir) -> Vec<u32> {
    let record = std::fs::read(t.path("cache.elf-refused")).unwrap();
    record.chunks(4).map(|word| u32::from_le_bytes(word.try_into().unwrap())).collect()
}

/// An ordinary refusal still makes a growing edit wait. After a quick
/// budget refusal the same short pause checks the next edit's own size.
#[test]
fn a_small_edit_is_tried_during_a_pause_for_large_edits() {
    let Some((mut t, main)) = replacement_main() else { return };
    let lib = |more| growing_library("", more, "hi");
    let inputs = [main, t.pie("lib.c", &lib(0))];
    expect_route(spaced_relink(&t, &inputs), "full");
    write_refusals(&t, &[3, 4, 1000, 0, 0, 0]);
    t.pie("lib.c", &lib(1));
    let log = spaced_relink(&t, &inputs);
    assert!(log.contains("attempts were refused: 3 more links"), "{log}");
    assert_runs_like_fresh(&t, &inputs, &log, "full");

    write_refusals(&t, &[3, (1 << 31) | 4, 1000, 0, 0, 0]);
    t.pie("lib.c", &lib(2));
    let log = spaced_relink(&t, &inputs);
    assert_runs_like_fresh(&t, &inputs, &log, "replace");
    assert_eq!(read_refusals(&t)[..2], [0, 0]);
}

/// Links spaced after refused patches are not laid out again, but a quiet
/// edit (one that changes bytes, not sizes or names) is still written where
/// it is: it costs a fraction of the link, and it says nothing of the next
/// re-placement, so the record of refusals stays as it was.
#[test]
fn a_quiet_edit_is_patched_while_re_placements_wait() {
    let Some((mut t, main)) = replacement_main() else { return };
    // `more` functions, and the word `greet` returns.
    let lib = |more, word: &str| growing_library("", more, word);
    let inputs = [main, t.pie("lib.c", &lib(0, "hi"))];
    let relink = |t: &TestDir| spaced_relink(t, &inputs);
    expect_route(relink(&t), "full");
    // Laid out again once: later edits are the re-placing patch's.
    t.pie("lib.c", &lib(1, "hi"));
    let log = relink(&t);
    assert_runs_like_fresh(&t, &inputs, &log, "replace");
    // Three refusals, four links not to lay out again.
    write_refusals(&t, &[3, 4, 1, 0, 0, 0]);
    t.pie("lib.c", &lib(1, "ho"));
    let log = relink(&t);
    assert!(!log.contains("replace-scan"), "{log}");
    assert_runs_like_fresh(&t, &inputs, &log, "replace");
    let after = read_refusals(&t);
    assert_eq!(after[..3], [3, 3, 1], "the quiet patch counts as a link waited, nothing more");
    // An edit that grows the code waits.
    t.pie("lib.c", &lib(2, "ho"));
    let log = relink(&t);
    assert!(log.contains("attempts were refused: 2 more links"), "{log}");
    assert_runs_like_fresh(&t, &inputs, &log, "full");
}

/// While re-placements wait, in an image no re-placing patch laid out, a
/// rebuild that changed nothing is still a null link: as Cargo rewrites a
/// library whose code a test-only edit left as it was, renaming its units
/// for the new session, in more bytes than the patch in place reads. An
/// edit then still waits, and the record of refusals counts only the links
/// waited.
#[test]
fn an_unchanged_rebuild_is_a_null_link_while_re_placements_wait() {
    let Some((mut t, main)) = replacement_main() else { return };
    rlib_metadata(&mut t);
    let archive = t.path("libcrate.rlib");
    // More than the patch in place hashes: only the re-placing patch's
    // proof reads it.
    let big = "char big[65 << 20] = {1}; int big_first(void) { return big[0]; }\n";
    let lib = |more| growing_library(big, more, "hi");
    // A session's build of the library: its one unit, named for it.
    let build = |t: &mut TestDir, more: i32, session: &str| {
        t.pie("unit.c", &lib(more));
        let directory = t.path(session);
        std::fs::create_dir_all(&directory).unwrap();
        let member = directory.join(format!("crate-0123456789abcdef.unit.{session}.rcgu.o"));
        std::fs::copy(t.path("unit.o"), &member).unwrap();
        repack_rlib(t, &archive, [member], "pack");
    };
    build(&mut t, 0, "aaaaaaa");
    let inputs = [main, archive.clone()];
    let relink = |t: &TestDir| spaced_relink(t, &inputs);
    expect_route(relink(&t), "full");
    // Three refusals, four links not to lay out again.
    write_refusals(&t, &[3, 4, 1, 0, 0, 0]);
    // Rebuilt as it was, by another session.
    build(&mut t, 0, "bbbbbbb");
    let log = relink(&t);
    assert!(log.contains("replace-prove"), "{log}");
    assert_runs_like_fresh(&t, &inputs, &log, "null");
    let after = read_refusals(&t);
    assert_eq!(after[..3], [3, 3, 1], "the null link counts as a link waited, nothing more");
    // An edit still waits.
    build(&mut t, 1, "ccccccc");
    let log = relink(&t);
    assert!(log.contains("attempts were refused: 2 more links"), "{log}");
    assert!(!log.contains("replace-scan"), "{log}");
    assert_runs_like_fresh(&t, &inputs, &log, "full");
}

/// A hidden function of an archive member the image has, which the full
/// link collected, comes to be used by an edited object, and a shared
/// library defines the same name: a full link binds the use to the member's
/// definition, and the patch adds that section and binds to it too,
/// importing nothing. (rustc's compiler-builtins: a test that starts
/// dividing 128-bit integers calls the hidden `__divti3`, which libgcc_s
/// also exports.)
#[test]
fn a_hidden_definition_a_library_shares_a_name_with_is_bound_not_imported() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let helper = t.pie(
        "h.c",
        "__attribute__((visibility(\"hidden\"))) int getpid(void) { return 77; }\n\
         int used(int x) { return x + 1; }\n",
    );
    let archive = pack_archive(&t, "libhelp.a", &[helper], "pack helper");
    let lib = |body: &str| {
        format!(
            "int used(int); int getpid(void); int value(int x) {{ return {body}; }} const char *greet(void) {{ return \"hi\"; }}"
        )
    };
    let main = t.pie("main.c", MAIN);
    let inputs = initial_link([main, t.pie("lib.c", &lib("used(x)")), archive], &t);
    t.pie("lib.c", &lib("used(x) + getpid()"));
    relink_without(&t, &inputs, "replace", "which the image imports");
}

/// An edit that newly uses a library function from code the link keeps,
/// and others only from code it collects: the plan that imports them all
/// is asked again without those nothing kept uses, and the imports left are
/// numbered as a full link numbers them.
#[test]
fn imports_only_collected_code_uses_are_settled_without_planning_again() {
    let Some((mut t, main)) = replacement_main() else { return };
    let lib = |extra: &str, body: &str| {
        format!(
            "#include <pwd.h>\n#include <unistd.h>\n#include <stddef.h>\n{extra}\n\
             int value(int x) {{ return {body}; }} const char *greet(void) {{ return \"hi\"; }}"
        )
    };
    let inputs = initial_link([main, t.pie("lib.c", &lib("", "x * 5"))], &t);
    let collected = "int unused_lookup(void) { endpwent(); return getpwnam(\"root\") != NULL; }";
    relink_edit(&mut t, &inputs, "lib.c", &lib(collected, "x * 5 + (getpagesize() > 0)"), "replace");
    let dynsym = |image: &str| {
        let out = Command::new("readelf").args(["--dyn-syms", "-W"]).arg(t.path(image)).output().unwrap();
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let syms = dynsym("out");
    assert!(syms.contains("getpagesize") && !syms.contains("getpwnam") && !syms.contains("endpwent"), "{syms}");
}

/// An object a patch laid out again refers to a name only from a section
/// the link collected; a later edit of another object newly defines that
/// name. The reference binds nothing a full link keeps, so the patch is
/// made: the records of the re-placed object's sections tell which are
/// laid out, as an unchanged object's tell which the image has.
#[test]
fn a_new_definition_only_collected_code_of_a_re_placed_object_names_is_patched() {
    let Some((mut t, main)) = replacement_main() else { return };
    let value = |more: &str| {
        format!(
            "extern int newfn(void) __attribute__((weak));\n\
             int dead_user(void) {{ return newfn ? newfn() : 0; }}\n\
             int value(int x) {{ {more} return x * 5; }}\n"
        )
    };
    let greet = |body: &str| format!("{body}\nconst char *greet(void) {{ return \"hi\"; }}\n");
    t.pie("value.c", &value(""));
    t.pie("greet.c", &greet(""));
    let inputs = initial_link([main, t.path("value.o"), t.path("greet.o")], &t);
    // value.o grows: laid out again by a patch.
    relink_edit(&mut t, &inputs, "value.c", &value("volatile int pad = x; x += pad - x;"), "replace");
    // greet.o newly defines the name only value.o's collected code names.
    t.pie("greet.c", &greet("int newfn(void) { return 3; }"));
    relink_without(&t, &inputs, "replace", "was unresolved in unchanged code");
}

/// A thread-local block's zero-filled tail (`.tbss`) takes no addresses:
/// the data after it shares them. An edited object's data there keeps its
/// place, so what reads it is not laid out again. (Firedancer's 700 KB of
/// `.tbss` reached into `.data`, and every edit of a tile moved the tile's
/// descriptor and so the whole tile table.)
#[test]
fn data_that_shares_tbss_addresses_keeps_its_place() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.pie(
        "main.c",
        "#include <stdio.h>\nextern int table[4]; int value(int x);\n\
         int main(void) { printf(\"%d %d\\n\", table[2], value(3)); return 0; }\n",
    );
    let lib = |k: i32| {
        format!(
            "__thread char block[1 << 20]; int table[4] = {{1, 2, 3, 4}};\n\
             int value(int x) {{ block[x] = (char)x; return x * {k} + block[x] + table[0]; }}\n"
        )
    };
    let inputs = [main, t.pie("lib.c", &lib(5))];
    let table = |t: &TestDir| {
        let symbols = bald_test_support_base::elf_tools::readelf_stdout(&["--syms", "-W"], &t.path("out"));
        symbols
            .lines()
            .find(|line| line.ends_with(" table"))
            .map(|line| line.split_whitespace().nth(1).unwrap().to_owned())
    };
    expect_route(link(&t, &inputs, false).1, "full");
    let before = table(&t).expect("table");
    // The layout says the table shares the block's addresses.
    let (start, size) = {
        let header = bald_test_support_base::elf_tools::readelf_stdout(&["-lW"], &t.path("out"));
        let tls = header.lines().find(|line| line.trim_start().starts_with("TLS")).expect("TLS").to_owned();
        let fields: Vec<&str> = tls.split_whitespace().collect();
        (
            u64::from_str_radix(fields[2].trim_start_matches("0x"), 16).unwrap(),
            u64::from_str_radix(fields[5].trim_start_matches("0x"), 16).unwrap(),
        )
    };
    let at = u64::from_str_radix(&before, 16).unwrap();
    assert!(start < at && at < start + size, "table at {at:#x} is not among .tbss's {start:#x}+{size:#x}");
    for k in [6, 7] {
        let log = relink_edit(&mut t, &inputs, "lib.c", &lib(k), "replace");
        assert_eq!(table(&t).as_deref(), Some(before.as_str()), "the table moved: {log}");
    }
}

/// An edited object's zero-filled data that no global names (static
/// arrays) goes where it was, which the loader zeroes: it takes no new room.
/// Firedancer's test_inflation_rewards.o has 34 MB of it, more than a patch
/// segment has, and every edit of its code was linked in full.
#[test]
fn static_zero_filled_data_keeps_its_place() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.pie(
        "main.c",
        "#include <stdio.h>\nint value(int x);\nint main(void) { printf(\"%d\\n\", value(3)); return 0; }\n",
    );
    let lib = |k: i32| {
        format!(
            "static char big[48 << 20];\n\
             int value(int x) {{ big[x << 20] = (char)x; return x * {k} + big[x << 20]; }}\n"
        )
    };
    let inputs = [main, t.pie("lib.c", &lib(5))];
    let big = |t: &TestDir| {
        let symbols = bald_test_support_base::elf_tools::readelf_stdout(&["--syms", "-W"], &t.path("out"));
        symbols
            .lines()
            .find(|line| line.ends_with(" big"))
            .map(|line| line.split_whitespace().nth(1).unwrap().to_owned())
    };
    expect_route(link(&t, &inputs, false).1, "full");
    let before = big(&t).expect("big");
    for k in [6, 7, 8] {
        let log = relink_edit(&mut t, &inputs, "lib.c", &lib(k), "replace");
        assert_eq!(stdout(&t.path("out"), &[]), format!("{}\n", 3 * k + 3));
        assert_eq!(big(&t).as_deref(), Some(before.as_str()), "the array moved: {log}");
    }
}

/// An object between `--start-lib` and `--end-lib` is loaded only when a
/// name it defines is asked for. An edit that stops asking for one of a
/// lazily loaded logger's names is still patched while another loaded
/// object asks for it: a full link loads the logger all the same. Once the
/// edit drops the last request, the patch is refused, and the link in full
/// leaves the logger out.
#[test]
fn a_dropped_request_another_loaded_object_still_makes_is_patched() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.pie(
        "main.c",
        "#include <stdio.h>\nint value(int x); int other(int x);\n\
         int main(void) { printf(\"%d %d\\n\", value(3), other(3)); return 0; }\n",
    );
    t.pie("logger.c", "int logged; void note(int x) { logged += x; }\n");
    let lib = |calls: bool, k: i32| {
        let call = if calls { "note(x);" } else { "" };
        format!("void note(int x);\nint value(int x) {{ {call} return x * {k}; }}\n")
    };
    let other = |calls: bool| {
        let call = if calls { "note(x);" } else { "" };
        format!("void note(int x);\nint other(int x) {{ {call} return x + 1; }}\n")
    };
    t.pie("lib.c", &lib(true, 5));
    t.pie("other.c", &other(true));
    let inputs = initial_link(
        [
            main,
            "-Wl,--start-lib".into(),
            t.path("lib.o"),
            t.path("other.o"),
            t.path("logger.o"),
            "-Wl,--end-lib".into(),
        ],
        &t,
    );
    relink_edit(&mut t, &inputs, "lib.c", &lib(false, 6), "replace");
    // Now no loaded object asks for the logger.
    t.pie("other.c", &other(false));
    relink_reporting(&t, &inputs, "full", "no longer asks for a name that may have had an input loaded");
}

/// A COMDAT group's kept copy is the first input's that defines it. An edit
/// that gives an earlier object a copy of a group a later, unchanged object
/// holds moves the kept copy to the edited object, as a full link of the
/// same inputs keeps it: every caller then runs the edited object's copy.
#[test]
fn a_comdat_copy_an_earlier_object_comes_to_hold_is_the_one_kept() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = "#include <stdio.h>\nint fa(int);\nint fb(int);\n\
                int main(void) { printf(\"%d %d\\n\", fa(1), fb(1)); return 0; }\n";
    let later = "inline int shared(int x) { return x + 1; }\nextern \"C\" int fb(int x) { return shared(x) * 10; }\n";
    let inputs = vec![
        t.pie("main.c", main),
        compile_cxx(&t, "a.cc", "extern \"C\" int fa(int x) { return x; }\n"),
        compile_cxx(&t, "b.cc", later),
    ];
    link(&t, &inputs, false);
    compile_cxx(
        &t,
        "a.cc",
        "inline int shared(int x) { return x + 2; }\nextern \"C\" int fa(int x) { return shared(x); }\n",
    );
    relink_and_compare(&t, &inputs, "replace");
}

/// As above, for an inline variable, whose copies GCC gives STB_GNU_UNIQUE
/// rather than weak binding: the edited object's copy is still kept.
#[test]
fn a_unique_inline_variable_an_earlier_object_comes_to_hold_is_the_one_kept() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = "#include <stdio.h>\nlong fa(long);\nlong fb(long);\n\
                int main(void) { printf(\"%ld %ld\\n\", fa(1), fb(1)); return 0; }\n";
    let later = "inline long shared = 100;\nextern \"C\" long fb(long x) { return shared + x; }\n";
    let inputs = vec![
        t.pie("main.c", main),
        compile_cxx(&t, "a.cc", "extern \"C\" long fa(long x) { return x; }\n"),
        compile_cxx(&t, "b.cc", later),
    ];
    link(&t, &inputs, false);
    compile_cxx(&t, "a.cc", "inline long shared = 7;\nextern \"C\" long fa(long x) { return shared + x; }\n");
    relink_and_compare(&t, &inputs, "replace");
}

/// A `DW.ref.*` group is a pointer to what its name names, alike in every
/// copy: when the object that held the kept one stops throwing, a changed
/// object's copy serves as well as an earlier unchanged one, and the relink
/// is re-placed.
#[test]
fn a_personality_pointer_its_owner_drops_moves_to_a_changed_copy() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let compile = |t: &TestDir, name: &str, source: &str| {
        let src = t.path(name);
        std::fs::write(&src, source).unwrap();
        let object = src.with_extension("o");
        let mut command = Command::new("c++");
        command.args(FLAGS).args(["-fexceptions", "-c", "-o"]);
        output_ok(command.arg(&object).arg(&src), "compile C++");
        object
    };
    let catcher = |name: &str, add: i32| {
        format!(
            "extern \"C\" void thrower(long);\n\
             extern \"C\" long {name}(long x) {{ try {{ thrower(x); }} catch (...) {{ return x + {add}; }} return 0; }}\n"
        )
    };
    let main = "#include <stdio.h>\nlong fa(long);\nlong fb(long);\nlong fc(long);\n\
                int main(void) { printf(\"%ld %ld %ld\\n\", fa(1), fb(1), fc(1)); return 0; }\n";
    let inputs = vec![
        t.pie("main.c", main),
        compile(&t, "a.cc", &catcher("fa", 1)),
        compile(&t, "b.cc", &catcher("fb", 2)),
        compile(&t, "c.cc", &catcher("fc", 3)),
        compile(&t, "thrower.cc", "extern \"C\" void thrower(long x) { if (x > 0) throw x; }\n"),
        PathBuf::from("-lstdc++"),
    ];
    expect_route(link(&t, &inputs, false).1, "full");
    compile(&t, "a.cc", "extern \"C\" long fa(long x) { return x + 1000; }\n");
    compile(&t, "c.cc", &catcher("fc", 4));
    relink_and_compare(&t, &inputs, "replace");
}

/// The object that held a group's kept copy drops it while a later changed
/// object still has one: the first copy left takes its place, here an
/// unchanged object's, which the image lacked.
#[test]
fn a_comdat_copy_its_owner_drops_goes_to_the_first_copy_left() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = "#include <stdio.h>\nlong fa(long);\nlong fb(long);\nlong fc(long);\n\
                int main(void) { printf(\"%ld %ld %ld\\n\", fa(1), fb(1), fc(1)); return 0; }\n";
    let copy = |value: i32, name: &str, add: i32| {
        format!("inline long shared = {value};\nextern \"C\" long {name}(long x) {{ return shared + x + {add}; }}\n")
    };
    let inputs = vec![
        t.pie("main.c", main),
        compile_cxx(&t, "a.cc", &copy(7, "fa", 0)),
        compile_cxx(&t, "b.cc", &copy(100, "fb", 0)),
        compile_cxx(&t, "c.cc", &copy(50, "fc", 0)),
    ];
    link(&t, &inputs, false);
    compile_cxx(&t, "a.cc", "extern \"C\" long fa(long x) { return x; }\n");
    compile_cxx(&t, "c.cc", &copy(50, "fc", 1));
    relink_and_compare(&t, &inputs, "replace");
}

/// LLD marks the image GNU's when any input has a unique or IFUNC symbol,
/// kept or not: an edit that gives an object its first inline variable
/// marks an image that had none.
#[test]
fn an_lld_image_an_edit_gives_its_first_unique_symbol_is_marked_gnu() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = "#include <stdio.h>\nlong fa(long);\nint main(void) { printf(\"%ld\\n\", fa(1)); return 0; }\n";
    let inputs = vec![t.pie("main.c", main), compile_cxx(&t, "a.cc", "extern \"C\" long fa(long x) { return x; }\n")];
    personality_link(&t, "lld", &[], &inputs, false);
    compile_cxx(&t, "a.cc", "inline long shared = 7;\nextern \"C\" long fa(long x) { return shared + x; }\n");
    let (output, log) = personality_link(&t, "lld", &[], &inputs, false);
    assert_eq!(route(&log), "replace", "{log}");
    let (fresh, _) = personality_link(&t, "lld", &[], &inputs, true);
    assert_eq!(output, fresh);
    let osabi = |image: &str| std::fs::read(t.path(image)).unwrap()[7];
    assert_eq!(osabi("fresh"), 3, "the fresh link marks the image GNU's");
    assert_eq!(osabi("out"), osabi("fresh"));
}

/// As above, with the later copy in an archive member, which has no place
/// on the command line: the full link's order, as the cache records it,
/// still puts the edited object first.
#[test]
fn a_comdat_copy_an_earlier_object_takes_from_an_archive_member_is_the_one_kept() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = "#include <stdio.h>\nint fa(int);\nint fb(int);\n\
                int main(void) { printf(\"%d %d\\n\", fa(1), fb(1)); return 0; }\n";
    let later = "inline int shared(int x) { return x + 1; }\nextern \"C\" int fb(int x) { return shared(x) * 10; }\n";
    let member = compile_cxx(&t, "b.cc", later);
    let archive = pack_archive(&t, "libb.a", &[member], "pack");
    let inputs =
        vec![t.pie("main.c", main), compile_cxx(&t, "a.cc", "extern \"C\" int fa(int x) { return x; }\n"), archive];
    link(&t, &inputs, false);
    compile_cxx(
        &t,
        "a.cc",
        "inline int shared(int x) { return x + 2; }\nextern \"C\" int fa(int x) { return shared(x); }\n",
    );
    relink_and_compare(&t, &inputs, "replace");
}

/// As above, where only the later copy has an entry in a table: it goes with
/// the rest of the group. A patch retired the function and left the entry, so
/// an initializer ran what replaced it.
#[test]
fn a_comdat_copy_taken_from_one_with_a_table_entry_takes_the_entry_along() {
    let main = "#include <stdio.h>\nint fa(void);\nint fb(void);\nint inits;\n\
                extern void (*__start_table[])(void), (*__stop_table[])(void);\n\
                __attribute__((section(\"table\"), used)) static void (*own)(void);\n\
                int main(void) { printf(\"%d %d %d %d\\n\", fa(), fb(), inits, (int)(__stop_table - __start_table)); return 0; }\n";
    let group = |section: &str, flags: &str, kind: &str, body: &str| {
        format!("__asm__(\".pushsection {section},\\\"{flags}G\\\",@{kind},shared,comdat\\n{body}\\n.popsection\");\n")
    };
    let code = |name: &str, body: &str| {
        let function = format!("{name}: .cfi_startproc\\n{body}\\nret\\n.cfi_endproc\\n.size {name},.-{name}");
        group(&format!(".text.{name}"), "ax", "progbits", &format!(".type {name},@function\\n{function}"))
    };
    let shared = format!("__asm__(\".weak shared\");\n{}", code("shared", "movl $1,%eax"));
    let caller = |name: &str| format!("int shared(void);\nint {name}(void) {{ return shared(); }}\n");
    for (section, kind) in [("table", "progbits"), (".init_array", "init_array")] {
        let Some(mut t) = TestDir::x86_64() else { return };
        let entry = group(section, "aw", kind, ".quad start");
        let inputs = vec![
            PathBuf::from("-Wl,--no-gc-sections"),
            t.pie("main.c", main),
            t.pie("a.c", "int fa(void) { return 2; }\n"),
            t.pie("b.c", &format!("{}{shared}{}{entry}", caller("fb"), code("start", "incl inits(%rip)"))),
        ];
        link(&t, &inputs, false);
        t.pie("a.c", &format!("{}{shared}", caller("fa")));
        let (_, log) = link(&t, &inputs, false);
        assert_runs_like_fresh(&t, &inputs, &log, if section == "table" { "full" } else { "replace" });
        let refused = log.contains("a removed contribution belongs to an ordered output section, table");
        assert_eq!(refused, section == "table", "{log}");
    }
}

/// Objects an edit gives copies of a group no object had keep the first
/// one's, in the link's order: an archive member's is a later one than
/// the eager object's before it, whatever order the patch reads them in
/// (by name, the member's comes first).
#[test]
fn a_new_comdat_group_of_several_changed_objects_keeps_the_first_copy() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = "#include <stdio.h>\nint fa(int);\nint fb(int);\n\
                int main(void) { printf(\"%d %d\\n\", fa(1), fb(1)); return 0; }\n";
    let unit = |name: &str, add: i32, inline: bool| {
        let shared = format!("inline int shared(int x) {{ return x + {add}; }}\n");
        let body = if inline { "shared(x)" } else { "x" };
        format!("{}extern \"C\" int {name}(int x) {{ return {body} * {add}; }}\n", if inline { &shared } else { "" })
    };
    let member = compile_cxx(&t, "b.cc", &unit("fb", 3, false));
    let archive = pack_archive(&t, "libb.a", &[member], "pack");
    let inputs = vec![t.pie("main.c", main), compile_cxx(&t, "z.cc", &unit("fa", 2, false)), archive.clone()];
    link(&t, &inputs, false);
    compile_cxx(&t, "z.cc", &unit("fa", 2, true));
    let member = compile_cxx(&t, "b.cc", &unit("fb", 3, true));
    std::fs::remove_file(&archive).unwrap();
    pack_archive(&t, "libb.a", &[member], "repack");
    relink_and_compare(&t, &inputs, "replace");
}

/// The relinked image runs to a clean exit: a function the link left out
/// while code still calls it traps where that code calls it.
#[track_caller]
fn assert_clean_replacement(t: &TestDir, inputs: &[PathBuf]) {
    let (image, log) = link(t, inputs, false);
    assert_eq!(route(&log), "replace", "{log}");
    let out = Command::new(&image).output().unwrap();
    assert!(out.status.success(), "{} exits with {}: {log}", image.display(), out.status);
    assert_runs_like_fresh(t, inputs, &log, "replace");
}

/// Of several weak definitions of a name, a link keeps the first input's.
/// An edit that takes the weak copy from the object whose copy was kept
/// and gives a later object one leaves the kept copy to the unchanged
/// object between them, as a full link of the same inputs keeps it.
#[test]
fn a_weak_definition_moved_to_a_later_object_loses_to_an_earlier_unchanged_one() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = "#include <stdio.h>\nint f(void);\nint main(void) { printf(\"f=%d\\n\", f()); return 0; }\n";
    let inputs = vec![
        t.pie("main.c", main),
        t.pie("m0.c", "__attribute__((weak)) int f(void) { return 0; }\nint g0(void) { return 10; }\n"),
        t.pie("m1.c", "__attribute__((weak)) int f(void) { return 1; }\n"),
        t.pie("m3.c", "int g3(void) { return 30; }\n"),
    ];
    link(&t, &inputs, false);
    t.pie("m0.c", "int g0(void) { return 10; }\n");
    t.pie("m3.c", "int g3(void) { return 30; }\n__attribute__((weak)) int f(void) { return 3; }\n");
    relink_and_compare(&t, &inputs, "replace");
}

/// A weak definition that loses to another object's strong one is not
/// the one a reference reaches. With `--gc-sections`, an edit that makes
/// the object holding the losing copy refer to the name sends that
/// reference to the strong definition, as a full link does.
#[test]
fn a_new_reference_from_the_object_of_a_losing_weak_copy_reaches_the_strong_one() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = "#include <stdio.h>\nextern int (*P[])(void) __attribute__((weak));\nint g(void);\n\
                int main(void) { printf(\"g=%d P=%d\\n\", g(), P ? P[0]() : -1); return 0; }\n";
    let m1 = |g: i32, entry: &str| {
        format!(
            "__attribute__((weak)) int f(void) {{ return 1; }}\nint g(void) {{ return {g}; }}\n\
             int (*P[])(void) = {{ {entry} }};\n"
        )
    };
    let inputs = vec![t.pie("main.c", main), t.pie("m1.c", &m1(5, "g")), t.pie("m2.c", "int f(void) { return 2; }\n")];
    link(&t, &inputs, false);
    relink_edit(&mut t, &inputs, "m1.c", &m1(6, "f"), "replace");
}

/// With `--gc-sections`, a function is kept while any kept function calls
/// it, the kept copy of an inline (COMDAT) function included. An edit that
/// drops the last other call leaves the function in, as a full link does.
#[test]
fn a_function_a_kept_comdat_copy_still_calls_stays_after_another_call_goes() {
    let Some(t) = TestDir::x86_64() else { return };
    let header = "unsigned f2(unsigned);\ninline unsigned f0(unsigned x) { return f2(x) + 1; }\n";
    let main = |calls_f2: bool| {
        let (format, f2) = if calls_f2 { (" f2=%u", ", f2(3)") } else { ("", "") };
        format!("#include <cstdio>\n{header}int main() {{ printf(\"f0=%u{format}\\n\", f0(3){f2}); return 0; }}\n")
    };
    let inputs = vec![
        compile_cxx(&t, "m0.cc", &format!("{header}unsigned use0(unsigned x) {{ return f0(x) * 2; }}\n")),
        compile_cxx(&t, "main.cc", &main(true)),
        compile_cxx(&t, "m1.cc", "unsigned f2(unsigned x) { return x * 3 + 7; }\n"),
    ];
    link(&t, &inputs, false);
    compile_cxx(&t, "main.cc", &main(false));
    assert_clean_replacement(&t, &inputs);
}

/// With `--gc-sections`, a function is kept while any kept function calls
/// it, a weak one included. An edit that drops the last other call leaves
/// the function in, as a full link does.
#[test]
fn a_function_a_kept_weak_function_still_calls_stays_after_another_call_goes() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = |calls_f2: bool| {
        let (format, f2) = if calls_f2 { (" f2=%u", ", f2(3)") } else { ("", "") };
        format!(
            "#include <stdio.h>\nunsigned f0(unsigned);\nunsigned f2(unsigned);\nextern unsigned d1[];\n\
             int main(void) {{ printf(\"f0=%u{format} d1=%u\\n\", f0(3){f2}, d1[0]); return 0; }}\n"
        )
    };
    let inputs = vec![
        t.pie("main.c", &main(true)),
        t.pie("m0.c", "unsigned f2(unsigned);\n__attribute__((weak)) unsigned f0(unsigned x) { return f2(x) + 1; }\n"),
        t.pie("m1.c", "unsigned d1[4] = {7};\nunsigned f2(unsigned x) { return x * 3 + d1[0]; }\n"),
    ];
    link(&t, &inputs, false);
    t.pie("main.c", &main(false));
    assert_clean_replacement(&t, &inputs);
}

/// With `--gc-sections`, what a kept function calls is kept, however the
/// function came to be kept. Functions that call each other, kept first
/// through the edited object's call and then through its new reference to
/// a table that names one of them, are both kept, as a full link keeps
/// them.
#[test]
fn functions_kept_through_a_new_root_of_their_cycle_are_all_kept() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let before = "#include <stdio.h>\nunsigned f5(unsigned);\n\
                  int main(void) { printf(\"f5=%u\\n\", f5(3)); return 0; }\n";
    let after = "#include <stdio.h>\nextern unsigned (*P[])(unsigned) __attribute__((weak));\n\
                 int main(void) { printf(\"P=%u\\n\", P ? P[0](3) : 0); return 0; }\n";
    let inputs = vec![
        t.pie("main.c", before),
        t.pie(
            "m0.c",
            "unsigned f4(unsigned) __attribute__((weak));\n\
             unsigned f5(unsigned x) { return x > 0 && f4 ? f4(x - 1) + 1 : 1; }\n",
        ),
        t.pie(
            "m2.c",
            "unsigned f5(unsigned);\nunsigned f4(unsigned x) { return x > 0 ? f5(x - 1) + 4 : 4; }\n\
             unsigned (*P[])(unsigned) = { f4 };\n",
        ),
    ];
    link(&t, &inputs, false);
    t.pie("main.c", after);
    assert_clean_replacement(&t, &inputs);
}

/// With `--gc-sections`, an object built without `-ffunction-sections`
/// has all its functions in one section, kept or dropped whole. An edit
/// that drops the only use of one of them leaves the others where the
/// unchanged objects that call them find them.
#[test]
fn an_unchanged_object_of_one_code_section_keeps_the_functions_still_called() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let one_section = ["-O0", "-fPIE", "-fasynchronous-unwind-tables", "-fno-function-sections"];
    let before = "#include <stdio.h>\nunsigned f0(unsigned);\n\
                  extern unsigned (*P2[])(unsigned) __attribute__((weak));\n\
                  int main(void) { printf(\"f0=%u P2=%u\\n\", f0(3), P2 ? P2[0](2) : 0); return 0; }\n";
    let after = "#include <stdio.h>\nunsigned f0(unsigned);\n\
                 int main(void) { printf(\"f0=%u\\n\", f0(3)); return 0; }\n";
    let inputs = vec![
        t.pie("main.c", before),
        t.pie("m1.c", "unsigned f2(unsigned);\nunsigned f0(unsigned x) { return f2(x) + 1; }\n"),
        t.pie("m2.c", "unsigned f3(unsigned);\nunsigned (*P2[])(unsigned) = { f3 };\n"),
        t.obj(
            "m3.c",
            "unsigned f2(unsigned x) { return x * 7 + 831; }\nunsigned f3(unsigned x) { return x * 7 + 790; }\n",
            &one_section,
        ),
    ];
    link(&t, &inputs, false);
    t.pie("main.c", after);
    t.pie("m2.c", "");
    assert_clean_replacement(&t, &inputs);
}

/// The record of refused attempts beside a cache says how many links
/// not to try a patch for: never more than the refusals it records call
/// for. A record that says more (a damaged one) holds back no later edit.
#[test]
fn a_damaged_record_of_refusals_holds_back_no_later_patch() {
    let Some((mut t, main)) = replacement_main() else { return };
    let lib = |more| growing_library("", more, "hi");
    let inputs = [main, t.pie("lib.c", &lib(0))];
    // As a build's links are: the attempts spaced by how the last went.
    let relink = |t: &TestDir| spaced_relink(t, &inputs);
    expect_route(relink(&t), "full");
    t.pie("lib.c", &lib(1));
    let log = relink(&t);
    assert_runs_like_fresh(&t, &inputs, &log, "replace");
    // The record the links kept, one bit flipped in its count of links not
    // to try: no refusal, and 2^30 links.
    let mut record = std::fs::read(t.path("cache.elf-refused")).unwrap();
    assert_eq!(record[..8], [0; 8], "no refusal, no link not to try");
    record[7] ^= 0x40;
    t.write("cache.elf-refused", record);
    t.pie("lib.c", &lib(2));
    let log = relink(&t);
    assert_runs_like_fresh(&t, &inputs, &log, "replace");
}

/// Resizing initialized TLS takes space from the writable patch segment
/// or from the protected GOT reserve. The template owns its file bytes
/// exclusively, even when ordinary data grows on the next patch.
#[test]
fn moved_tls_template_has_disjoint_section_bytes() {
    use bald_test_support_host_tools::elf_image::{Image, PT_TLS, SHT_NOBITS};
    for mode in ["-static", "-pie"] {
        let Some(mut t) = TestDir::x86_64() else { return };
        let access = if mode == "-pie" { "mov thing@GOTPCREL(%rip),%rax" } else { "" };
        for (i, n) in [4, 1, 32, 2].into_iter().enumerate() {
            t.objects.clear();
            t.compile(
                "unit.s",
                &format!(
                    r#".file "unit.c"
.globl _start
_start:
.cfi_startproc
{access}
mov $60,%eax
xor %edi,%edi
syscall
.cfi_endproc
.data
.globl thing
thing: .fill {n},8,5
.section .tdata,"awT",@progbits
.fill {n},4,3
.section .note.GNU-stack,"",@progbits
"#
                ),
                &[],
            );
            // Without a table, only what the loader need not protect may move.
            let relro = if mode == "-pie" { "relro" } else { "norelro" };
            let options = ["--no-fork", "--no-relax", mode, "-z", relro, "--incremental", "--stats"];
            let (output, result) = t.link(&options);
            let log = String::from_utf8_lossy(&result.stderr);
            assert!(result.status.success(), "{log}");
            assert_eq!(route(&log), if i == 0 { "full" } else { "replace" }, "{log}");
            let image = Image::read(&output);
            let section = image.expect(".tdata");
            let tls = image.segments.iter().find(|p| p.kind == PT_TLS).unwrap();
            assert_eq!((tls.vaddr, tls.offset, tls.filesz), (section.addr, section.offset, section.size));
            assert_eq!(image.words(".tdata"), vec![3; n]);
            if i > 0 {
                image.expect(if mode == "-pie" { ".got" } else { ".bald.data" });
            }
            for other in &image.sections {
                if other.kind != SHT_NOBITS && other.size != 0 && other.name != ".tdata" {
                    assert!(
                        other.offset + other.size <= tls.offset || tls.offset + tls.filesz <= other.offset,
                        "{mode} {tls:?} overlaps {other:?}"
                    );
                }
            }
        }
    }
}

/// Changing alignment alone rebuilds the template. The section table
/// must follow the active layout, including each driver's convention
/// for the first section when .tbss has stricter alignment.
#[test]
fn moved_tls_sections_have_current_alignments() {
    use bald_test_support_host_tools::elf_image::{Image, PT_TLS};
    for name in ["ld.bfd", "ld.lld"] {
        let Some(mut t) = TestDir::x86_64() else { return };
        let linker = bald_as(t.dir.path(), name);
        for (i, (data, zero)) in [(4, 64), (16, 32), (8, 4)].into_iter().enumerate() {
            let input = t.obj(
                "unit.s",
                &format!(
                    r#".file "unit.c"
.globl _start
_start:
.cfi_startproc
mov $60,%eax
xor %edi,%edi
syscall
.cfi_endproc
.section .tdata,"awT",@progbits
.balign {data}
.long 3
.section .tbss,"awT",@nobits
.balign {zero}
.zero 32
.section .note.GNU-stack,"",@progbits
"#
                ),
                &[],
            );
            let output = t.path("out");
            let log = checked_log(
                Command::new(&linker)
                    .args(["--no-fork", "-static", "-z", "norelro", "--incremental", "--stats", "-o"])
                    .arg(&output)
                    .arg(input),
            );
            assert_eq!(route(&log), if i == 0 { "full" } else { "replace" }, "{log}");
            let image = Image::read(&output);
            let block = data.max(zero);
            assert_eq!(image.segments.iter().find(|p| p.kind == PT_TLS).unwrap().align, block);
            let first = if name == "ld.bfd" { block } else { data };
            for (section, expected) in [(".tdata", first), (".tbss", zero)] {
                let s = image.expect(section);
                assert_eq!(s.align, expected, "{name} {s:?}");
                assert!(s.addr.is_multiple_of(s.align));
            }
        }
    }
}

const PRINTS_WORD: &str =
    "#include <stdio.h>\nextern long word; int main(void) { printf(\"%ld\\n\", word); return 0; }\n";

/// A constant in data merged with other objects' is in no range of its
/// object, which looked as if another object defined it: a weak definition
/// in its place, or none, left its readers with the old value.
#[test]
fn a_constant_leaving_merged_data_is_read_where_it_is_now() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let merged = "__asm__(\".section .rodata.cst8,\\\"aM\\\",@progbits,8\\n.globl word\\n.type word,@object\\n\
                  .size word,8\\nword: .quad 7\\n.text\\n\");\nint own(void) { return 1; }\n";
    let other = "__attribute__((weak)) long word = 8; int other(void) { return 2; }\n";
    let main = t.pie("main.c", PRINTS_WORD);
    let inputs = [main, t.pie("a.c", merged), t.pie("b.c", other)];
    for edit in ["__attribute__((weak)) long word = 9; int own(void) { return 1; }\n", "int own(void) { return 1; }\n"]
    {
        t.pie("a.c", merged);
        link(&t, &inputs, false);
        assert_eq!(stdout(&t.path("out"), &[]), "7\n");
        t.pie("a.c", edit);
        let (out, log) = link(&t, &inputs, false);
        let (fresh, _) = link(&t, &inputs, true);
        assert_eq!(stdout(&out, &[]), stdout(&fresh, &[]), "{edit}: {log}");
        assert_ne!(stdout(&out, &[]), "7\n", "{edit}: {log}");
    }
}

/// The image's copy of a shared library's variable gives way to any
/// definition in the program, even a weak one, and a COMMON to an
/// initialized one of the library's once no weak definition interrupts it.
#[test]
fn a_librarys_variable_is_bound_again_when_weak_definitions_come_and_go() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let library = t.pie("lib.c", "long word = 90; long shared = 91;\n");
    let so = t.path("libword.so");
    let rpath = format!("-Wl,-rpath,{}", t.path("").display());
    checked_log(driver(&t, "cc").args(["-shared", "-nostdlib", "-o"]).arg(&so).arg(library));
    let compile = |t: &mut TestDir, name: &str, source: &str| t.obj(name, source, &["-O0", "-fno-pie", "-fcommon"]);
    let main = compile(
        &mut t,
        "main.c",
        "#include <stdio.h>\nextern long word, shared; int main(void) { printf(\"%ld %ld\\n\", word, shared); return 0; }\n",
    );
    let common = compile(&mut t, "common.c", "long shared; int common(void) { return 1; }\n");
    let plain = "int edited(void) { return 1; }\n";
    let weak = "__attribute__((weak)) long word = 5, shared = 6; int edited(void) { return 1; }\n";
    let edited = compile(&mut t, "edited.c", plain);
    let inputs = [main, common, edited, so];
    let flags = ["-no-pie", rpath.as_str()];
    driver_relink(&t, &flags, "out", "out", &inputs);
    for source in [weak, plain, weak, plain] {
        compile(&mut t, "edited.c", source);
        let log = driver_relink(&t, &flags, "out", "out", &inputs);
        driver_relink(&t, &flags, "out", "fresh", &inputs);
        assert_eq!(stdout(&t.path("out"), &[]), stdout(&t.path("fresh"), &[]), "{source}: {log}");
    }
}

/// A definition nothing uses leaves no trace in the image once collected,
/// but a full link still finds a second strong one of its name.
#[test]
fn a_second_definition_of_a_collected_name_is_a_duplicate() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.pie("main.c", "int main(void) { return 0; }\n");
    let source = |weak: &str| format!("{weak} int unused(void) {{ return 2; }}\nint own(void) {{ return 3; }}\n");
    let inputs =
        [main, t.pie("a.c", "int unused(void) { return 1; }\n"), t.pie("b.c", &source("__attribute__((weak))"))];
    link(&t, &inputs, false);
    t.pie("b.c", &source(""));
    let out = pie_command(&t, "out", &[], &inputs).env("BALD_INTERNAL_REPLACE_SPACING", "0").output().unwrap();
    let log = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && log.contains("unused"), "{log}");
    // Moved from one to the other, it is defined once.
    t.pie("a.c", "int was(void) { return 1; }\n");
    link(&t, &inputs, false);
}

/// The loader runs a library's own IFUNC resolver for each record that binds
/// it, so a patch puts the records it writes before those: `pick` reads
/// `where`, whose record an edit of the other object writes again. The second
/// edit adds a slot and its record. The last adds a dynamic symbol, which an
/// image with an IFUNC of its own takes only in a full link.
#[test]
fn a_patched_library_relocates_what_its_resolver_reads_first() {
    let Some(mut t) = TestDir::x86_64() else { return };
    const FLAGS: &[&str] = &["-O1", "-fPIC", "-fasynchronous-unwind-tables", "-ffunction-sections"];
    let words = |body: &str| format!("int flag = 1;\nint *where = &flag;\nint size(int x) {{ {body} }}\n");
    let resolver = t.obj(
        "resolver.c",
        "static int one(void) { return 42; }\nstatic int two(void) { return 4; }\nextern int *where;\n\
         static void *pick(void) { return where && *where ? (void *)one : (void *)two; }\n\
         int chosen(void) __attribute__((ifunc(\"pick\")));\nint (*volatile first)(void) = chosen;\n\
         int answer(void) { return first(); }\n",
        FLAGS,
    );
    let main = t.obj("main.c", "int answer(void);\nint main(void) { return answer(); }\n", FLAGS);
    for (flavor, extra) in [("bfd", ""), ("lld", ""), ("lld", "-Wl,-z,nocombreloc")] {
        let inputs = [resolver.clone(), t.obj("words.c", &words("return x + 1;"), FLAGS)];
        let linker = format!("-fuse-ld={flavor}");
        let image = format!("lib{flavor}{}.so", extra.len());
        let relink = |t: &TestDir| {
            let mut command = incremental_driver(t, "cc", &["-shared", &linker], &image, &image);
            if !extra.is_empty() {
                command.arg(extra);
            }
            let log = checked_log(command.env("BALD_INTERNAL_REPLACE_SPACING", "0").args(&inputs));
            let program = t.path("program");
            output_ok(Command::new("cc").arg(&main).arg(t.path(&image)).arg("-o").arg(&program), "program");
            assert_eq!(run(&program).status.code(), Some(42), "{flavor} {extra}: {log}");
            log
        };
        expect_route(relink(&t), "full");
        t.obj("words.c", &words("return x * 5 + 3;"), FLAGS);
        expect_route(relink(&t), "replace");
        t.obj("words.c", &words("return x * 7 + flag;"), FLAGS);
        expect_route(relink(&t), "replace");
        t.obj("words.c", &(words("return x * 7 + flag;") + "int more;\nint *also = &more;\n"), FLAGS);
        expect_route(relink(&t), "full");
    }
}
