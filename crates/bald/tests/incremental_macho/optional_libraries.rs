#![cfg(unix)]
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_macho::macho::{Md, Sdk, objdump};

const FIRST: &str = "/usr/lib/libfirst.dylib";
const SECOND: &str = "/usr/lib/libsecond.dylib";
const PRIVATE: &str = "/usr/lib/private/libprivate.dylib";

/// A program over two stubs, linked again and again as its files change.
struct Program {
    tools: Md,
    sdk: Sdk,
    flags: Vec<String>,
}

impl Program {
    fn new(first: &str, second: &str, flags: &[&str]) -> Option<Self> {
        let tools = Md::with_tools()?;
        for (file, install_name, records) in [("first.tbd", FIRST, first), ("second.tbd", SECOND, second)] {
            let head = "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\n";
            std::fs::write(tools.path(file), format!("{head}install-name: {install_name}\n{records}...\n")).unwrap();
        }
        let mut flags: Vec<String> = flags.iter().map(ToString::to_string).collect();
        for (install_name, file) in [(FIRST, "first.tbd"), (SECOND, "second.tbd")] {
            flags.extend(["-dylib_file".into(), format!("{install_name}:{}", tools.path(file).display())]);
        }
        Some(Self { tools, sdk: Sdk::or_stand_in(), flags })
    }

    /// Write `file`, whose `_name` calls `strong` and `weak`, and whose
    /// `_dead_name`, which `-dead_strip` drops, calls `dead`.
    fn write(&self, name: &str, strong: &[&str], weak: &[&str], dead: &[&str]) {
        // The linker tells an edited file by its time.
        std::thread::sleep(std::time::Duration::from_millis(20));
        let calls = |names: &[&str]| names.iter().map(|name| format!("bl {name}\n")).collect::<String>();
        let declared: String = weak.iter().map(|name| format!(".weak_reference {name}\n")).collect();
        let text = format!(
            ".text\n.globl _{name}\n.p2align 2\n_{name}:\n{}{}ret\n.private_extern _dead_{name}\n\
             .globl _dead_{name}\n.p2align 2\n_dead_{name}:\n{}ret\n{declared}.subsections_via_symbols\n",
            calls(strong),
            calls(weak),
            calls(dead),
        );
        self.tools.cc_for("arm64-apple-macos13", &format!("{name}.s"), &text);
    }

    /// Whether each library loads weakly, in a relink and in a fresh link.
    fn weakly_loaded(&self, patched: bool) -> [bool; 2] {
        let loads = |cache: &str, out: &str| {
            let out = self.tools.path(out);
            let result = bald_test_support_macho::macho::link_command()
                .args(["--no-fork", "--stats", "--incremental", "-arch", "arm64"])
                .args(["-platform_version", "macos", "13", "13", "-dylib", "-install_name", "/x"])
                .args(self.sdk.libs())
                .args(["a.o", "b.o", "first.tbd", "second.tbd"].map(|input| self.tools.path(input)))
                .args(&self.flags)
                .arg("-o")
                .arg(&out)
                .env("BALD_CACHE", if cache == "0" { cache.into() } else { self.tools.path(cache) })
                .checked_output();
            let listed = objdump(&["--macho", "--dylibs-used"], &out);
            let weak = [FIRST, SECOND].map(|name| {
                let line = listed.lines().find(|line| line.contains(name)).unwrap_or_else(|| panic!("{listed}"));
                line.contains("weak")
            });
            (weak, String::from_utf8_lossy(&result.stderr).into_owned())
        };
        let (relinked, log) = loads("cache", "out");
        assert_eq!(log.contains("patch-link"), patched, "{log}");
        assert_eq!(relinked, loads("0", "fresh").0);
        relinked
    }
}

fn exports(kind: &str, names: &str) -> String {
    format!("exports:\n  - targets: [ arm64-macos ]\n    {kind}: [ {names} ]\n")
}

/// A weak definition's bind names no library. A patch that recounts a
/// library's users still counts one, and a library with only weak uses loads
/// weakly, or the image needs a library it can do without.
#[test]
fn weak_uses_of_weak_definitions_keep_a_library_optional() {
    let first = exports("weak-symbols", "_w, _v");
    let Some(t) = Program::new(&first, &exports("symbols", "_s, _u"), &["-dead_strip"]) else { return };
    t.write("a", &["_s"], &[], &[]);
    t.write("b", &["_s"], &[], &[]);
    assert_eq!(t.weakly_loaded(false), [false, false]);
    t.write("a", &["_s"], &["_w"], &[]);
    assert_eq!(t.weakly_loaded(true), [true, false]);
    // A new import has the patch recount every optional library's users.
    t.write("b", &["_s", "_u"], &[], &[]);
    assert_eq!(t.weakly_loaded(true), [true, false]);
    // As in a full link, a strong reference in dropped code counts.
    t.write("b", &["_s", "_u"], &[], &["_v"]);
    assert!(!t.weakly_loaded(true)[0]);
}

/// Under `-flat_namespace` a library's public re-exports are searched as part
/// of it, but one linked in its own right keeps its exports, and loads as
/// weakly as they are used, whichever library comes first.
#[test]
fn a_flat_link_credits_a_library_over_its_reexporter() {
    let reexport = format!(
        "reexported-libraries:\n  - targets: [ arm64-macos ]\n    libraries: [ {SECOND} ]\n{}",
        exports("symbols", "_first, _other")
    );
    let second = exports("symbols", "_second, _third");
    let Some(t) = Program::new(&reexport, &second, &["-flat_namespace"]) else { return };
    t.write("a", &["_first"], &["_second"], &[]);
    t.write("b", &[], &[], &[]);
    assert_eq!(t.weakly_loaded(false), [false, true]);
    t.write("b", &["_other"], &[], &[]);
    assert_eq!(t.weakly_loaded(true), [false, true]);
    t.write("b", &["_other", "_third"], &[], &[]);
    assert_eq!(t.weakly_loaded(true), [false, false]);
}

/// A library's stub may re-export a private one, whose stub inlines a public
/// one. A full link binds the public one's exports to it, and a patch must
/// not bind them to the library they were found through.
#[test]
fn a_public_library_inlined_two_stubs_down_is_bound_by_name() {
    let reexports =
        |name: &str| format!("reexported-libraries:\n  - targets: [ arm64-macos ]\n    libraries: [ {name} ]\n");
    let first = format!("{}{}", reexports(PRIVATE), exports("symbols", "_first, _other"));
    let second = exports("symbols", "_second, _third");
    let Some(mut t) = Program::new(&first, &second, &[]) else { return };
    let head = "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name:";
    let private = format!("{head} {PRIVATE}\n{}{head} {SECOND}\n{second}...\n", reexports(SECOND));
    let path = t.tools.path("private.tbd");
    std::fs::write(&path, private).unwrap();
    t.flags.extend(["-dylib_file".into(), format!("{PRIVATE}:{}", path.display())]);
    t.write("a", &["_first"], &["_second"], &[]);
    t.write("b", &[], &[], &[]);
    assert_eq!(t.weakly_loaded(false), [false, true]);
    // Were `_third` the first library's, the second would stay optional. As
    // for any new import a public re-export may provide, a full link decides.
    t.write("b", &["_third"], &[], &[]);
    assert_eq!(t.weakly_loaded(false), [false, false]);
}
