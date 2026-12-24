//! Relinks of a program after a dylib it links changed.
#![cfg(unix)]

use bald_test_support_drivers::CheckedCommand;
use bald_test_support_macho::image::symbol_table;
use bald_test_support_macho::macho::{Md, Sdk, link_command};

const END: &str = ".subsections_via_symbols\n";

struct Build {
    t: Md,
    sdk: Sdk,
}

impl Build {
    fn compile(&self, name: &str, body: &str) {
        self.t.compile(
            &["clang", "-target", "arm64-apple-macos11"],
            &format!("{name}.s"),
            &format!("{body}{END}"),
            &[],
        );
    }

    fn dylib(&self, body: &str, flags: &[&str]) {
        self.compile("lib", body);
        let head = ["-arch", "arm64", "-platform_version", "macos", "11", "11"];
        (link_command().args(head).args(["-dylib", "-install_name", "@rpath/libl.dylib"]).args(flags))
            .arg(self.t.path("lib.o"))
            .arg("-o")
            .arg(self.t.path("libl.dylib"))
            .checked_output();
    }

    /// Link the program, and from scratch: did it patch, and is it the same?
    fn program(&self, mode: &str) -> (bool, bool, String) {
        let link = |fresh: bool| {
            let mut command = link_command();
            command
                .args(["--threads=1", "--stats", mode, "-L", self.sdk.lib_dir()])
                .args(bald_test_support_incremental::dylib_args("arm64", "11", "/program"))
                .args([self.t.path("main.o"), self.t.path("pad.o"), self.t.path("libl.dylib")]);
            crate::link_edit(&self.t, &mut command, fresh)
        };
        let log = link(false);
        link(true);
        let same = std::fs::read(self.t.path("out")).unwrap() == std::fs::read(self.t.path("fresh/out")).unwrap();
        (log.contains("patch-link:") || log.contains("patch-plain:"), same, log)
    }
}

const MAIN: &str = ".text\n.globl _start\n.p2align 2\n_start: b _f\n";

/// The program holds nothing of the dylib but what its load commands and
/// exports say, so other edits to the dylib leave the program as it is.
#[test]
fn a_dylib_edit_behind_the_same_interface_is_patched() {
    let Some(t) = Md::with_tools() else { return };
    std::fs::create_dir(t.path("fresh")).unwrap();
    let build = Build { t, sdk: Sdk::stand_in() };
    build.compile("pad", ".text\n.space 65536\n");
    let base = ".text\n.globl _f\n.p2align 2\n_f: mov w0, #1\nret\n.globl _g\n.p2align 2\n_g: ret\n";
    let inner = base.replace("#1\n", "#2\nb _hidden\n_hidden: nop\n") + ".data\n.space 40000, 7\n";
    for mode in ["--incremental", "--no-incremental"] {
        for name in ["out", "cache"] {
            let _ = std::fs::remove_file(build.t.path(name));
        }
        build.compile("main", MAIN);
        build.dylib(base, &[]);
        build.program(mode);
        for (what, body, flags, patches) in [
            ("a constant", base.replace("#1\n", "#3\n"), &[][..], true),
            ("code and private data", inner.clone(), &[], true),
            ("back", base.into(), &[], true),
            ("a new export", format!("{base}.globl _h\n_h: ret\n"), &[], false),
            ("a private edit after it", format!("{inner}.text\n.globl _h\n_h: ret\n"), &[], true),
            ("a lost export", inner.clone(), &[], false),
            ("a weak export", format!("{inner}.weak_definition _f\n"), &[], false),
            ("a version", base.into(), &["-current_version", "2"], false),
            ("a compatible version", base.into(), &["-current_version", "2", "-compatibility_version", "2"], false),
            ("a run path", base.into(), &["-rpath", "/elsewhere"], false),
            ("a client", base.into(), &["-allowable_client", "program"], false),
        ] {
            let size = || std::fs::metadata(build.t.path("libl.dylib")).unwrap().len();
            let before = size();
            build.dylib(&body, flags);
            // Without `--incremental`, a link patches no input of a new size.
            let patches = patches && (mode == "--incremental" || size() == before);
            let (patched, same, log) = build.program(mode);
            assert_eq!(patched, patches, "{mode} {what}: {log}");
            assert!(same, "{mode} {what}: {log}");
        }
    }
    // One edit of both, which grows the program's own code.
    build.dylib(base, &[]);
    build.program("--incremental");
    for (call, body) in [("bl _f\nnop\nb _g", inner.as_str()), ("b _g\nnop\nb _f", base)] {
        build.compile("main", &MAIN.replace("b _f", call));
        build.dylib(body, &[]);
        let (patched, _, log) = build.program("--incremental");
        let code = |out: &str| {
            let image = std::fs::read(build.t.path(out)).unwrap();
            let symbol = bald_test_support_macho::image::symbol_table(&image).into_iter().find(|s| s.name == "_start");
            let words = bald_test_support_macho::image::read_at_vmaddr(&image, symbol.unwrap().n_value, 12);
            words.unwrap()[4..].to_vec()
        };
        assert!(patched, "{call}: {log}");
        assert_eq!(code("out")[..4], code("fresh/out")[..4], "{call}: {log}");
    }
}

/// A flat program loads archive members for the names its flat dylibs
/// import, so an edit to those imports is not behind the interface.
#[test]
fn a_flat_dylib_edit_that_imports_another_name_links_in_full() {
    let Some(t) = Md::with_tools() else { return };
    std::fs::create_dir(t.path("fresh")).unwrap();
    let build = Build { t, sdk: Sdk::stand_in() };
    build.compile("main", ".text\n.globl _main\n.p2align 2\n_main: b _f\n");
    build.compile("pad", ".text\n.space 65536\n");
    build.compile("member", ".text\n.globl _held\n.p2align 2\n_held: ret\n");
    build.t.archive("libm.a", &[&build.t.path("member.o")]);
    let flat = ["-flat_namespace", "-undefined", "dynamic_lookup"];
    for mode in ["--incremental", "--no-incremental"] {
        for name in ["out", "cache"] {
            let _ = std::fs::remove_file(build.t.path(name));
        }
        let link = |fresh: bool| {
            let mut command = link_command();
            command
                .args(["--threads=1", "--stats", mode, "-flat_namespace"])
                .args(["main.o", "pad.o", "libl.dylib", "libm.a"].map(|name| build.t.path(name)))
                .args(build.sdk.libs());
            let log = crate::link_edit(&build.t, &mut command, fresh);
            let image = std::fs::read(build.t.path(if fresh { "fresh/out" } else { "out" })).unwrap();
            (log, symbol_table(&image).iter().any(|symbol| symbol.name == "_held"))
        };
        for (step, (import, value, patches)) in
            [("_gone", 1, false), ("_gone", 2, true), ("_held", 2, false), ("_held", 3, true), ("_gone", 3, false)]
                .into_iter()
                .enumerate()
        {
            build.dylib(&format!(".text\n.globl _f\n.p2align 2\n_f: mov w0, #{value}\nb {import}\n"), &flat);
            let (log, loaded) = link(false);
            assert_eq!(loaded, import == "_held", "{mode} {step}: {log}");
            assert_eq!(link(true).1, loaded, "{mode} {step}");
            let patched = log.contains("patch-link:") || log.contains("patch-plain:");
            assert_eq!(patched, patches, "{mode} {step}: {log}");
        }
    }
}
