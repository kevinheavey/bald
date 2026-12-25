#![cfg(target_os = "linux")]
//! Library search directories, nested groups, `=` paths and the `-Bstatic`
//! state libraries found late inherit, compared with GNU ld 2.44 and LLD;
//! each bald link also matches its fresh incremental twin.

use bald_test_support_base::bald_as;
use bald_test_support_drivers::{CheckedCommand, command_in};
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::elf_image::Image;
use bald_test_support_host_tools::gnu_ld;
use bald_test_support_lld::{Flavor, reference_lld_path};
use std::ffi::{OsStr, OsString};
use std::os::unix::ffi::OsStrExt;
use std::path::Path;
use std::process::Command;

const PT_INTERP: u32 = 3;

/// `start.o`: `_start` exits with `foo()` when `call`, else with the hidden
/// `.data` word 42.
pub(crate) fn start(t: &AsmLinks, call: bool) -> String {
    let (body, data) = if call {
        ("call foo\nmov %eax,%edi\n", "")
    } else {
        ("mov value(%rip),%edi\n", ".data\n.globl value\n.hidden value\nvalue: .long 42\n.bss\n.lcomm scratch,16\n")
    };
    t.obj("start", &format!(".text\n.globl _start\n_start:\n{body}mov $60,%eax\nsyscall\n{data}"))
}

/// An archive at `relative` whose member's `foo` returns `value`.
fn archive(t: &AsmLinks, relative: &str, value: u32) -> String {
    let path = t.path(relative);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    let member = t.obj("member", &format!(".text\n.globl foo\nfoo: mov ${value},%eax\nret\n"));
    t.tool("llvm-ar", &["rcs", relative, &member]);
    path.display().to_string()
}

/// Link `args` into `reference` with GNU ld 2.44 (`mode` `bald`) or LLD
/// (`ld.lld`), requiring `success`.
pub(crate) fn reference(t: &AsmLinks, mode: &str, args: &[&str], success: bool) {
    let linker = if mode == "bald" { gnu_ld() } else { reference_lld_path(Flavor::LdLld) };
    let output = t.link_to(&linker, "reference", args, false);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.success(), success, "{mode} reference {args:?}:\n{stderr}");
}

/// bald as `mode` links `args` warm into `out` and fresh, requiring `success`.
pub(crate) fn compare(t: &AsmLinks, mode: &str, args: &[&str], success: bool) {
    t.incremental_pair(&t.bald(if mode == "bald" { "ld.bfd" } else { mode }), args, success);
}

/// Whether the reference GNU ld's default directories are sysroot-relative.
fn gnu_searches_the_sysroot() -> bool {
    let output = Command::new(gnu_ld()).arg("--verbose").output().unwrap();
    let found = String::from_utf8_lossy(&output.stdout).contains("SEARCH_DIR(\"=");
    if !found {
        eprintln!("skipping: GNU ld 2.44 has no sysroot-relative default directories; checking bald alone");
    }
    found
}

/// bald links `args` warm into `out` and fresh into `fresh/out`, which must
/// match.
fn native_pair(t: &AsmLinks, args: &[OsString]) -> Vec<u8> {
    std::fs::create_dir_all(t.path("fresh")).unwrap();
    let [warm, fresh] = [("out", true), ("fresh/out", false)].map(|(output, warm)| {
        let mut command = Command::new(t.bald("ld.bfd"));
        command.current_dir(t.path("")).args(["--no-fork", "--incremental", "-o", output]).args(args);
        if warm {
            command.arg("--stats").env("BALD_CACHE", t.path("cache"));
        } else {
            command.env("BALD_CACHE", "0");
        }
        let result = command.output().unwrap();
        assert!(result.status.success(), "{args:?}:\n{}", String::from_utf8_lossy(&result.stderr));
        std::fs::read(t.path(output)).unwrap()
    });
    assert!(warm == fresh, "{args:?}: warm output differs from fresh");
    warm
}

/// GNU ld searches its default directories under `--sysroot` after the
/// `-L` ones and not at all under `-nostdlib`; LLD has no default
/// directories. An unprefixed cross link finds the target's multiarch
/// directory under the sysroot, also for an input with a non-UTF-8 name.
#[test]
fn default_library_directories_follow_user_paths() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-ar"], true) else { return };
    let gnu = gnu_searches_the_sysroot();
    let main = start(&t, true);
    archive(&t, "sdk/usr/lib/libfoo.a", 42);
    let sysroot = format!("--sysroot={}", t.path("sdk").display());
    let flags = [main.as_str(), "-static", &sysroot, "-lfoo"];
    if gnu {
        reference(&t, "bald", &flags, true);
        assert_eq!(t.exit_code("reference"), Some(42));
    }
    compare(&t, "bald", &flags, true);
    assert_eq!(t.exit_code("out"), Some(42));
    let nostdlib = [&flags[..], &["-nostdlib"]].concat();
    compare(&t, "bald", &nostdlib, false);
    if gnu {
        reference(&t, "bald", &nostdlib, false);
    }
    let user = format!("-L{}", t.path("user").display());
    for value in [11, 27] {
        archive(&t, "user/libfoo.a", value);
        let chosen = [&flags[..], &[user.as_str()]].concat();
        if gnu {
            reference(&t, "bald", &chosen, true);
            assert_eq!(t.exit_code("reference"), Some(value as i32));
        }
        compare(&t, "bald", &chosen, true);
        assert_eq!(t.exit_code("out"), Some(value as i32));
    }
    reference(&t, "ld.lld", &flags, false);
    compare(&t, "ld.lld", &flags, false);

    let cross = t.obj_for("arm-main", "aarch64-linux-gnu", &[], ".text\n.globl _start\n_start: bl foo\nret\n");
    let member = t.obj_for("arm-member", "aarch64-linux-gnu", &[], ".text\n.globl foo\nfoo: ret\n");
    std::fs::create_dir_all(t.path("sdk/usr/lib/aarch64-linux-gnu")).unwrap();
    t.tool("llvm-ar", &["rcs", "sdk/usr/lib/aarch64-linux-gnu/libfoo.a", &member]);
    let native = OsStr::from_bytes(b"arm-main\xff.o");
    std::fs::copy(t.path(&cross), t.path("").join(native)).unwrap();
    let library_dir = format!("-L{}", t.path("sdk/usr/lib/aarch64-linux-gnu").display());
    command_in(reference_lld_path(Flavor::LdLld), t.path(""))
        .args(["-m", "aarch64linux", &library_dir, &sysroot, "-lfoo", "-o", "reference"])
        .arg(native)
        .checked_output();
    let args = [native.to_owned(), sysroot.into(), "-lfoo".into()];
    let image = native_pair(&t, &args);
    assert_eq!(u16::from_le_bytes([image[18], image[19]]), 183);
}

/// GNU ld rescans an outer group after the group nested in it, closed or
/// left open at the end of the command line; LLD refuses the nesting.
#[test]
fn nested_groups_rescan_the_outer_group() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-ar"], true) else { return };
    let main = start(&t, true);
    for (name, body) in [("a", "foo: jmp bar"), ("b", "bar: jmp baz"), ("c", "baz: mov $42,%eax\nret")] {
        let symbol = &body[..3];
        let object = t.obj(name, &format!(".text\n.globl {symbol}\n{body}\n"));
        t.tool("llvm-ar", &["rcs", &format!("{name}.a"), &object]);
    }
    let open = [main.as_str(), "-static", "--start-group", "c.a", "--start-group", "a.a", "b.a", "--end-group"];
    for flags in [[&open[..], &["--end-group"]].concat(), open.to_vec()] {
        reference(&t, "bald", &flags, true);
        compare(&t, "bald", &flags, true);
        assert_eq!((t.exit_code("reference"), t.exit_code("out")), (Some(42), Some(42)), "{flags:?}");
    }
    reference(&t, "ld.lld", &open, false);
    compare(&t, "ld.lld", &open, false);
}

/// Libraries GCC's LTO plugin adds after the inputs inherit the final
/// `-Bstatic`: the link takes `libc.a`, no shared library and no
/// interpreter, with GNU ld and with bald as GCC's `ld`.
#[test]
fn plugin_libraries_inherit_the_final_bstatic() {
    let Some(t) = AsmLinks::ready(&["gcc"], false) else { return };
    let plugin = t.tool("gcc", &["--print-file-name=liblto_plugin.so"]);
    bald_test_support_host_tools::skip_unless!(
        Path::new(plugin.trim()).is_file(),
        "skipping: GCC has no linker plugin"
    );
    let source =
        "char buf[4096];\nint main(int c, char **v) {\nfor (int i=0;i<4096;i++) buf[i]=c; return buf[100]+2; }\n";
    let object = t.compile("gcc", "plugin.c", &["-O2", "-flto"], source);
    std::fs::create_dir(t.path("toolchain")).unwrap();
    bald_as(&t.path("toolchain"), "ld");
    let toolchain = format!("-B{}/", t.path("toolchain").display());
    for (output, driver) in [("plugin-reference", None), ("plugin-candidate", Some(toolchain.as_str()))] {
        let args = ["-O2", "-flto", "-no-pie", "-static-libgcc", "-o", output, &object, "-Wl,-Bstatic", "-Wl,--trace"];
        let result = t.run_ok(Path::new("gcc"), &[driver.as_slice(), &args].concat());
        let trace = [result.stdout, result.stderr].concat();
        let trace = String::from_utf8_lossy(&trace);
        assert!(trace.contains("libc.a") && !trace.contains(".so"), "{output}:\n{trace}");
        assert!(Image::read(&t.path(output)).segments.iter().all(|segment| segment.kind != PT_INTERP), "{output}");
        assert_eq!(t.exit_code(output), Some(3), "{output}");
    }
}

/// GNU ld ignores `.deplibs`; LLD is the reference for this extension of
/// bald's GNU driver. A dependent library follows the `-Bstatic` state
/// after the last input, toggled either way.
#[test]
fn dependent_libraries_use_the_final_search_state() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-ar"], true) else { return };
    let main = t.obj(
        "dependent",
        ".text\n.globl _start\n_start: call foo\nmov %eax,%edi\nmov $60,%eax\nsyscall\n\
         .section .deplibs,\"MS\",@llvm_dependent_libraries,1\n.asciz \"foo\"\n",
    );
    let object = t.obj("dynamic", ".text\n.globl foo\nfoo: mov $99,%eax\nret\n");
    t.run_ok(&gnu_ld(), &["-shared", &object, "-o", "libfoo.so"]);
    archive(&t, "libfoo.a", 11);
    let search = format!("-L{}", t.path("").display());
    let cases: [(&[&str], &[&str], bool); 3] = [
        (&[], &["-Bstatic"], false),
        (&["-Bstatic"], &["-Bdynamic"], true),
        (&[], &["--push-state", "-Bstatic", "--pop-state"], true),
    ];
    for (prefix, suffix, dynamic) in cases {
        let args = [prefix, &[main.as_str(), search.as_str()], suffix].concat();
        reference(&t, "ld.lld", &args, true);
        for mode in [None, Some("bald"), Some("ld.lld")] {
            if let Some(mode) = mode {
                compare(&t, mode, &args, true);
            }
            let image = if mode.is_some() { "out" } else { "reference" };
            assert_eq!(Image::read(&t.path(image)).has(".dynamic"), dynamic, "{mode:?} {args:?}");
            if !dynamic {
                assert_eq!(t.exit_code(image), Some(11), "{mode:?} {args:?}");
            }
        }
    }
}

/// A dependent library nobody can find fails only ld.lld's link: GNU ld never
/// looks for one (libc++ asks for `rt`). Once it exists, a relink uses it.
#[test]
fn missing_dependent_library_fails_only_in_lld_mode() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-ar"], true) else { return };
    let main = t.obj(
        "asks",
        ".text\n.globl _start\n.weak foo\n_start: mov $7,%edi\nlea foo(%rip),%rax\ntest %rax,%rax\nje 1f\n\
         call foo\nmov %eax,%edi\n1: mov $60,%eax\nsyscall\n\
         .section .deplibs,\"MS\",@llvm_dependent_libraries,1\n.asciz \"foo\"\n.asciz \"./none.a\"\n",
    );
    let search = format!("-L{}", t.path("").display());
    let args = [main.as_str(), search.as_str()];
    for (mode, links) in [("bald", true), ("ld.lld", false)] {
        reference(&t, mode, &args, links);
        compare(&t, mode, &args, links);
    }
    let object = t.obj("late", ".text\n.globl foo\nfoo: mov $9,%eax\nret\n");
    for (created, dynamic) in [(false, false), (true, true)] {
        if created {
            t.run_ok(&gnu_ld(), &["-shared", &object, "-o", "libfoo.so"]);
        }
        compare(&t, "bald", &args, true);
        assert_eq!(Image::read(&t.path("out")).has(".dynamic"), dynamic, "created: {created}");
        if !dynamic {
            assert_eq!(t.exit_code("out"), Some(7));
        }
    }
}

/// Both linkers expand `=` in -L and script INPUT. Only GNU expands a
/// positional path. Give its literal spelling a distinct implementation.
#[test]
fn empty_sysroot_keeps_equals_paths_absolute() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-ar"], true) else { return };
    let main = start(&t, true);
    let library = archive(&t, "libraries/libfoo.a", 42);
    t.write("inputs.ld", &format!("INPUT(={library})\n"));
    let directory = format!("-L={}", Path::new(&library).parent().unwrap().display());
    let positional = format!("={library}");
    archive(&t, &positional, 43);
    let cases: [&[&str]; 3] = [
        &[main.as_str(), "--sysroot=", directory.as_str(), "-lfoo"],
        &[main.as_str(), positional.as_str(), "--sysroot="],
        &[main.as_str(), "inputs.ld", "--sysroot="],
    ];
    for mode in ["bald", "ld.lld"] {
        for args in cases {
            let expected = if mode == "ld.lld" && args.contains(&positional.as_str()) { Some(43) } else { Some(42) };
            reference(&t, mode, args, true);
            compare(&t, mode, args, true);
            assert_eq!((t.exit_code("reference"), t.exit_code("out")), (expected, expected), "{mode} {args:?}");
        }
    }
}

/// Without a sysroot both references only drop the `=` of a relative script
/// INPUT (GNU ld also with `--sysroot=/`, which it trims to none), and GNU ld
/// also drops it from `-l=foo`, on the command line and in a script (it prefixes the sysroot to every input name).
#[test]
fn equals_without_sysroot_keeps_relative_names() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-ar"], true) else { return };
    let main = start(&t, true);
    archive(&t, "libraries/libfoo.a", 42);
    t.write("relative.ld", "INPUT(=libraries/libfoo.a)\n");
    let script: &[&str] = &[main.as_str(), "relative.ld"];
    let root: &[&str] = &[main.as_str(), "--sysroot=/", "relative.ld"];
    let library: &[&str] = &[main.as_str(), "-Llibraries", "-l=foo"];
    t.write("library.ld", "INPUT(-l=foo)\n");
    let named: &[&str] = &[main.as_str(), "-Llibraries", "library.ld"];
    for (mode, args) in [("bald", script), ("ld.lld", script), ("bald", root), ("bald", library), ("bald", named)] {
        reference(&t, mode, args, true);
        compare(&t, mode, args, true);
        assert_eq!((t.exit_code("reference"), t.exit_code("out")), (Some(42), Some(42)), "{mode} {args:?}");
    }
}

/// An absolute INPUT in a script below a relative `--sysroot` is looked for
/// there alone, also if the host has a file with the same name.
#[test]
fn relative_sysroot_hides_the_files_of_the_host() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-ar"], true) else { return };
    let main = start(&t, true);
    let host = t.path("host/libfoo.a");
    let below = format!("sdk{}", host.display());
    archive(&t, "host/libfoo.a", 43);
    archive(&t, &below, 42);
    t.write("sdk/libbar.so", &format!("INPUT({})\n", host.display()));
    let args = [main.as_str(), "--sysroot=sdk", "-L=", "-lbar"];
    for mode in ["bald", "ld.lld"] {
        let args = if mode == "bald" { &args[..] } else { &[args[0], args[1], "sdk/libbar.so"] };
        reference(&t, mode, args, true);
        compare(&t, mode, args, true);
        assert_eq!((t.exit_code("reference"), t.exit_code("out")), (Some(42), Some(42)), "{mode}");
        std::fs::rename(t.path(&below), t.path("away.a")).unwrap();
        reference(&t, mode, args, false);
        compare(&t, mode, args, false);
        std::fs::rename(t.path("away.a"), t.path(&below)).unwrap();
    }
}

/// GNU ld searches the directory of a script after its own ones, for every
/// later name, also in the script that names this one, and for INCLUDE.
#[test]
fn script_search_dirs_come_last_and_stay() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-ar"], true) else { return };
    let main = start(&t, true);
    archive(&t, "sdk/usr/lib/libfoo.a", 42);
    archive(&t, "libraries/libfoo.a", 43);
    archive(&t, "libraries/libbar.a", 42);
    std::fs::create_dir(t.path("sdk/more")).unwrap();
    t.write("sdk/more/names.ld", "INPUT(-lbar)\n");
    t.write("dirs.ld", "SEARCH_DIR(libraries)\n");
    let sysroot = gnu_searches_the_sysroot();
    for script in [
        "SEARCH_DIR(libraries) INPUT(-lfoo)",
        "INPUT(-lbar) SEARCH_DIR(libraries)",
        "INPUT(dirs.ld -lbar)",
        "GROUP(AS_NEEDED(dirs.ld) -lfoo)",
        "SEARCH_DIR(libraries) SEARCH_DIR(\"=/more\") INCLUDE names.ld",
    ] {
        t.write("search.ld", &format!("{script}\n"));
        let args = [main.as_str(), "--sysroot=sdk", "search.ld"];
        compare(&t, "bald", &args, true);
        assert_eq!(t.exit_code("out"), Some(42), "{script}");
        if sysroot {
            reference(&t, "bald", &args, true);
            assert_eq!(t.exit_code("reference"), Some(42), "{script}");
        }
    }
}

/// Both references also look below the search directories for an absolute INCLUDE name that does not exist.
#[test]
fn an_absolute_include_is_searched_for() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-ar"], true) else { return };
    let main = start(&t, true);
    archive(&t, "libfoo.a", 42);
    let name = "/bald-absent-directory/names.ld";
    std::fs::create_dir_all(t.path("scripts/bald-absent-directory")).unwrap();
    std::fs::write(t.path(&format!("scripts{name}")), "INPUT(libfoo.a)\n").unwrap();
    t.write("include.ld", &format!("INCLUDE {name}\n"));
    for mode in ["bald", "ld.lld"] {
        for args in [&[main.as_str(), "include.ld"][..], &[main.as_str(), "-T", "include.ld"]] {
            reference(&t, mode, args, false);
            compare(&t, mode, args, false);
            let args = [&["-Lscripts"][..], args].concat();
            reference(&t, mode, &args, true);
            compare(&t, mode, &args, true);
            // A script given with -T that has no sections places the program at address 0.
            assert!(args.contains(&"-T") || t.exit_code("out") == Some(42), "{mode} {args:?}");
        }
    }
}

/// The name of a `-L` directory below the sysroot need not be UTF-8.
#[test]
fn sysroot_prefixes_keep_the_bytes_of_a_directory() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-ar"], true) else { return };
    let main = start(&t, true);
    archive(&t, "libfoo.a", 42);
    let directory = OsStr::from_bytes(b"d\xff");
    std::fs::create_dir_all(t.path("sdk").join(directory)).unwrap();
    std::fs::copy(t.path("libfoo.a"), t.path("sdk").join(directory).join("libfoo.a")).unwrap();
    let sysroot = format!("--sysroot={}", t.path("sdk").display());
    let gnu = [&b"-L=/d\xff"[..], b"-L$SYSROOT/d\xff"];
    // LLD adds the slash itself, and leaves $SYSROOT as it is.
    let lld = [&b"-L=/d\xff"[..], b"-L=d\xff"];
    for (reference, mode, spellings) in [(gnu_ld(), "ld.bfd", gnu), (reference_lld_path(Flavor::LdLld), "ld.lld", lld)]
    {
        for spelling in spellings {
            for (linker, output) in [(reference.clone(), "reference"), (t.bald(mode), "out")] {
                command_in(linker, t.path(""))
                    .args([main.as_str(), &sysroot, "-lfoo", "-o", output])
                    .arg(OsStr::from_bytes(spelling))
                    .checked_output();
                assert_eq!(t.exit_code(output), Some(42), "{mode} {output}");
            }
        }
    }
}

/// LLD appends a script `SEARCH_DIR("=x")` to the sysroot as a path
/// component, as it does `-L=x` and `INPUT(=x/lib.a)`; GNU ld concatenates
/// the bytes, so its `<sysroot>x` directory wins there.
#[test]
fn script_search_dir_without_slash_after_equals() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-ar"], true) else { return };
    let main = start(&t, true);
    archive(&t, "sdk/x/libfoo.a", 42);
    archive(&t, "sdkx/libfoo.a", 43);
    t.write("search.ld", "SEARCH_DIR(\"=x\")\nINPUT(-lfoo)\n");
    t.write("input.ld", "INPUT(\"=x/libfoo.a\")\n");
    t.write("variable.ld", "INPUT(\"$SYSROOTx/libfoo.a\")\n");
    let sysroot = format!("--sysroot={}", t.path("sdk").display());
    for (mode, script, expected) in [
        ("bald", "search.ld", 43),
        ("bald", "input.ld", 43),
        ("bald", "variable.ld", 43),
        ("ld.lld", "search.ld", 42),
        ("ld.lld", "input.ld", 42),
    ] {
        let args = [main.as_str(), sysroot.as_str(), script];
        reference(&t, mode, &args, true);
        compare(&t, mode, &args, true);
        let codes = (t.exit_code("reference"), t.exit_code("out"));
        assert_eq!(codes, (Some(expected), Some(expected)), "{mode} {script}");
    }
}

/// GNU ld finds `-l:blob` under `-L dir/` as `dir//blob` (it concatenates the
/// directory, `/` and the name), which names a `-b binary` input's symbols
/// and shows in `-t`; LLD appends a path component, giving `dir/blob`.
#[test]
fn trailing_slash_search_directory_spelling() {
    let Some(t) = AsmLinks::ready(&["clang"], true) else { return };
    let main = start(&t, false);
    std::fs::create_dir_all(t.path("data")).unwrap();
    t.write("data/blob", "payload");
    let args = [main.as_str(), "-L", "data/", "-b", "binary", "-l:blob", "-t"];
    for (mode, name) in [("bald", "_binary_data__blob_start"), ("ld.lld", "_binary_data_blob_start")] {
        let linker = if mode == "bald" { gnu_ld() } else { reference_lld_path(Flavor::LdLld) };
        let bald = t.bald(if mode == "bald" { "ld.bfd" } else { mode });
        for linker in [linker, bald] {
            let output = t.link_to(&linker, "out", &args, false);
            assert!(output.status.success(), "{linker:?}: {}", String::from_utf8_lossy(&output.stderr));
            assert!(t.has_symbol(name), "{linker:?} lacks {name}:\n{}", t.readelf("-sW"));
            if mode == "bald" {
                assert!(String::from_utf8_lossy(&output.stdout).lines().any(|line| line == "data//blob"), "{linker:?}");
            }
        }
    }
}
