#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use bald_test_support_base::bald_as;
use bald_test_support_base::elf_tools::available;
use bald_test_support_drivers::{CheckedCommand, clang_lld, command_in, scratch_dir};
use bald_test_support_host_tools::skip_unless;
use bald_test_support_lld::{Flavor, reference_lld_path};
use std::path::Path;
use std::process::Command;

fn cc(dir: &Path, name: &str, source: &str) {
    std::fs::write(dir.join(format!("{name}.c")), source).unwrap();
    command_in("clang", dir)
        .args(["-c", "-O1", "-ffreestanding", "-fno-pic", "-fno-stack-protector"])
        .input_output(format!("{name}.c"), format!("{name}.o"))
        .checked_output();
}

fn ar(dir: &Path, name: &str, members: &[&str]) {
    let out = Command::new("llvm-ar").arg("rcs").arg(name).args(members).current_dir(dir).output().unwrap();
    assert!(out.status.success(), "llvm-ar {name}");
}

fn clang_link_and_run(dir: &Path, linker: &Path, out: &str, args: &[&str]) -> String {
    let link = clang_lld(dir, linker).arg("-o").arg(out).args(args).output().unwrap();
    if !link.status.success() {
        return format!("link failed: {}", String::from_utf8_lossy(&link.stderr));
    }
    let run = Command::new(dir.join(out)).output().unwrap();
    format!("rc={:?} {}", run.status.code(), String::from_utf8_lossy(&run.stdout))
}

/// LLD 23 walks `--undefined-glob` matches in global symbol-table insertion
/// order. `core.o` is extracted while `libcore.a` is read (for `main`'s
/// reference), and parsing it inserts its weak undefined `plugin_zlib` before
/// `libplugins.a` publishes its lazy `plugin_gzip`/`plugin_zlib`. So the glob
/// snapshot is `plugin_zlib, plugin_gzip`: `zlib.o` is extracted first and its
/// constructor registers first.
#[test]
fn lld_undefined_glob_keeps_weak_reference_insertion_of_a_member_extracted_while_reading() {
    skip_unless!(available("clang") && available("llvm-ar"), "skipping: clang/llvm-ar missing");
    let reference = reference_lld_path(Flavor::LdLld);
    skip_unless!(reference.is_file(), "skipping: no reference ld.lld");
    let dir = &scratch_dir();
    cc(
        dir,
        "core",
        "#include <stdio.h>\nextern void plugin_zlib(void) __attribute__((weak));\n\
         void core_init(void) { puts(plugin_zlib ? \"core: zlib plugin present\" : \"core: no zlib\"); }\n",
    );
    for plugin in ["gzip", "zlib"] {
        cc(
            dir,
            plugin,
            &format!(
                "#include <stdio.h>\n__attribute__((constructor)) static void reg(void) {{ puts(\"register {plugin}\"); }}\n\
                 void plugin_{plugin}(void) {{}}\n"
            ),
        );
    }
    cc(dir, "main", "extern void core_init(void);\nint main(void) { core_init(); return 0; }\n");
    ar(dir, "libcore.a", &["core.o"]);
    ar(dir, "libplugins.a", &["gzip.o", "zlib.o"]);
    let args = ["-no-pie", "main.o", "libcore.a", "libplugins.a", "-Wl,--undefined-glob=plugin_*"];
    let expected = clang_link_and_run(dir, &reference, "prog_ref", &args);
    assert_eq!(
        expected, "rc=Some(0) register zlib\nregister gzip\ncore: zlib plugin present\n",
        "LLD 23 output changed"
    );
    let bald_link = bald_as(dir, "ld.lld");
    let actual = clang_link_and_run(dir, &bald_link, "prog_bald", &args);
    assert_eq!(actual, expected, "a weak reference read from an extracted member is inserted before later archives");
}

#[test]
fn large_object_preserves_archive_selection_and_first_appearance_order() {
    use bald_test_support_host_tools::asm_links::AsmLinks;
    use std::fmt::Write as _;

    let Some(t) = AsmLinks::ready(&["ar", "clang", "readelf"], false) else { return };
    // One large referring object, with PLT calls in the opposite order to
    // the definitions. The weak reference must not load its own member.
    let mut calls = String::from(".text\n");
    let mut defs = String::from(".text\n");
    let mut script = String::from("{ global: ");
    let count = 16_385;
    for i in 0..count {
        writeln!(calls, "call g{}@PLT", count - 1 - i).unwrap();
        writeln!(defs, ".globl g{i}\ng{i}: ret").unwrap();
        write!(script, "g{i}; ").unwrap();
    }
    calls.push_str(".weak optional\n.data\n.quad optional\n");
    t.obj("calls", &calls);
    t.obj("defs", &defs);
    t.obj("unused", ".globl optional, unexpected\noptional: ret\nunexpected: ret\n");
    t.archive("lib", &["defs.o", "unused.o"]);
    let linker = t.bald("ld.lld");
    t.write("v.map", &format!("{script}local: *; }};"));
    // An archive can supply explicit insertion ranks. With two plain
    // objects the stable sort must get the same order from file ranks.
    let inputs = |last| ["-shared", "--no-undefined-version", "--version-script=v.map", "calls.o", last];
    for args in [inputs("lib.a"), inputs("defs.o")] {
        let serial = t.link_to_ok(&linker, "one", &[&["--threads=1"], &args[..]].concat(), false);
        t.link_ok(&linker, &[&["--threads=4"], &args[..]].concat());
        assert!(std::fs::read(t.path("out")).unwrap() == serial);
        assert!(!t.has_symbol("unexpected"));
        let relocs = t.readelf("-rW");
        let mut entries = relocs.lines().filter(|line| line.contains("JUMP_SLOT"));
        for i in (0..count).rev() {
            assert_eq!(entries.next().unwrap().split_whitespace().nth(4).unwrap(), format!("g{i}"));
        }
        assert!(entries.next().is_none());
    }

    let args = inputs("lib.a");
    t.write("v.map", &format!("{script}missing1; missing2; local: *; }};"));
    let failure = t.link(&linker, &args);
    let errors = String::from_utf8_lossy(&failure.stderr);
    assert!(!failure.status.success() && errors.contains("missing1") && errors.contains("missing2"), "{errors}");
    t.write("v.map", &format!("{script}local: g3; *; }};"));
    let conflict = t.link(&linker, &args);
    let warnings = String::from_utf8_lossy(&conflict.stderr);
    assert!(conflict.status.success() && warnings.contains("attempt to reassign symbol 'g3'"), "{warnings}");
}
