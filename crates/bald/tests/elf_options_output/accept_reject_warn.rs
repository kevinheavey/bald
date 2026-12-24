#![cfg(target_os = "linux")]
use bald_test_support_base::bald_as;
use bald_test_support_drivers::{CheckedCommand, llvm_mc_file, scratch_dir, uncached_in, write_fixture};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// Assemble x86-64 `source`, marking the stack non-executable as GNU as
/// does by default (so no "missing .note.GNU-stack" warning interferes).
fn assemble(dir: &Path, name: &str, source: &str) -> PathBuf {
    assemble_for(dir, "x86_64-linux-gnu", name, source)
}

fn assemble_for(dir: &Path, triple: &str, name: &str, source: &str) -> PathBuf {
    llvm_mc_file(dir, triple, &[], name, format!("{source}\n.section .note.GNU-stack,\"\",@progbits\n"))
}

fn link(dir: &Path, flavor: &str, args: &[&str]) -> Output {
    uncached_in(bald_as(dir, flavor), dir).args(args).output().unwrap()
}

fn assert_links(dir: &Path, flavor: &str, args: &[&str]) {
    let out = link(dir, flavor, args);
    assert!(out.status.success(), "bald as {flavor} {args:?} failed: {}", String::from_utf8_lossy(&out.stderr));
    assert!(dir.join("out").exists(), "bald as {flavor} {args:?} wrote no output");
}

fn assert_fails(dir: &Path, flavor: &str, args: &[&str]) {
    let out = link(dir, flavor, args);
    assert!(
        !out.status.success(),
        "bald as {flavor} {args:?} succeeded; the reference linker fails it. stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

const START_STACK: &str = ".globl _start\n_start: ret\n";

/// GNU ld's `-w`/`--no-warnings` is documented as "Do not display
/// any warning or error messages ... This option can be used when it is
/// known that the output binary will not work, but there is still a need to
/// create it." GNU ld 2.42 (and 2.44) exit 0 and write the output for the
/// non-fatal errors it suppresses: an undefined reference, a multiple
/// definition, a DSO's undefined reference, `-z text` with a text
/// relocation. (LLD's `-w` silences warnings only; ld.lld mode is right.)
#[test]
fn gnu_no_warnings_writes_the_output_through_an_undefined_reference() {
    let dir = scratch_dir();
    assemble(&dir, "a", ".globl _start\n_start: call foo\n");
    assert_links(&dir, "ld", &["a.o", "-w", "-o", "out"]);
}

#[test]
fn gnu_no_warnings_writes_the_output_through_a_duplicate_definition() {
    let dir = scratch_dir();
    assemble(&dir, "a", ".globl _start\n_start: ret\n.globl x\nx: ret\n");
    assemble(&dir, "b", ".globl x\nx: ret\n");
    assert_links(&dir, "ld", &["a.o", "b.o", "--no-warnings", "-o", "out"]);
}

/// LLD 23 lists `--warn-execstack` among the GNU options it accepts and ignores
/// (no "unknown argument", no effect), so `ld.lld -z execstack --warn-execstack
/// --fatal-warnings` links silently.
#[test]
fn lld_ignores_warn_execstack() {
    let dir = scratch_dir();
    assemble(&dir, "n", START_STACK);
    assert_links(&dir, "ld.lld", &["n.o", "-z", "execstack", "--warn-execstack", "--fatal-warnings", "-o", "out"]);
}

/// LLD 23 also ignores `--warn-shared-textrel`; with `-z notext` it writes the
/// DT_TEXTREL library without a warning.
#[test]
fn lld_ignores_warn_shared_textrel() {
    let dir = scratch_dir();
    assemble(&dir, "tr", ".globl f\n.text\nf: movabs $g, %rax\n ret\n.data\n.globl g\ng: .quad 0\n");
    assert_links(
        &dir,
        "ld.lld",
        &["tr.o", "-shared", "-z", "notext", "--warn-shared-textrel", "--fatal-warnings", "-o", "out"],
    );
}

/// GNU ld (elflink.c `elf_link_add_object_symbols`) warns
/// "alignment 1 of normal symbol `x' in dd.o is smaller than 8 used by the
/// common definition in c.o" (plus "NOTE: alignment discrepancies can cause
/// real problems") whenever a real definition overrides a COMMON symbol and
/// the definition's section is less aligned than the common. GNU ld 2.42
/// warns without any option, so `--fatal-warnings` fails the link.
#[test]
fn gnu_warns_when_a_definition_is_less_aligned_than_the_common_it_overrides() {
    let dir = scratch_dir();
    assemble(&dir, "s", START_STACK);
    assemble(&dir, "c", ".comm x,8,8\n");
    assemble(&dir, "dd", ".globl x\n.data\nx: .quad 1\n");
    assert_fails(&dir, "ld", &["s.o", "c.o", "dd.o", "--fatal-warnings", "-o", "out"]);
}

/// GNU ld warns "size of symbol `x' changed from 16 in c2.o to 8
/// in d8.o" (plus "NOTE: size discrepancies can cause real problems") when a
/// sized definition replaces an earlier COMMON of a different size (also a
/// DSO definition replacing a COMMON). GNU ld 2.42 warns without any
/// option, so `--fatal-warnings` fails.
#[test]
fn gnu_warns_when_a_definition_changes_the_size_of_a_common() {
    let dir = scratch_dir();
    assemble(&dir, "s", START_STACK);
    assemble(&dir, "c2", ".comm x,16,8\n");
    assemble(&dir, "d8", ".globl x\n.data\n.p2align 3\nx: .quad 1\n.size x,8\n.type x,@object\n");
    assert_fails(&dir, "ld", &["s.o", "c2.o", "d8.o", "--fatal-warnings", "-o", "out"]);
}

/// GCC's g++.dg/lto/odr-6 links a zero-sized C common with a sized C++
/// definition. GNU ld 2.42 and 2.47 treat zero as unknown in either order.
#[test]
fn gnu_common_size_warning_needs_two_known_sizes_and_a_prior_common() {
    let dir = scratch_dir();
    assemble(&dir, "s", START_STACK);
    assemble(&dir, "c0", ".comm x,0,1\n");
    assemble(&dir, "c1", ".comm x,1,1\n");
    assemble(&dir, "c4", ".comm x,4,1\n");
    assemble(&dir, "d", ".globl x\n.data\n.type x,@object\nx: .long 1\n.size x,4\n");
    assert!(link(&dir, "ld", &["d.o", "-shared", "-o", "lib.so"]).status.success());
    for definition in ["d.o", "lib.so"] {
        for (first, second) in [("c0.o", definition), (definition, "c0.o"), (definition, "c1.o")] {
            assert_links(&dir, "ld", &["s.o", first, second, "--fatal-warnings", "-o", "out"]);
        }
        assert_fails(&dir, "ld", &["s.o", "c1.o", definition, "--fatal-warnings", "-o", "out"]);
        // Only the largest common before the definition supplies the old size.
        for (a, b) in [("c1.o", "c4.o"), ("c4.o", "c1.o")] {
            assert_links(&dir, "ld", &["s.o", a, b, definition, "--fatal-warnings", "-o", "out"]);
        }
        // A matching common after the definition cannot suppress its warning.
        assert_fails(&dir, "ld", &["s.o", "c1.o", definition, "c4.o", "--fatal-warnings", "-o", "out"]);
    }
}

/// Zero size leaves the independent alignment check in force. GNU ld uses
/// the actual address in an already linked DSO and the guaranteed alignment
/// for an ordinary relocatable input.
#[test]
fn gnu_common_alignment_uses_the_shared_symbols_address() {
    let dir = scratch_dir();
    assemble(&dir, "s", START_STACK);
    assemble(&dir, "c", ".comm x,0,8\n");
    assemble(&dir, "d", ".globl x\n.data\n.type x,@object\nx: .byte 1\n.size x,1\n");
    assemble(&dir, "u", ".globl x\n.data\n.byte 0\n.type x,@object\nx: .byte 1\n.size x,1\n");
    for name in ["d", "u"] {
        assert!(link(&dir, "ld", &[&format!("{name}.o"), "-shared", "-o", &format!("{name}.so")]).status.success());
    }
    for definition in ["d.o", "d.so", "u.so"] {
        for (first, second) in [("c.o", definition), (definition, "c.o")] {
            let args = ["s.o", first, second, "--fatal-warnings", "-o", "out"];
            if definition == "d.so" {
                assert_links(&dir, "ld", &args);
            } else {
                assert_fails(&dir, "ld", &args);
            }
        }
    }
}

/// A sized, strong `.bss` definition in a shared object is a dynamic
/// common to GNU ld 2.44 (`newdyncommon` in `_bfd_elf_merge_symbol`): it
/// merges with an object's common with no size or alignment warning, while
/// a real definition still warns and adds 2.44's note.
#[test]
fn gnu_dynamic_common_in_a_shared_object_does_not_warn() {
    let dir = scratch_dir();
    assemble(&dir, "s", START_STACK);
    assemble(&dir, "c", ".comm ccom,16,16\n");
    assemble(&dir, "lib", ".globl ccom\n.bss\n.p2align 2\nccom: .zero 4\n.size ccom,4\n.type ccom,@object\n");
    assert!(link(&dir, "ld", &["lib.o", "-shared", "-o", "lib.so"]).status.success());
    assert_links(&dir, "ld", &["s.o", "c.o", "lib.so", "--fatal-warnings", "-o", "out"]);
    assemble(&dir, "c2", ".comm x,16,8\n");
    assemble(&dir, "d8", ".globl x\n.data\n.p2align 3\nx: .quad 1\n.size x,8\n.type x,@object\n");
    let stderr = String::from_utf8(link(&dir, "ld", &["s.o", "c2.o", "d8.o", "-o", "out2"]).stderr).unwrap();
    let size = stderr.find("size of symbol `x' changed").expect(&stderr);
    let note = stderr.find("NOTE: size discrepancies can cause real problems.").expect(&stderr);
    assert!(size < note, "{stderr}");
}

/// A shared object's definition that never meets an object's common draws no
/// size or alignment warning from GNU ld 2.44: a function (ld-elf "Run with
/// libfunc1.so comm1.o", either order), or any definition of a hidden common,
/// which cannot bind to a shared object (PR 14170). The common wins in both.
#[test]
fn gnu_shared_definitions_that_do_not_meet_a_common_do_not_warn() {
    let dir = scratch_dir();
    assemble(&dir, "s", START_STACK);
    assemble(
        &dir,
        "f",
        ".globl foo
.type foo,@function
.text
foo: .zero 11
.size foo,11
",
    );
    assemble(
        &dir,
        "d",
        ".globl foo
.type foo,@object
.data
foo: .quad 1
.size foo,8
",
    );
    for (library, object) in [("libf.so", "f.o"), ("libd.so", "d.o")] {
        assert!(link(&dir, "ld", &[object, "-shared", "-o", library]).status.success());
    }
    assemble(
        &dir,
        "c",
        ".comm foo,4,4
",
    );
    assemble(
        &dir,
        "h",
        ".hidden foo
.comm foo,4,4
",
    );
    for args in [["s.o", "libf.so", "c.o"], ["s.o", "c.o", "libf.so"], ["s.o", "libd.so", "h.o"]] {
        let mut args = args.to_vec();
        args.extend(["--fatal-warnings", "-o", "out"]);
        assert_links(&dir, "ld", &args);
    }
}

/// ld warns that an IFUNC with DT_TEXTREL may crash only when a text
/// relocation names a global IFUNC, as in its `elf_x86_allocate_dynrelocs`.
/// bald warned whenever an output had both a text relocation and any IFUNC
/// (ld-i386/pr19939b), even with the relocation against a plain symbol.
#[test]
fn gnu_ifunc_textrel_warning_needs_a_text_relocation_against_a_global_ifunc() {
    let dir = scratch_dir();
    let ifunc = |name: &str, global: bool, target: &str| {
        let bind = if global { ".globl sel\n" } else { "" };
        assemble(
            &dir,
            name,
            &format!(
                "{bind}.globl plain\n.type sel,@gnu_indirect_function\n.text\nimpl: ret\nsel: lea impl(%rip),%rax\nret\n\
                 plain: ret\nuse: .quad {target}\n"
            ),
        );
    };
    ifunc("g", true, "sel");
    ifunc("l", false, "sel");
    ifunc("p", true, "plain");
    let warning = "GNU indirect functions with DT_TEXTREL may result in a segfault at runtime";
    for (object, warns) in [("g.o", true), ("l.o", false), ("p.o", false)] {
        let out = link(&dir, "ld", &[object, "-shared", "-z", "notext", "-o", "out.so"]);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{object}: {stderr}");
        assert_eq!(stderr.contains(warning), warns, "{object}: {stderr}");
    }
}

/// ld warns about a `-Ttext-segment` that is not a multiple of the maximum
/// page size only for a normally paged image: under -n or -N the segments
/// are not page-aligned anyway, so it stays silent (ld-elf/textaddr7).
#[test]
fn gnu_unaligned_text_segment_warns_only_for_a_paged_image() {
    let dir = scratch_dir();
    assemble(&dir, "s", START_STACK);
    let warning = "address of `text-segment' isn't multiple of maximum page size";
    for (magic, warns) in [(None, true), (Some("-n"), false), (Some("-N"), false)] {
        let mut args = vec!["s.o", "-Ttext-segment=0x10000a0", "-o", "out"];
        args.extend(magic);
        let out = link(&dir, "ld", &args);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{args:?}: {stderr}");
        assert_eq!(stderr.contains(warning), warns, "{args:?}: {stderr}");
    }
}

/// GNU2.44 applies its final fatal-warning policy to ignored -z options.
/// Other parse-time diagnostics keep their own positional behavior.
#[test]
fn gnu_ignored_z_warning_uses_the_final_fatal_warning_policy() {
    let dir = scratch_dir();
    assemble(&dir, "n", START_STACK);
    let mut linkers = vec![bald_as(&dir, "ld")];
    // binutils 2.42 leaves an ignored -z option's warning unfatal.
    let since = |reference: &PathBuf| bald_test_support_base::elf_tools::gnu_ld_since(reference, (2, 44));
    match bald_test_support_elf::elf_script::system_ld_path() {
        Some(reference) if since(&reference) => linkers.push(reference),
        Some(_) => eprintln!("skipping: the GNU reference: system ld predates 2.44"),
        None => {}
    }
    let cases: &[(&[&str], bool)] = &[
        (&["-z", "bogus", "--fatal-warnings"], true),
        (&["--fatal-warnings", "-z", "bogus"], true),
        (&["-z", "bogus", "--fatal-warnings", "--no-fatal-warnings"], false),
        (&["--fatal-warnings", "-z", "bogus", "--no-fatal-warnings"], false),
        (&["-z", "bogus", "--no-fatal-warnings", "--fatal-warnings"], true),
    ];
    for &(options, fatal) in cases {
        for linker in &linkers {
            let output = dir.join("out");
            let _ = std::fs::remove_file(&output);
            let result = uncached_in(linker, &dir).arg("n.o").args(options).args(["-o", "out"]).output().unwrap();
            let stderr = String::from_utf8_lossy(&result.stderr);
            assert_eq!(result.status.success(), !fatal, "{linker:?} {options:?}: {stderr}");
            assert_eq!(output.exists(), !fatal, "{linker:?} {options:?}: output ownership");
            assert!(stderr.contains("bogus"), "{linker:?} {options:?}: {stderr}");
        }
    }
}

/// LLD 23 (`readSymbolOrderingFile`) warns "<file>: duplicate
/// ordered symbol: _start" for a name listed twice in
/// `--symbol-ordering-file` (unless `--no-warn-symbol-ordering`); with
/// `--fatal-warnings` the link fails.
#[test]
fn lld_warns_about_a_duplicate_ordered_symbol() {
    let dir = scratch_dir();
    assemble(&dir, "n", START_STACK);
    std::fs::write(dir.join("o.txt"), "_start\n_start\n").unwrap();
    assert_fails(&dir, "ld.lld", &["n.o", "--symbol-ordering-file=o.txt", "--fatal-warnings", "-o", "out"]);
}

fn object_with_section_type(dir: &Path, flags: &str, sh_type: &str) {
    assemble(dir, "v", &format!("{START_STACK}.section .foo,\"{flags}\",@{sh_type}\n.quad 1\n"));
}

/// LLD 23 refuses an input section whose type is a generic (below SHT_LOOS)
/// type it does not handle, alloc or not: "v.o:(.foo): unknown section type
/// 0x20" (also 0x5 SHT_HASH, 0x6 SHT_DYNAMIC, 0x13, 0x1000, 0x5fffffff), in
/// final links and `-r`, unless `--no-warn-mismatch`.
#[test]
fn lld_refuses_an_unknown_generic_section_type() {
    let dir = scratch_dir();
    object_with_section_type(&dir, "", "0x20");
    assert_fails(&dir, "ld.lld", &["v.o", "-o", "out"]);
    object_with_section_type(&dir, "a", "0x1000");
    assert_fails(&dir, "ld.lld", &["v.o", "-o", "out"]);
}

/// LLD 23's `--no-warn-mismatch` ("Suppress errors for certain unknown section
/// types") lets an allocated SHT_LOUSER-range input link: `ld.lld v.o
/// --no-warn-mismatch` → rc 0.
#[test]
fn lld_no_warn_mismatch_accepts_an_unknown_user_section_type() {
    let dir = scratch_dir();
    object_with_section_type(&dir, "a", "0x80000123");
    assert_links(&dir, "ld.lld", &["v.o", "--no-warn-mismatch", "-o", "out"]);
}

/// GNU ld 2.42 does not take an x86-64 object holding a section
/// of a type BFD does not know outside the OS range (generic 0x20, 0x1000,
/// processor 0x70000123, user 0x80000123) as an elf64-x86-64 input: "unknown
/// architecture of input file `v.o' is incompatible with i386:x86-64
/// output", rc 1, unless `--no-warn-mismatch` (then it links). bald links
/// it silently.
#[test]
fn gnu_refuses_an_unknown_section_type_without_no_warn_mismatch() {
    let dir = scratch_dir();
    object_with_section_type(&dir, "a", "0x1000");
    assert_fails(&dir, "ld", &["v.o", "-o", "out"]);
    object_with_section_type(&dir, "a", "0x80000123");
    assert_fails(&dir, "ld", &["v.o", "-o", "out"]);
}

/// GNU ld and LLD both copy a tool's own section of an application type
/// (SHT_LOUSER and up) that is not allocated.
#[test]
fn an_unallocated_section_of_a_user_type_links() {
    let dir = scratch_dir();
    object_with_section_type(&dir, "", "0x80000123");
    for flavor in ["ld", "ld.lld"] {
        assert_links(&dir, flavor, &["v.o", "-o", "out"]);
        assert_links(&dir, flavor, &["-r", "v.o", "-o", "out"]);
    }
}

/// LLD 23 reports an undefined non-default-visibility symbol
/// ("undefined hidden symbol: foo", "undefined protected symbol: foo") with
/// `errorOrWarn`, so `--noinhibit-exec` makes it a warning and writes the
/// output (rc 0), in executables and `-shared` alike. (GNU ld 2.42 still
/// fails "hidden symbol `foo' isn't defined" under `--noinhibit-exec`; GNU
/// mode is right.) bald as ld.lld fails "hidden symbol `foo` isn't
/// defined" and writes nothing.
#[test]
fn lld_noinhibit_exec_writes_the_output_through_an_undefined_hidden_symbol() {
    let dir = scratch_dir();
    assemble(&dir, "he", ".globl _start\n_start: call foo\n.hidden foo\n");
    assert_links(&dir, "ld.lld", &["he.o", "--noinhibit-exec", "-o", "out"]);
}

/// LLD 23 reports "unknown section type" with `errorOrWarn`, so
/// `--noinhibit-exec` makes it a warning and writes the output (rc 0).
#[test]
fn lld_noinhibit_exec_writes_the_output_through_an_unknown_section_type() {
    let dir = scratch_dir();
    object_with_section_type(&dir, "a", "0x80000123");
    assert_links(&dir, "ld.lld", &["v.o", "--noinhibit-exec", "-o", "out"]);
}

/// LLD 23 reports "TLS attribute mismatch: x" (a COMMON `x` in c.o and a
/// `.tbss` definition in tl.o) with `errorOrWarn`; under `--noinhibit-exec` it
/// is a warning and the output is written (rc 0). (GNU ld 2.42 fails it even
/// with `--noinhibit-exec`; GNU mode is right.)
#[test]
fn lld_noinhibit_exec_writes_the_output_through_a_tls_attribute_mismatch() {
    let dir = scratch_dir();
    assemble(&dir, "s", START_STACK);
    assemble(&dir, "c", ".comm x,8,8\n");
    assemble(&dir, "tl", ".section .tbss,\"awT\",@nobits\n.globl x\nx: .zero 8\n");
    assert_links(&dir, "ld.lld", &["s.o", "c.o", "tl.o", "--noinhibit-exec", "-o", "out"]);
}

/// GNU ld 2.42 and LLD 23 both let `--noinhibit-exec` write the
/// output past an input of the wrong machine: GNU prints "i386 architecture
/// of input file `i3.o' is incompatible with i386:x86-64 output", LLD
/// "warning: i3.o is incompatible with s.o", and both exit 0 with the
/// output written. Only GNU keeps the foreign code in the output.
#[test]
fn noinhibit_exec_writes_the_output_past_an_incompatible_input() {
    let dir = scratch_dir();
    assemble(&dir, "s", START_STACK);
    assemble_for(&dir, "i386-linux-gnu", "i3", ".globl g\ng: ret\n");
    for flavor in ["ld", "ld.lld"] {
        assert_links(&dir, flavor, &["s.o", "i3.o", "--noinhibit-exec", "-o", "out"]);
    }
}

/// Name shards resolve in parallel; the duplicates they find under
/// `--noinhibit-exec` are still reported in one order.
#[test]
fn noinhibit_exec_reports_duplicates_in_the_same_order_every_time() {
    let dir = scratch_dir();
    assemble(&dir, "s", START_STACK);
    let source: String = (0..200).map(|i| format!(".globl d{i:03}\nd{i:03}: nop\n")).collect();
    assemble(&dir, "a", &source);
    assemble(&dir, "b", &source);
    for flavor in ["ld", "ld.lld"] {
        for _ in 0..8 {
            let out = link(&dir, flavor, &["--threads=4", "s.o", "a.o", "b.o", "--noinhibit-exec", "-o", "out"]);
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(out.status.success(), "{flavor}: {err}");
            let names: Vec<&str> = err.lines().filter_map(|line| line.split("duplicate symbol: ").nth(1)).collect();
            assert_eq!(names.len(), 200, "{flavor}: {err}");
            assert!(names.is_sorted(), "{flavor}: {names:?}");
        }
    }
}

/// GNU ld's `--no-warn-mismatch` ("Normally ld will give an error if you try to
/// link together input files that are mismatched for some reason, perhaps
/// because they have been compiled for different processors ... This option
/// tells ld that it should silently permit such possible errors") makes GNU ld
/// 2.42 link an i386 object into an x86-64 output silently (rc 0). LLD 23 still
/// refuses; ld.lld mode is right.
#[test]
fn gnu_no_warn_mismatch_permits_a_mismatched_machine() {
    let dir = scratch_dir();
    assemble(&dir, "s", START_STACK);
    assemble_for(&dir, "i386-linux-gnu", "i3", ".globl g\ng: ret\n");
    assert_links(&dir, "ld", &["s.o", "i3.o", "--no-warn-mismatch", "-o", "out"]);
}

/// CMake's LinkStatic test passes a 32-bit libm.a by path before -lm on
/// multilib Gentoo. LLD 23 checks the members even when no symbol needs them.
#[test]
fn lld_checks_unextracted_archive_targets() {
    let dir = scratch_dir();
    assemble(&dir, "s", START_STACK);
    assemble(&dir, "good", ".globl g\ng: ret\n");
    assemble_for(&dir, "i386-linux-gnu", "bad", ".globl f\nf: ret\n");
    for args in [
        &["crs", "bad.a", "bad.o"][..],
        &["crs", "good.a", "good.o"],
        &["crsT", "thin.a", "bad.o"],
        &["crs", "mixed.a", "good.o", "bad.o"],
    ] {
        Command::new("ar").current_dir(&dir).args(args).checked_output();
    }
    for args in [
        &["s.o", "bad.a"][..],
        &["s.o", "thin.a"],
        &["s.o", "mixed.a"],
        &["mixed.a"],
        &["--threads=1", "s.o", "good.a", "bad.a"],
        &["--threads=8", "s.o", "good.a", "--start-lib", "bad.o", "--end-lib"],
        &["s.o", "--start-lib", "bad.o", "--end-lib"],
        &["-r", "s.o", "bad.a"],
        &["--no-warn-mismatch", "s.o", "bad.a"],
    ] {
        let out = link(&dir, "ld.lld", args);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && err.contains("bad.o") && err.contains("incompatible"), "{args:?}: {err}");
    }
    assert_fails(&dir, "ld.lld", &["bad.a", "s.o"]);
    assert_links(&dir, "ld.lld", &["bad.a", "-o", "out"]);
    assert_links(&dir, "ld.lld", &["s.o", "--start-lib", "good.o", "--end-lib", "-o", "out"]);
    assert_links(&dir, "ld", &["s.o", "bad.a", "-o", "out"]);
    let out = link(&dir, "ld.lld", &["--noinhibit-exec", "s.o", "bad.a", "-o", "out"]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success() && err.contains("bad.o") && err.contains("incompatible"), "{err}");
}

#[test]
fn lld_lazy_target_uses_elf_class_byte_order_and_ir_triple() {
    let dir = scratch_dir();
    assemble(&dir, "s", START_STACK);
    assemble_for(&dir, "x86_64-linux-gnux32", "x32", ".globl g\ng: ret\n");
    assemble_for(&dir, "aarch64-linux-gnu", "little", ".globl a\na: ret\n");
    assemble_for(&dir, "aarch64_be-linux-gnu", "big", ".globl b\nb: ret\n");
    let source = write_fixture(dir.join("ir.c"), "int unused(void) { return 7; }\n");
    Command::new("clang")
        .args(["--target=i386-linux-gnu", "-flto", "-c"])
        .input_output(&source, dir.join("ir.o"))
        .checked_output();
    Command::new("llvm-ar").current_dir(&dir).args(["crs", "ir.a", "ir.o"]).checked_output();
    for (first, member) in [("s.o", "x32.o"), ("little.o", "big.o"), ("s.o", "ir.o")] {
        let out = link(&dir, "ld.lld", &[first, "--start-lib", member, "--end-lib"]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && err.contains(member) && err.contains("incompatible"), "{member}: {err}");
    }
    assert_fails(&dir, "ld.lld", &["s.o", "ir.a"]);
    assert_links(&dir, "ld.lld", &["ir.a", "-o", "out"]);
    assert_eq!(&std::fs::read(dir.join("out")).unwrap()[..6], b"\x7fELF\x01\x01");
}

/// LLD warns and discards incompatible inputs before archive extraction.
/// Its first lazy input still chooses the target, even if never extracted.
#[test]
fn lld_noinhibit_skips_incompatible_inputs_and_preserves_the_selected_machine() {
    let dir = scratch_dir();
    assemble(&dir, "s", START_STACK);
    assemble_for(&dir, "i386-linux-gnu", "i3", ".globl g\ng: ret\n");
    Command::new("ar").current_dir(&dir).args(["crs", "lib.a", "i3.o"]).checked_output();
    write_fixture(dir.join("script"), "OUTPUT_FORMAT(elf32-i386)\n");
    for (args, class, start, g) in [
        (&["s.o", "i3.o"][..], 2, true, false),
        (&["s.o", "lib.a", "-u", "g"], 2, true, false),
        (&["lib.a", "s.o"], 1, false, false),
        (&["lib.a", "s.o", "-u", "g"], 1, false, true),
        (&["--start-lib", "i3.o", "--end-lib", "s.o"], 1, false, false),
        (&["-m", "elf_x86_64", "lib.a"], 2, false, false),
        (&["-m", "elf_i386", "s.o", "i3.o"], 1, false, true),
        (&["-m", "elf_x86_64", "-T", "script", "s.o", "i3.o"], 1, false, true),
    ] {
        let out = uncached_in(bald_as(&dir, "ld.lld"), &dir)
            .args(["--noinhibit-exec", "-o", "out"])
            .args(args)
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success() && err.contains("incompatible"), "{args:?} {err}");
        let path = dir.join("out");
        assert_eq!(std::fs::read(&path).unwrap()[4], class, "{args:?}");
        let nm = Command::new("nm").args(["--defined-only", "-P"]).arg(path).checked_output();
        let names = String::from_utf8_lossy(&nm.stdout);
        let defined = |name| names.lines().any(|line| line.split_whitespace().next() == Some(name));
        assert_eq!((defined("_start"), defined("g")), (start, g), "{args:?} {names}");
    }
}

/// GNU ld 2.42 and 2.47 given no target (no `-m`, target-prefixed name or
/// script) link for their default emulation, elf_x86_64 on an x86-64 host,
/// rather than the first input's: `ld --gc-sections -o conftest conftest.o`
/// on an i386 object (GCC's libstdc++ configure probe) fails "i386
/// architecture of input file `conftest.o' is incompatible with i386:x86-64
/// output", rc 1, and so does `-r`. `-m elf_i386` or an i686 program prefix
/// links it, `--no-warn-mismatch` and `--noinhibit-exec` exit 0, and LLD 23
/// takes the target from the input.
#[cfg(target_arch = "x86_64")]
#[test]
fn gnu_default_emulation_refuses_a_lone_i386_input() {
    let dir = scratch_dir();
    assemble_for(&dir, "i386-linux-gnu", "conftest", ".globl main\nmain: ret\n");
    for extra in [&["--gc-sections"][..], &["-r"]] {
        let out = link(&dir, "ld", &[extra, &["-o", "out", "conftest.o"]].concat());
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "bald as ld {extra:?} linked a lone i386 input: {stderr}");
        assert!(
            stderr.contains("i386 architecture of input file `conftest.o' is incompatible with i386:x86-64 output"),
            "{stderr}"
        );
    }
    for args in [&["-m", "elf_i386"][..], &["--no-warn-mismatch"], &["--noinhibit-exec"]] {
        assert_links(&dir, "ld", &[args, &["conftest.o", "-o", "out"]].concat());
    }
    assert_links(&dir, "i686-linux-gnu-ld.bfd", &["conftest.o", "-o", "out"]);
    assert_links(&dir, "ld.lld", &["conftest.o", "-o", "out"]);
}

/// LLD 23 reports "section type mismatch for .xx" (an OS-specific type next to
/// SHT_PROGBITS) with `errorOrWarn`; `--noinhibit-exec` makes it a warning and
/// the output is written (rc 0).
#[test]
fn lld_noinhibit_exec_writes_the_output_through_a_section_type_mismatch() {
    let dir = scratch_dir();
    assemble(&dir, "s", START_STACK);
    assemble(&dir, "y1", ".section .xx,\"a\",@0x6fffff00\n.quad 1\n");
    assemble(&dir, "y2", ".section .xx,\"a\",@progbits\n.quad 2\n");
    assert_links(&dir, "ld.lld", &["s.o", "y1.o", "y2.o", "--noinhibit-exec", "-o", "out"]);
}

/// LLD 23 drops each `.note.GNU-stack` before it compares section types, so
/// one with an OS-specific type may stand beside an ordinary one.
#[test]
fn lld_accepts_a_stack_note_of_an_unusual_type() {
    let dir = scratch_dir();
    assemble(&dir, "s", START_STACK);
    let note = ".section .note.GNU-stack,\"\",@0x6fffff00\n.quad 1\n";
    llvm_mc_file(&dir, "x86_64-linux-gnu", &[], "n", note);
    std::fs::write(dir.join("s.ld"), "SECTIONS { .text : { *(.text) } .note.GNU-stack : { *(.note.GNU-stack) } }")
        .unwrap();
    for args in [&[][..], &["-r"], &["-T", "s.ld"]] {
        assert_links(&dir, "ld.lld", &[args, &["s.o", "n.o", "-o", "out"]].concat());
    }
}

/// LLD 23 reports "version script assignment of 'V1' to symbol 'nothere'
/// failed: symbol not defined" with `errorOrWarn`; under `--noinhibit-exec` it
/// is a warning and the library is written (rc 0).
#[test]
fn lld_noinhibit_exec_writes_the_output_through_an_undefined_version_script_symbol() {
    let dir = scratch_dir();
    assemble(&dir, "f", ".globl f\nf: ret\n");
    std::fs::write(dir.join("v.map"), "V1 { global: f; nothere; local: *; };\n").unwrap();
    assert_links(&dir, "ld.lld", &["-shared", "f.o", "--version-script", "v.map", "--noinhibit-exec", "-o", "out"]);
}

/// LLD 23 counts each undefined version-script name against `--error-limit`
/// (20 by default), then says "too many errors emitted, stopping now".
#[test]
fn lld_error_limit_trims_undefined_version_script_symbols() {
    let dir = scratch_dir();
    assemble(&dir, "f", ".globl f\nf: ret\n");
    let names: String = (0..25).map(|i| format!("n{i}; ")).collect();
    std::fs::write(dir.join("v.map"), format!("V1 {{ global: {names}}};\n")).unwrap();
    for (limit, shown) in [(None, 20), (Some("--error-limit=2"), 2), (Some("--error-limit=0"), 25)] {
        let out = link(
            &dir,
            "ld.lld",
            &[&["-shared", "f.o", "--version-script", "v.map", "-o", "out"][..], limit.as_slice()].concat(),
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{limit:?}: {stderr}");
        assert_eq!(stderr.matches("failed: symbol not defined").count(), shown, "{limit:?}: {stderr}");
        assert_eq!(stderr.contains("too many errors emitted"), shown < 25, "{limit:?}: {stderr}");
    }
    // So does each definition `.symver` puts in a version no script declares.
    let source: String =
        (0..25).map(|i| format!(".globl x{i}_impl\nx{i}_impl: ret\n.symver x{i}_impl, x{i}@NOPE\n")).collect();
    assemble(&dir, "u", &source);
    for (limit, shown) in [(None, 20), (Some("--error-limit=2"), 2), (Some("--error-limit=0"), 25)] {
        let out = link(&dir, "ld.lld", &[&["-shared", "u.o", "-o", "out"][..], limit.as_slice()].concat());
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{limit:?}: {stderr}");
        assert_eq!(stderr.matches("has undefined version NOPE").count(), shown, "{limit:?}: {stderr}");
        assert_eq!(stderr.contains("too many errors emitted"), shown < 25, "{limit:?}: {stderr}");
    }
}

/// GNU ld 2.42 `--warn-common` also reports a COMMON meeting a shared library's
/// definition: "libd8.so: warning: definition of `x' overriding common from
/// c2.o" (common first) and "c2.o: warning: common of `x' overridden by
/// definition from libd8.so" (library first).
#[test]
fn gnu_warn_common_reports_a_common_meeting_a_shared_definition() {
    let dir = scratch_dir();
    assemble(&dir, "s", START_STACK);
    assemble(&dir, "c2", ".comm x,16,8\n");
    assemble(&dir, "d8", ".globl x\n.data\n.p2align 3\nx: .quad 1\n.size x,8\n.type x,@object\n");
    linked_library(&dir, "d8.o", "libd8.so");
    assert_fails(&dir, "ld", &["s.o", "c2.o", "./libd8.so", "--warn-common", "--fatal-warnings", "-o", "out"]);
    assert_fails(&dir, "ld", &["s.o", "./libd8.so", "c2.o", "--warn-common", "--fatal-warnings", "-o", "out"]);
}

fn linked_library(dir: &Path, object: &str, library: &str) {
    let out = link(dir, "ld", &["-shared", object, "-o", library]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
}

/// LLD 23 (`Symbol::shouldReplace`) warns "common x is overridden" under
/// `--warn-common` whenever a definition meets an existing COMMON, even a weak
/// one that then loses to the common. (GNU ld is silent here; GNU mode is
/// right.)
#[test]
fn lld_warn_common_reports_a_weak_definition_meeting_a_common() {
    let dir = scratch_dir();
    assemble(&dir, "s", START_STACK);
    assemble(&dir, "c2", ".comm x,16,8\n");
    assemble(&dir, "wk", ".weak x\n.data\n.p2align 3\nx: .quad 1\n.size x,8\n.type x,@object\n");
    assert_fails(&dir, "ld.lld", &["s.o", "c2.o", "wk.o", "--warn-common", "--fatal-warnings", "-o", "out"]);
}

/// GNU ld 2.42 warns "<output> has a LOAD segment with RWX permissions" by
/// default for script layouts too: `-T x.ld` with `SECTIONS { .text : {
/// *(.text) } .data : { *(.data) } }` (one RWE LOAD), also with a `PHDRS`
/// command, `-shared`, and on aarch64/riscv64 GNU ld. So `--fatal-warnings`
/// fails such a link.
#[test]
fn gnu_warns_about_an_rwx_segment_from_a_linker_script() {
    let dir = scratch_dir();
    assemble(&dir, "a", ".globl _start\n_start: ret\n.data\n.quad 2\n");
    std::fs::write(dir.join("x.ld"), "SECTIONS { .text : { *(.text) } .data : { *(.data) } }\n").unwrap();
    assert_fails(&dir, "ld", &["a.o", "-T", "x.ld", "--fatal-warnings", "-o", "out"]);
}

/// GNU ld 2.42 warns "section `.bss' type changed to PROGBITS"
/// when a script data statement (`LONG(0)`) gives a NOBITS output section
/// contents. bald converts the section the same way but says nothing.
#[test]
fn gnu_warns_when_a_data_statement_turns_bss_into_progbits() {
    let dir = scratch_dir();
    assemble(&dir, "a", ".globl _start\n_start: ret\n.bss\n.zero 8\n");
    std::fs::write(dir.join("x.ld"), "SECTIONS { .text : { *(.text) } .bss : { *(.bss) LONG(0) } }\n").unwrap();
    assert_fails(&dir, "ld", &["a.o", "-T", "x.ld", "--no-warn-rwx-segments", "--fatal-warnings", "-o", "out"]);
}

/// GNU ld 2.42 refuses a PC-relative code reference to an undefined weak symbol
/// in a PIE whether or not any shared library is linked: x86-64 `lea w(%rip)` →
/// "relocation R_X86_64_PC32 against undefined symbol `w' can not be used when
/// making a PIE object; recompile with -fPIE" (also with `-z
/// nodynamic-undefined-weak`, `--no-dynamic-linker`); AArch64 `adrp x0, w` →
/// "relocation R_AARCH64_ADR_PREL_PG_HI21 against symbol `w' which may bind
/// externally can not be used when making a shared object".
#[test]
fn gnu_pie_refuses_pc_relative_code_reference_to_undefined_weak_without_shared_inputs() {
    let dir = scratch_dir();
    assemble(&dir, "xw", ".globl _start\n_start: lea w(%rip), %rax\n.weak w\n");
    assert_fails(&dir, "ld", &["xw.o", "-pie", "-o", "out"]);
    assemble_for(&dir, "aarch64-linux-gnu", "aw", ".globl _start\n_start: adrp x0, w\n add x0, x0, :lo12:w\n.weak w\n");
    assert_fails(&dir, "ld", &["aw.o", "-pie", "-o", "out"]);
}

/// LLD 23 unlinks the existing output file when it opens the new one
/// (`Writer::openFile` → `unlinkAsync`), after layout and before relocations
/// are applied. An error found while writing (a relocation out of range)
/// therefore leaves no output at all; only errors found before that
/// (undefined/duplicate symbols) keep the previous file. (GNU mode removes it,
/// as GNU ld does.)
#[test]
fn lld_write_time_error_removes_the_previous_output() {
    let dir = scratch_dir();
    assemble(&dir, "ov", ".globl _start\n_start: movl $big, %eax\n");
    std::fs::write(dir.join("out"), "old").unwrap();
    let out = link(&dir, "ld.lld", &["ov.o", "--defsym", "big=0x100000000", "-o", "out"]);
    assert!(!out.status.success(), "the link must fail: {}", String::from_utf8_lossy(&out.stderr));
    assert!(!dir.join("out").exists(), "LLD 23 has unlinked the previous output by the time the overflow is found");
}

/// GNU ld 2.42 gives "warning: fn.o: missing .note.GNU-stack section implies
/// executable stack" (and the deprecation NOTE) in a relocatable link too, when
/// another input has a `.note.GNU-stack`; the `-r` output's note becomes `X` in
/// both linkers.
#[test]
fn gnu_relocatable_link_warns_about_a_missing_stack_note() {
    let dir = scratch_dir();
    assemble(&dir, "s", START_STACK);
    let src = write_fixture(dir.join("fn.s"), ".globl f\nf: ret\n");
    Command::new("llvm-mc")
        .args(["-filetype=obj", "-triple", "x86_64-linux-gnu"])
        .input_output(&src, dir.join("fn.o"))
        .checked_output();
    assert_fails(&dir, "ld", &["-r", "s.o", "fn.o", "--fatal-warnings", "-o", "out"]);
}

/// GNU ld 2.42 reports `--orphan-handling=error` orphans ("error: unplaced
/// orphan section `.foo' from `a.o'") as non-fatal errors, so
/// `--noinhibit-exec` writes the output and exits 0 (built-in layout and `-T`
/// scripts alike). (LLD 23 still fails with a script; ld.lld mode is right.)
#[test]
fn gnu_noinhibit_exec_writes_the_output_through_orphan_handling_error() {
    let dir = scratch_dir();
    assemble(&dir, "a", ".globl _start\n_start: ret\n.section .foo,\"a\"\n.quad 1\n");
    assert_links(&dir, "ld", &["a.o", "--orphan-handling=error", "--noinhibit-exec", "-o", "out"]);
}
