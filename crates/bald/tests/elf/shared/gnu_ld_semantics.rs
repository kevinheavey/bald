use super::*;
use bald_test_support_drivers::command_in;
use bald_test_support_dynamic::driver::with_bald_in_dir;

/// Keep failed links available for diagnostic checks.
fn try_gcc(t: &TestDir, args: &[&str]) -> Output {
    with_bald("gcc", t).current_dir(t.dir.path()).args(args).output().unwrap()
}

fn run_here(t: &TestDir, program: &str) -> String {
    Command::new(t.path(program)).current_dir(t.dir.path()).env("LD_LIBRARY_PATH", t.dir.path()).checked_stdout()
}

#[test]
fn gnu_export_nominations_match_across_worker_counts() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host() && glibc_static_available());
    let t = TestDir::new();
    for name in ["one", "two"] {
        t.write(
            &format!("{name}.c"),
            format!(
                "extern int keep, duplicate; extern int absent(void) __attribute__((weak));\n\
                 int live_{name}(void) {{ return keep + duplicate + (absent ? absent() : 0); }}\n"
            ),
        );
        command_in("gcc", t.dir.path())
            .args(["-shared", "-fPIC", &format!("{name}.c"), "-o", &format!("lib{name}.so")])
            .checked_as("build duplicate DSO nominations");
    }
    t.write("drop.c", "extern int discard; int unused(void) { return discard; }\n");
    command_in("gcc", t.dir.path())
        .args(["-shared", "-fPIC", "drop.c", "-o", "libdrop.so"])
        .checked_as("build dropped DSO nomination");
    t.write(
        "main.c",
        "int keep_impl = 19; __asm__(\".symver keep_impl,keep@@V1\");\n\
         int duplicate = 23, discard = 99; int live_one(void); int live_two(void);\n\
         int main(void) { return live_one() != 42 || live_two() != 42; }\n",
    );
    t.write("versions.map", "V1 { };\n");
    Command::new("gcc").current_dir(t.dir.path()).args(["-c", "main.c", "-o", "main.o"]).checked_as("main object");
    let mut expected = None;
    for threads in ["--threads=1", "--threads=2"] {
        personality_driver(&t, "gcc", false)
            .env("BALD_CACHE", "0")
            .current_dir(t.dir.path())
            .args([
                "main.o",
                "-Wl,--as-needed",
                "./libone.so",
                "./libtwo.so",
                "./libdrop.so",
                "-Wl,--version-script=versions.map",
                &format!("-Wl,--no-fork,{threads}"),
                "-o",
                "nominations",
            ])
            .checked_as("GNU nominations across worker counts");
        let image = t.path("nominations");
        let symbols = readelf_stdout(&["--dyn-syms", "-W"], &image);
        assert!(dynsym_defines(&symbols, "keep@@V1"), "{symbols}");
        assert!(dynsym_defines(&symbols, "duplicate"), "{symbols}");
        assert!(!dynsym_defines(&symbols, "discard"), "{symbols}");
        assert!(!readelf_stdout(&["-d"], &image).contains("libdrop.so"));
        assert_eq!(run_here(&t, "nominations"), "");
        let bytes = std::fs::read(image).unwrap();
        if let Some(expected) = &expected {
            assert_eq!(expected, &bytes);
        } else {
            expected = Some(bytes);
        }
    }
}

#[test]
fn preinit_arrays_run_in_executables_and_are_refused_in_libraries() {
    // DT_PREINIT_ARRAY runs before the program's constructors; a shared
    // library may not have one (GNU ld's error).
    let Some(t) = TestDir::x86_64() else { return };
    t.write(
        "p.c",
        "#include <stdio.h>\nstatic int seen;\nstatic void pre(void) { seen = 7; }\n\
         void (*const pre_array[])(void) __attribute__((section(\".preinit_array\"), used)) = { pre };\n\
         int main(void) { printf(\"%d\\n\", seen); return 0; }\n",
    );
    with_bald_in_dir(&t, "gcc", &["-O1", "p.c", "-o", "p"]);
    assert_eq!(run_here(&t, "p"), "7\n");
    with_bald_in_dir(&t, "gcc", &["-O1", "-static", "p.c", "-o", "ps"]);
    assert_eq!(run_here(&t, "ps"), "7\n");
    let refused = try_gcc(&t, &["-O1", "-fPIC", "-shared", "p.c", "-o", "libp.so"]);
    assert!(
        String::from_utf8_lossy(&refused.stderr).contains(".preinit_array section is not allowed in DSO"),
        "{refused:?}"
    );
}

#[test]
fn a_shared_librarys_undefined_reference_extracts_archive_members() {
    // GNU ld pulls in the archive member that defines what a shared library
    // on the command line needs, and exports it for the library to bind.
    let Some(t) = TestDir::x86_64() else { return };
    t.write("dl.c", "int helper(void);\nint lib_fn(void) { return helper(); }\n");
    t.write("hp.c", "int helper(void) { return 42; }\n");
    t.write(
        "mn.c",
        "#include <stdio.h>\nint lib_fn(void);\nint main(void) { printf(\"%d\\n\", lib_fn()); return 0; }\n",
    );
    with_bald_in_dir(&t, "gcc", &["-fPIC", "-c", "dl.c", "hp.c", "mn.c"]);
    with_bald_in_dir(&t, "gcc", &["-shared", "dl.o", "-o", "libdl1.so"]);
    Command::new("ar").current_dir(t.dir.path()).args(["rcs", "libhp.a", "hp.o"]).checked_output();
    with_bald_in_dir(&t, "gcc", &["mn.o", "./libdl1.so", "libhp.a", "-o", "mn"]);
    assert_eq!(run_here(&t, "mn"), "42\n");
    assert!(dynsym_defines(&readelf_stdout(&["--dyn-syms", "-W"], &t.path("mn")), "helper"));
}

#[test]
fn an_unneeded_as_needed_librarys_references_extract_nothing() {
    // GNU ld drops an --as-needed library nothing before it needs, and its
    // undefined references with it: they pull in no archive member, which
    // could then need the dropped library (q0 calls the library's q2). A
    // library something needs, directly or through a member extracted
    // before it, keeps extracting what it references.
    let Some(t) = TestDir::x86_64() else { return };
    t.write("l.c", "int q0(void);\nint q2(void) { return 2; }\nint l(void) { return q0(); }\n");
    t.write("a.c", "int q2(void);\nint q0(void) { return q2(); }\n");
    t.write("f.c", "int l(void);\nint foo(void) { return l(); }\n");
    t.write("m.c", "int main(void) { return 0; }\n");
    t.write("ml.c", "int l(void);\nint main(void) { return l(); }\n");
    t.write("mf.c", "int foo(void);\nint main(void) { return foo(); }\n");
    with_bald_in_dir(&t, "gcc", &["-fPIC", "-c", "l.c", "a.c", "f.c", "m.c", "ml.c", "mf.c"]);
    with_bald_in_dir(&t, "gcc", &["-shared", "l.o", "-o", "libl.so"]);
    for (archive, member) in [("liba.a", "a.o"), ("libf.a", "f.o")] {
        Command::new("ar").current_dir(t.dir.path()).args(["rcs", archive, member]).checked_output();
    }
    for (main, expected) in [("m.o", 0), ("ml.o", 2), ("mf.o", 2)] {
        let mut args = vec![main];
        if main == "mf.o" {
            args.push("libf.a");
        }
        args.extend(["-Wl,--as-needed", "-L.", "-ll", "-Wl,--no-as-needed", "liba.a", "-o", "prog"]);
        with_bald_in_dir(&t, "gcc", &args);
        let output = Command::new(t.path("prog")).env("LD_LIBRARY_PATH", t.dir.path()).output().unwrap();
        assert_eq!(output.status.code(), Some(expected), "{main}");
        let needed = readelf_stdout(&["-d", "-W"], &t.path("prog")).contains("[libl.so]");
        assert_eq!(needed, expected != 0, "{main}");
    }
}

#[test]
fn a_kept_librarys_reference_keeps_a_later_as_needed_library() {
    // GNU ld keeps an --as-needed library that a library it keeps needs
    // (libA calls libB's b without a DT_NEEDED on it), and libB's own
    // references then extract archive members (z from libz.a).
    let Some(t) = TestDir::x86_64() else { return };
    t.write("a.c", "int b(void);\nint a(void) { return b() + 1; }\n");
    t.write("b.c", "int z(void);\nint b(void) { return z() + 1; }\n");
    t.write("z.c", "int z(void) { return 40; }\n");
    t.write("m.c", "int a(void);\nint main(void) { return a(); }\n");
    with_bald_in_dir(&t, "gcc", &["-fPIC", "-c", "a.c", "b.c", "z.c", "m.c"]);
    with_bald_in_dir(&t, "gcc", &["-shared", "a.o", "-o", "libA.so"]);
    with_bald_in_dir(&t, "gcc", &["-shared", "b.o", "-o", "libB.so"]);
    Command::new("ar").current_dir(t.dir.path()).args(["rcs", "libz.a", "z.o"]).checked_output();
    with_bald_in_dir(
        &t,
        "gcc",
        &["m.o", "-L.", "-Wl,--as-needed", "-lA", "-lB", "libz.a", "-Wl,--no-as-needed", "-o", "prog"],
    );
    let output = Command::new(t.path("prog")).env("LD_LIBRARY_PATH", t.dir.path()).output().unwrap();
    assert_eq!(output.status.code(), Some(42));
    let dynamic = readelf_stdout(&["-d", "-W"], &t.path("prog"));
    assert!(dynamic.contains("[libA.so]") && dynamic.contains("[libB.so]"));
}

#[test]
fn a_shared_definition_read_before_a_reference_keeps_an_earlier_archive_out() {
    // GNU ld scans an archive only at its position, and lld lets a shared
    // definition replace an archive's lazy one: a reference read after the
    // library binds to it. A versioned need of a library (`helper@V1`) asks
    // for a versioned definition, so it extracts no plain archive member.
    // (GNU ld drops an unneeded --as-needed library's definitions, so the
    // libraries here are linked unconditionally.)
    let Some(t) = TestDir::x86_64() else { return };
    t.write("v.map", "V1 { global: helper; local: *; };\n");
    t.write("dso.c", "int helper(void) { return 1; }\n");
    t.write("hp.c", "int helper(void) { return 2; }\n");
    t.write("user.c", "int helper(void);\nint lib_fn(void) { return helper(); }\n");
    t.write(
        "mn.c",
        "#include <stdio.h>\nint helper(void);\nint main(void) { printf(\"%d\\n\", helper()); return 0; }\n",
    );
    t.write("mu.c", "int lib_fn(void);\nint main(void) { return lib_fn(); }\n");
    with_bald_in_dir(&t, "gcc", &["-fPIC", "-c", "dso.c", "hp.c", "user.c", "mn.c", "mu.c"]);
    with_bald_in_dir(&t, "gcc", &["-shared", "dso.o", "-o", "libplain.so"]);
    with_bald_in_dir(&t, "gcc", &["-shared", "dso.o", "-Wl,--version-script=v.map", "-o", "libver.so"]);
    with_bald_in_dir(&t, "gcc", &["-shared", "user.o", "./libver.so", "-o", "libuser.so"]);
    Command::new("ar").current_dir(t.dir.path()).args(["rcs", "libhp.a", "hp.o"]).checked_output();
    with_bald_in_dir(&t, "gcc", &["-Wl,--no-as-needed", "libhp.a", "./libplain.so", "mn.o", "-o", "after"]);
    assert_eq!(run_here(&t, "after"), "1\n");
    // Read before the library, the reference still extracts the member.
    with_bald_in_dir(&t, "gcc", &["-Wl,--no-as-needed", "mn.o", "libhp.a", "./libplain.so", "-o", "before"]);
    assert_eq!(run_here(&t, "before"), "2\n");
    // A reference first discovered inside an extracted member obeys the
    // same rule; resolving only the initial objects misses this case.
    Command::new("ar").current_dir(t.dir.path()).args(["rcs", "libuser.a", "user.o"]).checked_output();
    t.write(
        "ma.c",
        "#include <stdio.h>\nint lib_fn(void);\nint main(void) { printf(\"%d\\n\", lib_fn()); return 0; }\n",
    );
    with_bald_in_dir(&t, "gcc", &["-c", "ma.c"]);
    for (order, expected) in [
        (["libhp.a", "./libplain.so", "ma.o", "libuser.a"], "1\n"),
        (["ma.o", "libuser.a", "libhp.a", "./libplain.so"], "2\n"),
    ] {
        let mut args = vec!["-Wl,--no-as-needed"];
        args.extend(order);
        args.extend(["-o", "transitive"]);
        with_bald_in_dir(&t, "gcc", &args);
        assert_eq!(run_here(&t, "transitive"), expected, "{order:?}");
    }
    with_bald_in_dir(&t, "gcc", &["mu.o", "./libuser.so", "libhp.a", "./libver.so", "-o", "versioned"]);
    let symbols = readelf_stdout(&["--syms", "-W"], &t.path("versioned"));
    assert!(!symbols.lines().any(|line| line.ends_with(" helper") && !line.contains(" UND ")), "{symbols}");
}

#[test]
fn a_reference_no_later_archive_provides_binds_to_a_later_shared_definition() {
    // libb.a's bar is read after libf1.a, the only archive providing foo:
    // GNU ld scans on and binds foo to libfs.so's definition, which makes
    // an --as-needed libfs.so needed. lld's fallback, the first provider
    // on the command line, is not taken, so --warn-backrefs is quiet.
    let Some(t) = TestDir::x86_64() else { return };
    t.write("f1.c", "int foo(void) { return 1; }\n");
    t.write("fs.c", "int foo(void) { return 7; }\n");
    t.write("b.c", "int foo(void);\nint bar(void) { return foo(); }\n");
    t.write("m.c", "int bar(void);\nint main(void) { return bar(); }\n");
    with_bald_in_dir(&t, "gcc", &["-fPIC", "-c", "f1.c", "fs.c", "b.c", "m.c"]);
    with_bald_in_dir(&t, "gcc", &["-shared", "fs.o", "-o", "libfs.so"]);
    for (archive, member) in [("libf1.a", "f1.o"), ("libb.a", "b.o")] {
        Command::new("ar").current_dir(t.dir.path()).args(["rcs", archive, member]).checked_output();
    }
    for as_needed in ["-Wl,--no-as-needed", "-Wl,--as-needed"] {
        let args = ["-Wl,--warn-backrefs", "m.o", "libf1.a", "libb.a", "-L.", as_needed, "-lfs", "-o", "prog"];
        let out = with_bald_in_dir(&t, "gcc", &args);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!stderr.contains("backward reference"), "{stderr}");
        let output = Command::new(t.path("prog")).env("LD_LIBRARY_PATH", t.dir.path()).output().unwrap();
        assert_eq!(output.status.code(), Some(7), "{as_needed}");
        let dynamic = readelf_stdout(&["-d", "-W"], &t.path("prog"));
        assert!(dynamic.contains("[libfs.so]"), "{as_needed}: {dynamic}");
    }
}

#[test]
fn a_hidden_reference_extracts_a_member_despite_an_earlier_shared_definition() {
    // A hidden reference needs a definition in the output itself, so a
    // shared library read before the archive does not satisfy it: GNU ld
    // and lld extract the member, which the reference then binds to.
    let Some(t) = TestDir::x86_64() else { return };
    t.write("dso.c", "int helper(void) { return 1; }\n");
    t.write("hp.c", "int helper(void) { return 2; }\n");
    t.write(
        "mn.c",
        "#include <stdio.h>\n__attribute__((visibility(\"hidden\"))) int helper(void);\n\
         int main(void) { printf(\"%d\\n\", helper()); return 0; }\n",
    );
    with_bald_in_dir(&t, "gcc", &["-fPIC", "-c", "dso.c", "hp.c", "mn.c"]);
    with_bald_in_dir(&t, "gcc", &["-shared", "dso.o", "-o", "libplain.so"]);
    Command::new("ar").current_dir(t.dir.path()).args(["rcs", "libhp.a", "hp.o"]).checked_output();
    with_bald_in_dir(&t, "gcc", &["-Wl,--no-as-needed", "mn.o", "./libplain.so", "libhp.a", "-o", "hidden"]);
    assert_eq!(run_here(&t, "hidden"), "2\n");
}

#[test]
fn a_members_hidden_reference_extracts_a_member_despite_an_earlier_shared_definition() {
    // The same for an archive member's hidden reference: GNU ld and lld
    // extract the member defining the name rather than letting the shared
    // library's definition satisfy it.
    let Some(t) = TestDir::x86_64() else { return };
    t.write("dso.c", "int helper(void) { return 1; }\n");
    t.write("hp.c", "int helper(void) { return 2; }\n");
    t.write(
        "user.c",
        "__attribute__((visibility(\"hidden\"))) int helper(void);\n\
         int use_helper(void) { return helper(); }\n",
    );
    t.write(
        "mn.c",
        "#include <stdio.h>\nint use_helper(void);\n\
         int main(void) { printf(\"%d\\n\", use_helper()); return 0; }\n",
    );
    with_bald_in_dir(&t, "gcc", &["-fPIC", "-c", "dso.c", "hp.c", "user.c", "mn.c"]);
    with_bald_in_dir(&t, "gcc", &["-shared", "dso.o", "-o", "libplain.so"]);
    Command::new("ar").current_dir(t.dir.path()).args(["rcs", "libhp.a", "user.o", "hp.o"]).checked_output();
    with_bald_in_dir(&t, "gcc", &["-Wl,--no-as-needed", "mn.o", "./libplain.so", "libhp.a", "-o", "hidden"]);
    assert_eq!(run_here(&t, "hidden"), "2\n");
}

#[test]
fn function_pointers_in_data_stay_symbolic_so_protected_functions_compare_equal() {
    // A PIE's pointer in writable data to a library's protected function is
    // a symbolic dynamic relocation, as in GNU ld, not a canonical PLT entry
    // (the library binds its protected functions locally, so a canonical
    // entry would break pointer equality). A call-only import gets a plain
    // PLT entry: no address in the executable's symbol table.
    let Some(t) = TestDir::x86_64() else { return };
    t.write(
        "lib.c",
        "__attribute__((visibility(\"protected\"))) int prot(void) { return 5; }\n\
         int called(void) { return 6; }\n\
         void *prot_address(void) { return prot; }\n",
    );
    t.write(
        "main.c",
        "#include <stdio.h>\nint prot(void); int called(void); void *prot_address(void);\n\
         int (*ptr)(void) = prot;\n\
         int main(void) { printf(\"%d %d %d\\n\", (void *)ptr == prot_address(), ptr(), called()); return 0; }\n",
    );
    with_bald_in_dir(&t, "gcc", &["-O1", "-fPIC", "-shared", "lib.c", "-o", "libprot.so"]);
    with_bald_in_dir(&t, "gcc", &["-O1", "-pie", "-fPIE", "main.c", "-L.", "-lprot", "-o", "m"]);
    assert_eq!(run_here(&t, "m"), "1 5 6\n");
    let symbols = readelf_stdout(&["--dyn-syms", "-W"], &t.path("m"));
    for name in [" prot", " called"] {
        let line = symbols.lines().find(|l| l.ends_with(name)).unwrap();
        assert!(line.contains("0000000000000000"), "{name} has a canonical address: {line}");
    }
}

fn dynamic_tag(dynamic: &str, tag: &str) -> Option<u64> {
    let line = dynamic.lines().find(|l| l.contains(tag))?;
    let value = line.split_whitespace().last()?;
    u64::from_str_radix(value.trim_start_matches("0x"), 16).ok()
}

#[test]
fn mark_plt_tags_the_plt_and_names_each_entry_in_its_jump_slot() {
    // `-z mark-plt` (GNU ld, binutils 2.41) gives the loader what it needs to
    // rewrite PLT entries into direct branches: DT_X86_64_PLT/PLTSZ/PLTENT,
    // each JUMP_SLOT's addend set to its entry (past the `endbr64` of an IBT
    // entry), and a GLIBC_2.36 requirement on libc so an older loader, which
    // would add those addends to the target, refuses the object.
    let Some(t) = TestDir::x86_64() else { return };
    t.write(
        "m.c",
        "#include <stdio.h>\n#include <stdlib.h>\n\
         int main(void) { printf(\"%d\\n\", abs(-4)); return 0; }\n",
    );
    for (flags, ibt) in [(&["-fcf-protection=none"][..], false), (&["-fcf-protection", "-Wl,-z,ibt"][..], true)] {
        let mut args = flags.to_vec();
        args.extend(["-O0", "-fno-builtin", "m.c", "-Wl,-z,mark-plt", "-o", "m"]);
        with_bald_in_dir(&t, "gcc", &args);
        assert_eq!(run_here(&t, "m"), "4\n");
        let dynamic = readelf_stdout(&["-dW"], &t.path("m"));
        let plt = dynamic_tag(&dynamic, "(DT_X86_64_PLT)").expect("DT_X86_64_PLT");
        let size = dynamic_tag(&dynamic, "(DT_X86_64_PLTSZ)").expect("DT_X86_64_PLTSZ");
        assert_eq!(dynamic_tag(&dynamic, "(DT_X86_64_PLTENT)"), Some(16));
        let relocations = readelf_stdout(&["-rW"], &t.path("m"));
        let slots: Vec<u64> = relocations
            .lines()
            .filter(|l| l.contains("R_X86_64_JUMP_SLOT"))
            .map(|l| u64::from_str_radix(l.rsplit(" + ").next().unwrap(), 16).unwrap())
            .collect();
        assert!(!slots.is_empty(), "{relocations}");
        for addend in slots {
            assert!((plt..plt + size).contains(&addend), "{addend:#x}");
            assert_eq!(addend % 16, if ibt { 4 } else { 0 }, "{addend:#x}");
        }
        let versions = readelf_stdout(&["-VW"], &t.path("m"));
        assert!(versions.contains("GLIBC_2.36"), "{versions}");
    }
}

#[test]
fn a_protected_variable_in_a_library_cannot_be_copied() {
    // A copy relocation would leave the library using its own copy of a
    // protected variable: GNU ld refuses, and glibc's configure probes it.
    let Some(t) = TestDir::x86_64() else { return };
    t.write("lib.c", "__attribute__((visibility(\"protected\"))) int pv = 3;\n");
    t.write("main.c", "extern int pv;\nint main(void) { return pv; }\n");
    with_bald_in_dir(&t, "gcc", &["-fPIC", "-shared", "lib.c", "-o", "libpv.so"]);
    let refused = try_gcc(&t, &["-fno-pic", "-no-pie", "main.c", "-L.", "-lpv", "-o", "m"]);
    assert!(!refused.status.success());
    assert!(
        String::from_utf8_lossy(&refused.stderr).contains("copy relocation against non-copyable protected symbol `pv'"),
        "{refused:?}"
    );
}

#[test]
fn z_defs_allows_weak_and_ignored_undefined_references_and_f_names_a_filter() {
    let Some(t) = TestDir::x86_64() else { return };
    t.write("w.c", "extern int w __attribute__((weak));\nint get(void) { return &w ? w : 1; }\n");
    t.write("s.c", "extern int s;\nint get(void) { return s; }\n");
    with_bald_in_dir(&t, "gcc", &["-fPIC", "-shared", "w.c", "-Wl,-z,defs", "-o", "libw.so"]);
    with_bald_in_dir(
        &t,
        "gcc",
        &["-fPIC", "-shared", "s.c", "-Wl,-z,defs,--unresolved-symbols=ignore-all", "-o", "libs.so"],
    );
    let refused = try_gcc(&t, &["-fPIC", "-shared", "s.c", "-Wl,-z,defs", "-o", "libs.so"]);
    assert!(!refused.status.success(), "{refused:?}");
    // GNU ld's -F is --filter; ld64 reads it as a framework directory.
    with_bald_in_dir(&t, "gcc", &["-fPIC", "-shared", "w.c", "-Wl,-F,libw.so", "-o", "libf.so"]);
    let dynamic = readelf_stdout(&["-dW"], &t.path("libf.so"));
    assert!(dynamic.contains("Filter library: [libw.so]"), "{dynamic}");
}

#[test]
fn every_note_in_a_property_section_counts() {
    // glibc's assembly carries an ISA note and a feature note in one
    // .note.gnu.property section; the IBT/SHSTK bits live in the second.
    let Some(t) = TestDir::x86_64() else { return };
    t.write(
        "p.s",
        ".section .note.gnu.property,\"a\"\n.p2align 3\n\
         .long 4, 16, 5\n.asciz \"GNU\"\n.long 0xc0008002, 4, 1, 0\n\
         .long 4, 16, 5\n.asciz \"GNU\"\n.long 0xc0000002, 4, 3, 0\n\
         .text\n.globl f\nf: endbr64\nret\n",
    );
    with_bald_in_dir(&t, "gcc", &["-shared", "-nostdlib", "p.s", "-o", "libp.so"]);
    let notes = readelf_stdout(&["-nW"], &t.path("libp.so"));
    assert!(notes.contains("IBT, SHSTK"), "{notes}");
}

#[test]
fn start_stop_gc_lets_bracketed_sections_be_collected() {
    // By default a `__start_`/`__stop_` reference keeps every section it
    // brackets; `-z start-stop-gc` keeps only those otherwise live, here
    // the SHF_GNU_RETAIN one.
    let Some(t) = TestDir::x86_64() else { return };
    t.write(
        "s.c",
        "#include <stdio.h>\n\
         extern const int __start_mysec[] __attribute__((weak)), __stop_mysec[] __attribute__((weak));\n\
         static const int a __attribute__((section(\"mysec\"), used)) = 1;\n\
         int main(void) { printf(\"%d\\n\", (int)(__stop_mysec - __start_mysec)); return 0; }\n",
    );
    t.write("r.c", "static const int b __attribute__((section(\"mysec\"), used, retain)) = 2;\n");
    for (z, expected) in [("nostart-stop-gc", "2\n"), ("start-stop-gc", "1\n")] {
        let flags = format!("-Wl,--gc-sections,-z,{z}");
        with_bald_in_dir(&t, "gcc", &["s.c", "r.c", &flags, "-o", "s"]);
        assert_eq!(run_here(&t, "s"), expected, "{z}");
    }
    // With every bracketed section collected the markers name nothing: a
    // weak reference reads zero and a strong one is undefined.
    let flags = "-Wl,--gc-sections,-z,start-stop-gc";
    with_bald_in_dir(&t, "gcc", &["s.c", flags, "-o", "s"]);
    assert_eq!(run_here(&t, "s"), "0\n");
    let strong = std::fs::read_to_string(t.path("s.c")).unwrap().replace(" __attribute__((weak))", "");
    t.write("strong.c", &strong);
    let refused = try_gcc(&t, &["strong.c", flags, "-o", "strong"]);
    assert!(!refused.status.success(), "{refused:?}");
}

#[test]
fn start_stop_visibility_takes_every_elf_visibility() {
    let Some(t) = TestDir::x86_64() else { return };
    t.write(
        "v.c",
        "extern const int __start_mysec[], __stop_mysec[];\n\
         static const int a __attribute__((section(\"mysec\"), used)) = 1;\n\
         long n(void) { return __stop_mysec - __start_mysec; }\n",
    );
    t.write("main.c", "long n(void); int main(void) { return n() != 1; }\n");
    for lld in [false, true] {
        for (visibility, shown, exported) in [
            ("default", "DEFAULT", true),
            ("internal", "INTERNAL", false),
            ("hidden", "HIDDEN", false),
            ("protected", "PROTECTED", true),
        ] {
            let exported = !lld || exported;
            let flag = format!("-Wl,-z,start-stop-visibility={visibility}");
            personality_driver(&t, "gcc", lld)
                .current_dir(t.dir.path())
                .args(["-fPIC", "-shared", "v.c", &flag, "-o", "libv.so"])
                .checked_as("marker library");
            let image = t.path("libv.so");
            let symbols = readelf_stdout(&["-sW"], &image);
            // GNU retains global hidden/internal bounds and exports their metadata.
            // LLD keeps these records local with the requested visibility.
            for name in ["__start_mysec", "__stop_mysec"] {
                let line = symbols.lines().find(|line| line.ends_with(&format!(" {name}"))).unwrap();
                assert!(line.contains(shown), "{visibility}: {line}");
                assert!(line.contains(if exported { "GLOBAL" } else { "LOCAL" }), "{line}");
            }
            let sections = readelf_stdout(&["-SW"], &image);
            let row = sections.lines().find(|line| line.contains(" mysec ")).unwrap();
            let fields: Vec<_> = row.split_whitespace().collect();
            let index = fields.iter().position(|field| *field == "mysec").unwrap();
            let start = u64::from_str_radix(fields[index + 2], 16).unwrap();
            let size = u64::from_str_radix(fields[index + 4], 16).unwrap();
            assert_eq!(bald_test_support_base::elf_tools::sym_addr(&image, "__start_mysec"), start);
            assert_eq!(bald_test_support_base::elf_tools::sym_addr(&image, "__stop_mysec"), start + size);
            let dynamic = readelf_stdout(&["--dyn-syms", "-W"], &image);
            assert_eq!(dynamic.contains("__start_mysec"), exported, "{visibility}");
            command_in("gcc", t.dir.path()).args(["main.c", "-L.", "-lv", "-o", "main"]).checked_as("marker user");
            assert_eq!(run_here(&t, "main"), "");
        }
    }
}

#[test]
fn a_librarys_own_interp_section_gets_a_program_header() {
    // glibc's libc.so.6 carries `.interp` so it runs as a program (printing
    // its version); GNU ld describes it with PT_INTERP even in a library.
    let Some(t) = TestDir::x86_64() else { return };
    t.write(
        "i.c",
        "#include <unistd.h>\n\
         const char interp[] __attribute__((section(\".interp\"))) = \"/lib64/ld-linux-x86-64.so.2\";\n\
         void entry(void) { write(1, \"hi\\n\", 3); _exit(0); }\n",
    );
    with_bald_in_dir(&t, "gcc", &["-fPIC", "-shared", "i.c", "-Wl,-e,entry", "-o", "libi.so"]);
    assert_eq!(run_here(&t, "libi.so"), "hi\n");
}

#[test]
fn sort_section_orders_input_sections_by_name_or_alignment() {
    let Some(t) = TestDir::x86_64() else { return };
    t.write(
        "s1.c",
        "__attribute__((section(\".text.zeta\"))) void zeta(void) {}\n\
         __attribute__((section(\".text.alpha\"), aligned(64))) void alpha(void) {}\n",
    );
    t.write("s2.c", "__attribute__((section(\".text.mid\"), aligned(16))) void mid(void) {}\nvoid _start(void) {}\n");
    t.write("s.lds", "SECTIONS { .text : { *(.text*) } }\n");
    command_in("cc", t.dir.path())
        .args(["-O0", "-fno-pic", "-fcf-protection=none", "-c", "s1.c", "s2.c"])
        .checked_output();
    let order = |args: &[&str]| {
        command_in(bald_bfd_executable(), t.dir.path()).args(args).args(["s1.o", "s2.o", "-o", "out"]).checked_output();
        let output = Command::new("nm").arg("-n").arg(t.path("out")).checked_output();
        String::from_utf8_lossy(&output.stdout)
            .lines()
            .filter_map(|line| line.split_whitespace().nth(2))
            .filter(|name| ["zeta", "alpha", "mid", "_start"].contains(name))
            .collect::<Vec<_>>()
            .join(" ")
    };
    // GNU ld's results; a script's descriptions sort the same way.
    for script in [&[][..], &["-T", "s.lds"]] {
        let mut args = script.to_vec();
        args.push("--sort-section=name");
        assert_eq!(order(&args), "_start alpha mid zeta", "{args:?}");
        args.pop();
        args.extend(["--sort-section", "alignment"]);
        assert_eq!(order(&args), "alpha mid zeta _start", "{args:?}");
    }
}

/// A program walks its own section between `__start_x` and `__stop_x`, and others
/// between symbols of its first and last object. GNU ld keeps their order.
#[test]
fn sort_section_keeps_the_order_of_sections_that_the_default_script_does_not_list() {
    let Some(t) = TestDir::x86_64() else { return };
    let part = |name: &str, align: u32, value: u32, id: u32| {
        format!(".section {name},\"aw\",@progbits,unique,{id}\n.balign {align}\n.byte {value}\n")
    };
    let mut text = String::from(".globl _start\n_start: movzbl __start_mine(%rip), %edi\nmovl $60, %eax\nsyscall\n");
    for (at, name) in ["mine", ".mine"].into_iter().enumerate() {
        text += &part(name, 1, 1, at as u32 * 2);
        text += &part(name, 16, 2, at as u32 * 2 + 1);
    }
    t.write("s.s", &text);
    command_in("as", t.dir.path()).args(["s.s", "-o", "s.o"]).checked_output();
    for sort in ["name", "alignment"] {
        command_in(bald_bfd_executable(), t.dir.path())
            .args(["--sort-section", sort, "s.o", "-o", "out"])
            .checked_output();
        assert_eq!(command_in(t.path("out"), t.dir.path()).status().unwrap().code(), Some(1), "{sort}");
        let dump = Command::new("objcopy")
            .args(["-O", "binary", "-j", ".mine"])
            .args([t.path("out"), t.path("mine")])
            .checked_output();
        drop(dump);
        assert_eq!(std::fs::read(t.path("mine")).unwrap()[0], 1, "{sort}");
    }
}

#[test]
fn raw_output_formats_write_what_gnu_ld_writes() {
    let Some(t) = TestDir::x86_64() else { return };
    t.write(
        "r.s",
        ".text\n.globl _start\n_start: jmp _start\n.section .rodata,\"a\"\n\
         msg: .ascii \"hello, ihex world\"\n.data\n.p2align 2\ncounter: .long 5\n",
    );
    Command::new("as").current_dir(t.dir.path()).args(["r.s", "-o", "r.o"]).checked_output();
    let link = |args: &[&str], output: &str| {
        command_in(bald_bfd_executable(), t.dir.path()).args(args).args(["r.o", "-o", output]).checked_output();
        std::fs::read(t.path(output)).unwrap()
    };
    // GNU ld 2.42's files for this input: no headers are loaded, so `.text`
    // starts at the base, and records break where ld's writes do.
    assert_eq!(
        String::from_utf8(link(&["--oformat", "ihex"], "r.hex")).unwrap(),
        ":020000040040BA\r\n:02000000EBFE15\r\n:1010000068656C6C6F2C206968657820776F726CEE\r\n\
         :01101000647B\r\n:0420140005000000C3\r\n:0400000500400000B7\r\n:00000001FF\r\n"
    );
    assert_eq!(
        String::from_utf8(link(&["--oformat=srec"], "r.srec")).unwrap(),
        "S0090000722E73726563A9\r\nS206400000EBFED0\r\n\
         S21440100068656C6C6F2C206968657820776F726CA9\r\nS2054010106436\r\n\
         S208402014050000007E\r\nS804400000BB\r\n"
    );
    // `-Ttext` below the default base, as a boot loader asks.
    let image = link(&["-Ttext=0x7c00", "--oformat", "binary"], "r.bin");
    assert_eq!(image.len(), 0x1418);
    assert_eq!(&image[..2], &[0xeb, 0xfe]);
    assert_eq!(&image[0x400..0x411], b"hello, ihex world");
    assert_eq!(&image[0x1414..], &5u32.to_le_bytes());
    // A script's OUTPUT_FORMAT(binary) asks for the same image.
    t.write(
        "boot.ld",
        "OUTPUT_FORMAT(binary)\nSECTIONS { . = 0x7c00; .text : { *(.text) } \
         .sig 0x7dfe : { SHORT(0xaa55) } }\n",
    );
    let boot = link(&["-T", "boot.ld"], "boot.bin");
    assert_eq!(boot.len(), 512);
    assert_eq!(&boot[..2], &[0xeb, 0xfe]);
    assert_eq!(&boot[510..], &[0x55, 0xaa]);
}

/// A PC-relative reference to an absolute symbol would resolve to the load
/// address plus its value in a PIE or shared library: GNU ld, lld and mold
/// refuse it, for a local symbol as for a global. A position-dependent
/// executable, or a GOT load, is fine.
#[test]
fn pc_relative_reference_to_absolute_symbol_is_refused_in_pic_output() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let direct = t.object(
        "direct.s",
        ".text\n.globl f\nf: leaq abs1(%rip), %rax\nret\n.globl abs1\n.hidden abs1\nabs1 = 0x5000\n",
    );
    // A local one too, as `.set` makes it (the assembler would fold an
    // instruction's reference to it, so the record is spelled out).
    let local = t.object(
        "local.s",
        ".text\n.globl f\nf: .byte 0x48, 0x8d, 0x05\n.reloc ., R_X86_64_PC32, abs1-4\n\
         .long 0\nret\n.set abs1, 0x5000\n",
    );
    let got =
        t.object("got.s", ".text\n.globl f\nf: movq abs1@GOTPCREL(%rip), %rax\nret\n.globl abs1\nabs1 = 0x5000\n");
    let local_got =
        t.object("local_got.s", ".text\n.globl f\nf: movq abs1@GOTPCREL(%rip), %rax\nret\n.set abs1, 0x5000\n");
    let link = |mode: &str, object: &Path| {
        bald_ld().args([mode, "--no-undefined", "-e", "f", "-o"]).arg(t.path("out")).arg(object).output().unwrap()
    };
    for mode in ["-pie", "-shared"] {
        for object in [&direct, &local] {
            let refused = link(mode, object);
            let stderr = String::from_utf8_lossy(&refused.stderr);
            assert!(
                !refused.status.success() && stderr.contains("R_X86_64_PC32 cannot refer to absolute symbol `abs1`"),
                "{mode} {object:?}: {stderr}"
            );
        }
        assert_success(&link(mode, &got));
        assert_success(&link(mode, &local_got));
    }
    assert_success(&link("-no-pie", &direct));
    assert_success(&link("-no-pie", &local));
}

/// A call, or a PLT- or GOT-relative offset, to an absolute symbol bound
/// locally has no PLT entry to go through and would land at the load address
/// plus its value in a PIE or shared library: GNU ld and lld refuse it. A
/// library's preemptible one gets a PLT entry, both take a `--defsym` one,
/// and a position-dependent executable takes them all.
#[test]
fn call_to_absolute_symbol_is_refused_in_pic_output() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let tail = ".globl abs1\nabs1 = 0x5000\n";
    let source = |instruction: &str, hidden: bool| {
        let hidden = if hidden { ".hidden abs1\n" } else { "" };
        format!(".text\n.globl f\nf: {instruction}\nret\n{hidden}{tail}")
    };
    let call = t.object("call.s", &source("call abs1", false));
    let hidden_call = t.object("hidden_call.s", &source("call abs1", true));
    let pltoff = t.object("pltoff.s", &source("movabsq $abs1@PLTOFF, %rax", true));
    let gotoff = t.object("gotoff.s", &source("movabsq $abs1@GOTOFF, %rax", true));
    let defsym = t.object("defsym.s", ".text\n.globl f\nf: call abs1\nret\n");
    let link = |mode: &str, object: &Path, extra: &[&str]| {
        bald_ld()
            .args([mode, "--no-undefined", "-e", "f", "-o"])
            .arg(t.path("out"))
            .args(extra)
            .arg(object)
            .output()
            .unwrap()
    };
    let refused = |mode: &str, object: &Path, relocation: &str| {
        let output = link(mode, object, &[]);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success()
                && stderr.contains(&format!("{relocation} cannot refer to absolute symbol `abs1`")),
            "{mode} {relocation}: {stderr}"
        );
    };
    refused("-pie", &call, "R_X86_64_PLT32");
    assert_success(&link("-shared", &call, &[]));
    for mode in ["-pie", "-shared"] {
        refused(mode, &hidden_call, "R_X86_64_PLT32");
        refused(mode, &pltoff, "R_X86_64_PLTOFF64");
        refused(mode, &gotoff, "R_X86_64_GOTOFF64");
        assert_success(&link(mode, &defsym, &["--defsym", "abs1=0x5000"]));
    }
    for object in [&call, &hidden_call, &pltoff, &gotoff] {
        assert_success(&link("-no-pie", object, &[]));
    }
}

/// `leaq dat(%rip)` in a shared library cannot reach a preemptible `dat`:
/// the loader may bind the name elsewhere, and a PLT entry is not the
/// data's address. GNU ld and lld refuse; -Bsymbolic binds it locally.
#[test]
fn pc_relative_reference_to_preemptible_symbol_is_refused_in_shared_library() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object =
        t.object("direct.s", ".text\n.globl f\nf: leaq dat(%rip), %rax\nret\n.data\n.globl dat\ndat: .quad 1\n");
    let link = |extra: &[&str]| {
        bald_ld().args(["-shared", "-o"]).arg(t.path("libdirect.so")).arg(&object).args(extra).output().unwrap()
    };
    let refused = link(&[]);
    let stderr = String::from_utf8_lossy(&refused.stderr);
    assert!(
        !refused.status.success() && stderr.contains("R_X86_64_PC32 against `dat` cannot bind to a preemptible symbol"),
        "{stderr}"
    );
    assert_success(&link(&["-Bsymbolic"]));
}

/// A library binds its protected function locally, so a canonical PLT
/// entry in the executable would give the function a second address:
/// non-PIC code taking that address is refused (lld: "cannot preempt
/// symbol"), while calling the function, or PIC code, still works.
#[test]
fn canonical_plt_for_protected_function_is_refused() {
    let Some(t) = TestDir::x86_64() else { return };
    t.write(
        "l.c",
        "__attribute__((visibility(\"protected\"))) int pfun(void) { return 3; }\n\
         void *lib_pfun(void) { return (void *)pfun; }\n",
    );
    t.write(
        "addr.c",
        "int pfun(void); void *lib_pfun(void);\n\
         int main(void) { return (void *)pfun != lib_pfun(); }\n",
    );
    t.write("call.c", "int pfun(void);\nint main(void) { return pfun() != 3; }\n");
    with_bald_in_dir(&t, "gcc", &["-fPIC", "-shared", "l.c", "-o", "libl.so"]);
    let refused = try_gcc(&t, &["-fno-pic", "-no-pie", "addr.c", "-L.", "-ll", "-o", "addr"]);
    assert!(
        !refused.status.success() && String::from_utf8_lossy(&refused.stderr).contains("cannot preempt symbol `pfun'"),
        "{refused:?}"
    );
    with_bald_in_dir(&t, "gcc", &["-fno-pic", "-no-pie", "call.c", "-L.", "-ll", "-o", "call"]);
    run_here(&t, "call");
    with_bald_in_dir(&t, "gcc", &["-fPIE", "-pie", "addr.c", "-L.", "-ll", "-o", "pic"]);
    run_here(&t, "pic");
}

/// A 32-bit absolute reference to a shared library's variable cannot be
/// carried out in a PIE: the copy it would need sits at a base-relative
/// address no dynamic relocation fills into the field. GNU ld refuses it;
/// a position-dependent executable takes it.
#[test]
fn pie_refuses_32_bit_absolute_reference_to_dso_data() {
    let Some(t) = TestDir::x86_64() else { return };
    t.write("l.c", "int dv = 5;\n");
    t.write(
        "m.s",
        ".text\n.globl main\nmain: movl $dv, %eax\nmovl (%rax), %eax\nret\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    with_bald_in_dir(&t, "gcc", &["-fPIC", "-shared", "l.c", "-o", "libl.so"]);
    let refused = try_gcc(&t, &["-pie", "m.s", "-L.", "-ll", "-o", "pie"]);
    assert!(
        !refused.status.success()
            && String::from_utf8_lossy(&refused.stderr)
                .contains("absolute relocation R_X86_64_32 against `dv` cannot be used"),
        "{refused:?}"
    );
    with_bald_in_dir(&t, "gcc", &["-no-pie", "m.s", "-L.", "-ll", "-o", "nopie"]);
    let status = Command::new(t.path("nopie")).env("LD_LIBRARY_PATH", t.dir.path()).status().unwrap();
    assert_eq!(status.code(), Some(5));
}

/// A library's default-visibility absolute symbol is preemptible: the
/// loader may bind it elsewhere, and no dynamic record fills an 8-, 16- or
/// 32-bit field, so GNU ld and lld refuse those references (bald wrote the
/// link-time value and a meaningless PLT entry). A hidden one stays put,
/// but GNU mode still refuses the 8- and 16-bit fields in PIC output.
#[test]
fn shared_refuses_narrow_absolute_references_to_preemptible_absolute_symbols() {
    let Some(t) = TestDir::x86_64() else { return };
    for (name, rtype, use_) in [
        ("b", "R_X86_64_8", ".byte A"),
        ("w", "R_X86_64_16", ".word A"),
        ("l", "R_X86_64_32", ".long A"),
        ("s", "R_X86_64_32S", "movq $A, %rax"),
    ] {
        // Defined in another object: the assembler folds a value it knows.
        let source = format!("{name}.s");
        t.write(&source, format!(".data\n{use_}\n"));
        for hidden in [false, true] {
            let visibility = if hidden { ".hidden A\n" } else { "" };
            t.write("a.s", format!(".globl A\n{visibility}.set A, 0x12\n"));
            let out = try_gcc(&t, &["-nostdlib", "-shared", &source, "a.s", "-o", "lib.so"]);
            let stderr = String::from_utf8_lossy(&out.stderr);
            if hidden && matches!(rtype, "R_X86_64_32" | "R_X86_64_32S") {
                assert!(out.status.success(), "{rtype}: {stderr}");
            } else {
                assert!(
                    !out.status.success() && stderr.contains(&format!("{rtype} against `A` cannot be used")),
                    "{rtype}: {stderr}"
                );
            }
        }
    }
}

/// A relocation against a section symbol names the section in diagnostics,
/// as GNU ld does: the symbol itself has no name.
#[test]
fn diagnostics_name_section_symbols_by_their_section() {
    let Some(t) = TestDir::x86_64() else { return };
    t.write(
        "m.s",
        ".section .rodata.str1.8,\"aMS\",@progbits,1\n.LC0: .string \"hi\"\n\
         .text\n.globl main\nmain: movl $.LC0, %eax\nret\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    let refused = try_gcc(&t, &["-pie", "m.s", "-o", "pie"]);
    assert!(
        !refused.status.success()
            && String::from_utf8_lossy(&refused.stderr)
                .contains("absolute relocation R_X86_64_32 against `.rodata.str1.8` cannot be used"),
        "{refused:?}"
    );
}

/// A PC-relative reference that is not a call (`lea f(%rip)`, or an
/// `extern char f[]` naming a library function) takes the import's
/// address: as in lld, the function gets a canonical PLT entry, so the
/// address is the library's own, and a library symbol with no type, which
/// a PLT entry cannot stand in for, is refused rather than read as the
/// stub's code bytes. GNU ld refuses the first in a PIE.
#[test]
fn pc_relative_address_of_an_import_is_its_canonical_address() {
    let Some(t) = TestDir::x86_64() else { return };
    t.write(
        "l.c",
        "int f(void) { return 1; }\nvoid *lf(void) { return (void *)f; }\n\
         __asm__(\".data\\n.globl nt\\nnt: .long 0x55667788\\n.text\");\n",
    );
    t.write(
        "lea.c",
        "#include <stdio.h>\nextern int f(void); extern void *lf(void);\n\
         void *g(void) { void *p; __asm__(\"leaq f(%%rip), %0\" : \"=r\"(p)); return p; }\n\
         int main(void) { printf(\"%d %d\\n\", g() == lf(), f()); return 0; }\n",
    );
    t.write(
        "array.c",
        "#include <stdio.h>\nextern char f[]; extern void *lf(void);\n\
         int main(void) { printf(\"%d\\n\", (void *)f == lf()); return 0; }\n",
    );
    t.write("notype.c", "extern char nt[];\nint main(void) { return nt[0]; }\n");
    with_bald_in_dir(&t, "gcc", &["-fPIC", "-shared", "l.c", "-o", "libl.so"]);
    for flags in [["-fPIE", "-pie"], ["-fno-pic", "-no-pie"]] {
        with_bald_in_dir(&t, "gcc", &[flags[0], flags[1], "lea.c", "-L.", "-ll", "-o", "lea"]);
        assert_eq!(run_here(&t, "lea"), "1 1\n", "{flags:?}");
        with_bald_in_dir(&t, "gcc", &[flags[0], flags[1], "array.c", "-L.", "-ll", "-o", "array"]);
        assert_eq!(run_here(&t, "array"), "1\n", "{flags:?}");
        let refused = try_gcc(&t, &[flags[0], flags[1], "notype.c", "-L.", "-ll", "-o", "notype"]);
        assert!(
            !refused.status.success()
                && String::from_utf8_lossy(&refused.stderr).contains("cannot refer directly to `nt'"),
            "{flags:?}: {refused:?}"
        );
    }
}

#[test]
fn equal_init_priorities_use_names_then_input_order_while_text_keeps_its_groups() {
    let Some(t) = TestDir::x86_64() else { return };
    t.write(
        "a.s",
        r#"
        .global _start
        .text
        _start: ret
        .section .text.hot.b,"ax"
        probe_hot_b: ret
        .section .text.unlikely.z,"ax"
        probe_unlikely: ret
        .section .text.hot.a,"ax"
        probe_hot_a: ret
        .section .init_array.1,"aw",@init_array
        probe_first: .quad 1
        .section .init_array.001,"aw",@init_array
        probe_padded: .quad 2
        .section .init_array,"aw",@init_array
        probe_plain: .quad 3
        .section .ctors,"aw",@progbits
        probe_legacy: .quad 4
        .section .ctors.65534,"aw",@progbits
        probe_inverted: .quad 5
        "#,
    );
    t.write("b.s", ".section .init_array.1,\"aw\",@init_array\nprobe_second: .quad 6\n");
    command_in("cc", t.dir.path()).args(["-c", "a.s", "b.s"]).checked_output();
    // GNU ld orders numbered ties by name even without --sort-section.
    for (args, expected) in [
        (&[][..], "unlikely hot_b hot_a inverted padded first second plain legacy"),
        (&["--sort-section=name"], "unlikely hot_a hot_b inverted padded first second legacy plain"),
    ] {
        command_in(bald_bfd_executable(), t.dir.path()).args(args).args(["a.o", "b.o", "-o", "out"]).checked_output();
        let symbols = Command::new("nm").arg("-n").arg(t.path("out")).checked_stdout();
        let order: Vec<_> =
            symbols.lines().filter_map(|line| line.split_whitespace().nth(2)?.strip_prefix("probe_")).collect();
        assert_eq!(order.join(" "), expected, "{args:?}");
    }
}

/// `libs1` defines `n2`, so `a1m4`, which needs `libs5`, stays out. Were
/// `libs5` kept all the same, its own reference would draw `a0m4` in, which
/// needs `libs5` too: a library in a group can hold itself in the link.
#[test]
fn an_as_needed_library_in_a_group_does_not_keep_itself() {
    let Some(t) = TestDir::x86_64() else { return };
    for (name, text) in [
        ("main", "call n8@PLT\ncall n3@PLT\n"),
        ("s1", ".globl n3, n2\nn3: nop\nn2: nop\n"),
        ("s5", ".globl n7\nn7: nop\ncall n1@PLT\n"),
        ("a1m0", ".globl n8\nn8: nop\ncall n9@PLT\n"),
        ("a1m2", ".globl n9\nn9: nop\ncall n2@PLT\n"),
        ("a1m4", ".globl n2\nn2: nop\ncall n7@PLT\n"),
        ("a0m0", ".globl n7\nn7: nop\n"),
        ("a0m4", ".weak n1\nn1: nop\ncall n7@PLT\n"),
    ] {
        t.write(&format!("{name}.s"), text);
        command_in("cc", t.dir.path()).args(["-c", &format!("{name}.s")]).checked_output();
    }
    let link = |args: &[&str]| {
        command_in(bald_bfd_executable(), t.dir.path()).arg("-shared").args(args).checked_output();
    };
    link(&["-soname", "libs1.so", "s1.o", "-o", "libs1.so"]);
    link(&["-soname", "libs5.so", "s5.o", "-o", "libs5.so"]);
    for (archive, members) in
        [("liba1.a", ["a1m0.o", "a1m2.o", "a1m4.o"].as_slice()), ("liba0.a", &["a0m0.o", "a0m4.o"])]
    {
        command_in("ar", t.dir.path()).args(["rcs", archive]).args(members).checked_output();
    }
    link(&[
        "main.o",
        "--as-needed",
        "libs1.so",
        "liba1.a",
        "--start-group",
        "libs5.so",
        "liba0.a",
        "--end-group",
        "-o",
        "out.so",
    ]);
    let dynamic = Command::new("readelf").arg("-dW").arg(t.path("out.so")).checked_stdout();
    assert!(dynamic.contains("[libs1.so]") && !dynamic.contains("[libs5.so]"), "{dynamic}");
    // Nor do the members that only its reference draws in stay.
    let defined = Command::new("nm").args(["-D", "--defined-only"]).arg(t.path("out.so")).checked_stdout();
    assert_eq!(defined.lines().filter_map(|line| line.split(' ').next_back()).collect::<Vec<_>>(), ["n8", "n9"]);
}

/// `libuser.so` alone refers to `n`, and `libother.so`, which is kept, needs
/// `libn.so`: GNU ld leaves that to the loader and drops the --as-needed
/// `libn.so`, so a later archive defines `n`, as a chain of such libraries.
#[test]
fn a_library_that_a_kept_one_needs_leaves_shared_references_to_archives() {
    let Some(t) = TestDir::x86_64() else { return };
    for (name, text) in [
        ("main", "nop\n"),
        ("user", "call n@PLT\n"),
        ("n", ".globl n\nn: nop\n"),
        ("member", ".globl n, member\nn: nop\nmember: nop\n"),
        ("empty", "nop\n"),
    ] {
        t.write(&format!("{name}.s"), text);
        command_in("cc", t.dir.path()).args(["-c", &format!("{name}.s")]).checked_output();
    }
    let link = |args: &[&str]| {
        command_in(bald_bfd_executable(), t.dir.path()).arg("-shared").args(args).checked_output();
    };
    link(&["-soname", "libuser.so", "user.o", "-o", "libuser.so"]);
    link(&["-soname", "libn.so", "n.o", "-o", "libn.so"]);
    link(&["-soname", "libmiddle.so", "empty.o", "--no-as-needed", "libn.so", "-o", "libmiddle.so"]);
    link(&["-soname", "libother.so", "empty.o", "--no-as-needed", "libn.so", "-o", "libother.so"]);
    link(&["-soname", "libfar.so", "empty.o", "--no-as-needed", "libmiddle.so", "-rpath-link", ".", "-o", "libfar.so"]);
    command_in("ar", t.dir.path()).args(["rcs", "libmember.a", "member.o"]).checked_output();
    for (others, archive) in [
        (&["libother.so"][..], true),
        (&["libfar.so", "--as-needed", "libmiddle.so"], true),
        (&["--as-needed", "libother.so"], false),
        (&[], false),
    ] {
        let mut args = vec!["main.o", "libuser.so"];
        args.extend(others);
        args.extend(["--as-needed", "libn.so", "libmember.a", "-rpath-link", ".", "-o", "out.so"]);
        link(&args);
        let dynamic = Command::new("readelf").arg("-dW").arg(t.path("out.so")).checked_stdout();
        let defined = Command::new("nm").args(["-D", "--defined-only"]).arg(t.path("out.so")).checked_stdout();
        assert_eq!(dynamic.contains("[libn.so]"), !archive, "{others:?}: {dynamic}");
        assert_eq!(defined.contains(" member"), archive, "{others:?}: {defined}");
    }
}

/// An excluded section has no output, so an optional `__start_` is null.
/// It once became the load address in a PIE and a library.
#[test]
fn bounds_of_an_excluded_section_stay_undefined() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host());
    for (flags, defined) in [("ae", false), ("a", true)] {
        let t = TestDir::new();
        t.write(
            "main.s",
            format!(
                ".globl main\n.type main,@function\nmain: mov field(%rip), %rax\ntest %rax, %rax\n\
                 setne %al\nmovzbl %al, %eax\nret\n\
                 .data\n.weak __start_kept\nfield: .quad __start_kept\n\
                 .section kept,\"{flags}\"\n.quad 5\n.section .note.GNU-stack,\"\",@progbits\n"
            ),
        );
        command_in("gcc", t.dir.path()).args(["-c", "main.s"]).checked_as("assemble");
        for lld in [false, true] {
            personality_driver(&t, "gcc", lld)
                .current_dir(t.dir.path())
                .args(["-pie", "main.o", "-o", "program"])
                .checked_as("link a PIE");
            let status = Command::new(t.path("program")).status().unwrap();
            assert_eq!(status.code(), Some(i32::from(defined)), "{flags} {lld}");
            personality_driver(&t, "gcc", lld)
                .current_dir(t.dir.path())
                .args(["-shared", "main.o", "-o", "library.so"])
                .checked_as("link a library");
            let relocations = readelf_stdout(&["-rW"], &t.path("library.so"));
            let field = relocations.lines().filter(|line| line.contains("R_X86_64_64")).count();
            assert_eq!(field, usize::from(!defined), "{flags} {lld}: {relocations}");
        }
    }
}
