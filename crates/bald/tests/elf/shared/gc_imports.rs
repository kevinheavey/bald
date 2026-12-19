use super::*;
use bald_test_support_dynamic::driver::with_bald_in_dir;

/// Under --gc-sections a name only collected code used is no import: it
/// leaves .dynsym, and an --as-needed library nothing live uses is not
/// needed, as in lld. Without collection the symbol-table reference keeps
/// both, as in ld.
#[test]
fn imports_only_collected_code_used_leave_the_dynamic_symbol_table() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    t.write("lib.c", "int libfn(int x) { return x + 1; }\n");
    t.write(
        "m.c",
        "#include <stdio.h>\nint libfn(int);\n\
         int unused(void) { return libfn(1); }\n\
         int main(void) { puts(\"ok\"); return 0; }\n",
    );
    with_bald_in_dir(&t, "gcc", &["-fPIC", "-shared", "lib.c", "-o", "liblf.so"]);
    for lld in [false, true] {
        for (gc, kept) in [(true, false), (false, true)] {
            let mut args = vec!["-O1", "-ffunction-sections", "m.c", "-o", "m"];
            if gc {
                args.push("-Wl,--gc-sections");
            }
            args.extend(["-Wl,--as-needed", "-L.", "-llf"]);
            output_ok(personality_driver(&t, "gcc", lld).args(&args).current_dir(t.dir.path()), "link GC imports");
            let out = run_with_library_path(&t.path("m"), t.dir.path().to_str().unwrap());
            assert_eq!(String::from_utf8_lossy(&out.stdout), "ok\n");
            let dynsym = readelf_stdout(&["--dyn-syms", "-W"], &t.path("m"));
            let dynamic = readelf_stdout(&["-dW"], &t.path("m"));
            assert_eq!(dynsym.contains(" libfn"), kept, "gc={gc}: {dynsym}");
            assert_eq!(dynamic.contains("[liblf.so]"), !lld || kept, "gc={gc}: {dynamic}");
        }
    }
}

/// Under --gc-sections GNU ld counts a relocation in any section it keeps
/// as a use (it marks every symbol such a section names): an undefined name
/// only a kept debug section or a retained (SHF_GNU_RETAIN) non-allocated
/// section uses stays in a shared library's .dynsym, and a library's
/// function only debug information names stays an executable's import. A
/// non-allocated section nothing retains is collected and uses nothing. LLD
/// walks only the retained section, so LLD mode keeps only its name.
#[test]
fn names_kept_non_allocated_sections_use_stay_in_the_dynamic_symbol_table() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let source = ".data\n.globl foo\nfoo: .quad 1\n\
                  .section .extra,\"R\",@progbits\n.8byte retained\n\
                  .section .other,\"\",@progbits\n.8byte unretained\n\
                  .section .debug_info,\"\",@progbits\n.8byte debug\n";
    let object = t.path("a.o");
    Command::new("as").input_output(t.write("a.s", source), &object).checked_output();
    let start = t.path("start.o");
    let start_source = ".text\n.globl _start\n_start: ret\n.section .debug_info,\"\",@progbits\n.8byte libfn\n";
    Command::new("as").input_output(t.write("start.s", start_source), &start).checked_output();
    let library = t.path("liblf.so");
    let lib_source = ".text\n.globl libfn\n.type libfn,@function\nlibfn: ret\n";
    let lib_object = t.path("lib.o");
    Command::new("as").input_output(t.write("lib.s", lib_source), &lib_object).checked_output();
    output_ok(Command::new(bald_bfd_executable()).args(["-shared", "-o"]).arg(&library).arg(&lib_object), "bald");
    let undefined = |flavor: &str, output: &str, args: &[&Path]| {
        let mut command = Command::new(bald_bfd_executable());
        command.args(["--flavor", flavor, "--gc-sections", "-o"]).arg(t.path(output)).args(args);
        output_ok(&mut command, "bald");
        let dynsym = readelf_stdout(&["--dyn-syms", "-W"], &t.path(output));
        let mut names: Vec<String> = (dynsym.lines())
            .filter(|line| line.contains(" UND ") && !line.trim_end().ends_with("UND"))
            .filter_map(|line| line.split_whitespace().last().map(str::to_owned))
            .collect();
        names.sort();
        names
    };
    let shared = ["-shared".as_ref(), object.as_path()];
    assert_eq!(undefined("ld.bfd", "gnu.so", &shared), ["debug", "retained"]);
    assert_eq!(undefined("ld.lld", "lld.so", &shared), ["retained"]);
    let program = [start.as_path(), library.as_path()];
    assert_eq!(undefined("ld.bfd", "gnu", &program), ["libfn"]);
    assert_eq!(undefined("ld.lld", "lld", &program), Vec::<String>::new());
}
