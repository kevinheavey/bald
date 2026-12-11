use super::support::{Case, combined_output, remove_if_present};
use std::fs;

#[test]
fn bcsection() {
    let Some(t) = Case::new("X86/bcsection.ll", &["llc", "llvm-as", "llvm-mc"]) else { return };
    remove_if_present(fs::remove_dir_all(t.path("tmp")));
    fs::create_dir_all(t.path("tmp")).unwrap();
    t.tool("llvm-as", &["-o", "tmp/bcsection.bc", t.source()]);
    t.tool(
        "llvm-mc",
        &[
            "-I=tmp",
            "-filetype=obj",
            "-triple=x86_64-unknown-unknown",
            "-o",
            "tmp/bcsection.bco",
            &t.fixture("Inputs/bcsection.s"),
        ],
    );
    t.tool(
        "llc",
        &[
            "-filetype=obj",
            "-mtriple=x86_64-unknown-unknown",
            "-o",
            "tmp/bcsection-lib.o",
            &t.fixture("Inputs/bcsection-lib.ll"),
        ],
    );
    t.link(&[
        "-shared",
        "--no-undefined",
        "-o",
        "tmp/bcsection.so",
        "-m",
        "elf_x86_64",
        "tmp/bcsection.bco",
        "tmp/bcsection-lib.o",
    ]);
}

#[test]
fn coff() {
    let Some(t) = Case::new("X86/coff.ll", &["FileCheck", "llvm-as", "llvm-dis"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.link(&["-plugin-opt=emit-llvm", "-shared", "tmp.o", "-o", "tmp2.o"]);
    t.check(&t.tool("llvm-dis", &["tmp2.o", "-o", "-"]).stdout, &[t.source()]);
}

#[test]
fn emit_asm() {
    let Some(t) = Case::new("X86/emit-asm.ll", &["FileCheck", "llvm-as"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.link(&["-m", "elf_x86_64", "--plugin-opt=emit-asm", "-shared", "tmp.o", "-o", "tmp2.s"]);
    t.check_file("tmp2.s", &[t.source()]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=emit-asm",
        "--plugin-opt=lto-partitions=2",
        "-shared",
        "tmp.o",
        "-o",
        "tmp2.s",
    ]);
    t.write("tmp3.s", [t.read("tmp2.s"), t.read("tmp2.s1")].concat());
    t.check_file("tmp3.s", &[t.source()]);
}

#[test]
fn emit_llvm() {
    let Some(t) = Case::new("X86/emit-llvm.ll", &["FileCheck", "llvm-as", "llvm-dis", "llvm-nm"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.link(&["--plugin-opt=emit-llvm", "-shared", "tmp.o", "-o", "tmp2.o"]);
    t.check(&t.tool("llvm-dis", &["tmp2.o", "-o", "-"]).stdout, &[t.source()]);
    t.link(&["-m", "elf_x86_64", "--plugin-opt=save-temps", "-shared", "tmp.o", "-o", "tmp3.o"]);
    t.check_file("tmp3.o.resolution.txt", &["--check-prefix=RES", t.source()]);
    t.check(&t.tool("llvm-dis", &["tmp3.o.0.2.internalize.bc", "-o", "-"]).stdout, &[t.source()]);
    t.check(&t.tool("llvm-dis", &["tmp3.o.0.4.opt.bc", "-o", "-"]).stdout, &["--check-prefix=OPT", t.source()]);
    t.check(&t.tool("llvm-dis", &["tmp3.o.0.4.opt.bc", "-o", "-"]).stdout, &["--check-prefix=OPT2", t.source()]);
    t.check(&t.tool("llvm-nm", &["tmp3.o.lto.o"]).stdout, &["--check-prefix=NM", t.source()]);
}

#[test]
#[ignore = "LLVMgold exits successfully before Bald's isolated plugin host can report disable-output"]
fn emit_llvm_disable_output() {
    let Some(t) = Case::new("X86/emit-llvm.ll", &["llvm-as"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.link(&["-m", "elf_x86_64", "--plugin-opt=disable-output", "-shared", "tmp.o", "-o", "tmp4.o"]);
    assert!(!t.path("tmp4.o").exists());
}

#[test]
fn fat_lto_invalid() {
    let Some(t) = Case::new("X86/fatlto/fatlto.invalid.s", &["FileCheck", "llvm-mc"]) else { return };
    t.tool("llvm-mc", &["-filetype=obj", "-triple=x86_64-unknown-linux", t.source(), "-o", "tmp"]);
    t.check(&combined_output(t.link_error(&["tmp", "-o", "discarded"])), &[t.source()]);
}

#[test]
fn fat_lto() {
    let Some(t) = Case::new(
        "X86/fatlto/fatlto.test",
        &["FileCheck", "llc", "llvm-ar", "llvm-objcopy", "llvm-readobj", "opt", "split-file"],
    ) else {
        return;
    };
    remove_if_present(fs::remove_dir_all(t.path("tmp")));
    t.tool("split-file", &[t.source(), "tmp"]);
    t.tool("llc", &["tmp/a-LTO.ll", "--filetype=obj", "-o", "tmp/a-fatLTO.o"]);
    t.tool("opt", &["--module-summary", "tmp/a-LTO.ll", "-o", "tmp/a-fatLTO.bc"]);
    t.tool("llvm-objcopy", &["--add-section=.llvm.lto=tmp/a-fatLTO.bc", "tmp/a-fatLTO.o"]);
    t.tool("llvm-objcopy", &["--set-section-flags=.llvm.lto=readonly,exclude", "tmp/a-fatLTO.o"]);
    t.check(&t.tool("llvm-readobj", &["-S", "tmp/a-fatLTO.o"]).stdout, &["--check-prefix=CHECK-A", t.source()]);
    t.tool("llc", &["tmp/main-LTO.ll", "--filetype=obj", "-o", "tmp/main-fatLTO.o"]);
    t.tool("opt", &["--module-summary", "tmp/main-LTO.ll", "-o", "tmp/main-fatLTO.bc"]);
    t.tool("llvm-objcopy", &["--add-section=.llvm.lto=tmp/main-fatLTO.bc", "tmp/main-fatLTO.o"]);
    t.tool("llvm-objcopy", &["--set-section-flags=.llvm.lto=readonly,exclude", "tmp/main-fatLTO.o"]);
    t.check(&t.tool("llvm-readobj", &["-S", "tmp/main-fatLTO.o"]).stdout, &["--check-prefix=CHECK-MAIN", t.source()]);
    t.link(&["-o", "tmp/foo-fatLTO", "tmp/a-fatLTO.o", "tmp/main-fatLTO.o"]);
    t.check(
        &t.tool("llvm-readobj", &["-S", "tmp/foo-fatLTO"]).stdout,
        &["--check-prefix=CHECK-LTO-TARGET", t.source()],
    );
    t.link(&["-o", "tmp/foo-fatLTO.start_lib", "--start-lib", "tmp/a-fatLTO.o", "tmp/main-fatLTO.o", "--end-lib"]);
    t.check(
        &t.tool("llvm-readobj", &["-S", "tmp/foo-fatLTO.start_lib"]).stdout,
        &["--check-prefix=CHECK-LTO-TARGET", t.source()],
    );
    t.link_native(&["-o", "tmp/foo-fatNoLTO", "tmp/a-fatLTO.o", "tmp/main-fatLTO.o"]);
    t.check(
        &t.tool("llvm-readobj", &["-S", "tmp/foo-fatNoLTO"]).stdout,
        &["--check-prefix=CHECK-NON-LTO-TARGET", t.source()],
    );
    t.tool("opt", &["--module-summary", "tmp/a-LTO.ll", "-o", "tmp/a-LTO.bc"]);
    t.tool("opt", &["--module-summary", "tmp/main-LTO.ll", "-o", "tmp/main-LTO.bc"]);
    t.link(&["-o", "tmp/foo-LTO", "tmp/a-LTO.bc", "tmp/main-LTO.bc"]);
    assert!(t.read("tmp/foo-fatLTO") == t.read("tmp/foo-LTO"), "linked files differ");
    t.tool("llc", &["tmp/a-LTO.ll", "--filetype=obj", "-o", "tmp/a.o"]);
    t.tool("llc", &["tmp/main-LTO.ll", "--filetype=obj", "-o", "tmp/main.o"]);
    t.link_native(&["-o", "tmp/foo-noLTO", "tmp/a.o", "tmp/main.o"]);
    assert!(t.read("tmp/foo-fatNoLTO") == t.read("tmp/foo-noLTO"), "linked files differ");
    t.tool("llvm-ar", &["rcs", "tmp/a.a", "tmp/a-fatLTO.o"]);
    t.link(&["-o", "tmp/foo-fatLTO.archive", "tmp/main-LTO.bc", "tmp/a.a"]);
    assert!(t.read("tmp/foo-fatLTO.archive") == t.read("tmp/foo-LTO"), "linked files differ");
}

#[test]
fn multiple_data() {
    let Some(t) = Case::new("X86/multiple-data.s", &["FileCheck", "llvm-as", "llvm-mc", "llvm-readelf"]) else {
        return;
    };
    t.tool("llvm-mc", &[t.source(), "-o", "tmp.o", "-filetype=obj", "-triple=x86_64-unknown-linux-gnu"]);
    t.tool("llvm-as", &[&t.fixture("Inputs/multiple-data.ll"), "-o", "tmp2.o"]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "-o",
        "tmp.exe",
        "tmp2.o",
        "tmp.o",
        &format!("--section-ordering-file={}", t.fixture("Inputs/multiple-data-section-ordering.txt")),
    ]);
    t.check(&t.tool("llvm-readelf", &["-s", "tmp.exe"]).stdout, &[t.source()]);
}

#[test]
fn multiple_sections() {
    let Some(t) = Case::new("X86/multiple-sections.ll", &["llvm-as", "llvm-nm", "split-file"]) else { return };
    t.tool("split-file", &[t.source(), "tmp"]);
    t.tool("llvm-as", &["tmp/a.ll", "-o", "tmp.o"]);
    t.link(&["-m", "elf_x86_64", "-o", "tmp.exe", "tmp.o", "--section-ordering-file=tmp/order"]);
    let output = t.tool("llvm-nm", &["--numeric-sort", "tmp.exe"]);
    let symbols = String::from_utf8(output.stdout).unwrap();
    let functions: Vec<_> = symbols
        .lines()
        .filter_map(|line| line.split_ascii_whitespace().last())
        .filter(|&name| matches!(name, "tin" | "_start" | "pat"))
        .collect();
    assert_eq!(functions, ["tin", "_start", "pat"], "{symbols}");
}

#[test]
fn no_map_whole_file() {
    let Some(t) = Case::new("X86/no-map-whole-file.ll", &["FileCheck", "llvm-as", "llvm-dis"]) else { return };
    t.tool("llvm-as", &["-o", "tmp.bc", t.source()]);
    t.link(&["-plugin-opt=emit-llvm", "--no-map-whole-files", "-r", "-o", "tmp2.bc", "tmp.bc"]);
    t.check(&t.tool_stdin("llvm-dis", &["-o", "-"], "tmp2.bc").stdout, &[t.source()]);
}

#[test]
fn parallel() {
    let Some(t) = Case::new("X86/parallel.ll", &["FileCheck", "llvm-as", "llvm-dis", "llvm-nm"]) else { return };
    t.tool("llvm-as", &["-o", "tmp.bc", t.source()]);
    remove_if_present(fs::remove_file(t.path("tmp.0.5.precodegen.bc")));
    remove_if_present(fs::remove_file(t.path("tmp.1.5.precodegen.bc")));
    remove_if_present(fs::remove_file(t.path("tmp.lto.o")));
    remove_if_present(fs::remove_file(t.path("tmp.lto.o1")));
    t.link(&[
        "-u",
        "foo",
        "-u",
        "bar",
        "-plugin-opt",
        "lto-partitions=2",
        "-plugin-opt",
        "save-temps",
        "-m",
        "elf_x86_64",
        "-o",
        "tmp",
        "tmp.bc",
    ]);
    t.check(
        &t.tool("llvm-dis", &["tmp.0.5.precodegen.bc", "-o", "-"]).stdout,
        &["--check-prefix=CHECK-BC0", t.source()],
    );
    t.check(
        &t.tool("llvm-dis", &["tmp.1.5.precodegen.bc", "-o", "-"]).stdout,
        &["--check-prefix=CHECK-BC1", t.source()],
    );
    t.check(&t.tool("llvm-nm", &["tmp.lto.o"]).stdout, &["--check-prefix=CHECK0", t.source()]);
    t.check(&t.tool("llvm-nm", &["tmp.lto.o1"]).stdout, &["--check-prefix=CHECK1", t.source()]);
}

#[test]
fn relax_relocs() {
    let Some(t) = Case::new("X86/relax-relocs.ll", &["FileCheck", "llvm-as", "llvm-readobj"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.link(&["-m", "elf_x86_64", "--plugin-opt=save-temps", "-shared", "tmp.o", "-o", "tmp.so"]);
    t.check(&t.tool("llvm-readobj", &["-r", "tmp.so.lto.o"]).stdout, &[t.source()]);
}

#[test]
fn relocatable() {
    let Some(t) = Case::new("X86/relocatable.ll", &["FileCheck", "llvm-as", "llvm-readobj"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp1.o"]);
    t.link(&["-m", "elf_x86_64", "-r", "tmp1.o", "-o", "tmp"]);
    t.check(&t.tool("llvm-readobj", &["--symbols", "tmp"]).stdout, &[t.source()]);
}

#[test]
fn relocation_model_pic() {
    let Some(t) = Case::new("X86/relocation-model-pic.ll", &["FileCheck", "llvm-as", "llvm-readobj"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.link(&["-m", "elf_x86_64", "--shared", "--plugin-opt=save-temps", "tmp.o", "-o", "tmp-out"]);
    t.check(&t.tool("llvm-readobj", &["-r", "tmp-out.lto.o"]).stdout, &[t.source(), "--check-prefix=PIC"]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "--export-dynamic",
        "--noinhibit-exec",
        "-pie",
        "--plugin-opt=save-temps",
        "tmp.o",
        "-o",
        "tmp-out",
    ]);
    t.check(&t.tool("llvm-readobj", &["-r", "tmp-out.lto.o"]).stdout, &[t.source(), "--check-prefix=PIC"]);
    t.link(&["-m", "elf_x86_64", "--shared", "--plugin-opt=save-temps", "tmp.o", "-o", "tmp-out"]);
    t.check(&t.tool("llvm-readobj", &["-r", "tmp-out.lto.o"]).stdout, &[t.source(), "--check-prefix=PIC"]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "--export-dynamic",
        "--noinhibit-exec",
        "-pie",
        "--plugin-opt=save-temps",
        "tmp.o",
        "-o",
        "tmp-out",
    ]);
    t.check(&t.tool("llvm-readobj", &["-r", "tmp-out.lto.o"]).stdout, &[t.source(), "--check-prefix=PIC"]);
    t.link(&["-m", "elf_x86_64", "-r", "--plugin-opt=save-temps", "tmp.o", "-o", "tmp-out"]);
    t.check(&t.tool("llvm-readobj", &["-r", "tmp-out.lto.o"]).stdout, &[t.source(), "--check-prefix=PIC"]);
}

#[test]
fn relocation_model_static() {
    let Some(t) = Case::new("X86/relocation-model-static.ll", &["FileCheck", "llvm-as", "llvm-readobj"]) else {
        return;
    };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "--export-dynamic",
        "--noinhibit-exec",
        "-u",
        "main",
        "--plugin-opt=save-temps",
        "tmp.o",
        "-o",
        "tmp-out",
    ]);
    t.check(&t.tool("llvm-readobj", &["-r", "tmp-out.lto.o"]).stdout, &[t.source(), "--check-prefix=STATIC"]);
    t.link(&["-m", "elf_x86_64", "-r", "--plugin-opt=save-temps", "tmp.o", "-o", "tmp-out"]);
    t.check(&t.tool("llvm-readobj", &["-r", "tmp-out.lto.o"]).stdout, &[t.source(), "--check-prefix=STATIC"]);
}

#[test]
fn split_dwarf() {
    let Some(t) = Case::new("X86/split-dwarf.ll", &["FileCheck", "llvm-dwarfdump", "opt"]) else { return };
    remove_if_present(fs::remove_dir_all(t.path("tmp")));
    fs::create_dir_all(t.path("tmp")).unwrap();
    t.tool("opt", &["-module-summary", t.source(), "-o", "tmp/split-dwarf.o"]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=thinlto",
        "--plugin-opt=dwo_dir=tmp/dwo_dir",
        "tmp/split-dwarf.o",
        "--shared",
        "-o",
        "tmp/split-dwarf",
    ]);
    t.check(&t.tool("llvm-dwarfdump", &["-debug-info", "tmp/split-dwarf"]).stdout, &[t.source()]);
    t.check(
        &t.tool("llvm-dwarfdump", &["-debug-info", "tmp/dwo_dir/1.dwo"]).stdout,
        &["--check-prefix", "DWOCHECK", t.source()],
    );
    remove_if_present(fs::remove_dir_all(t.path("tmp/dwo_dir")));
    t.tool("opt", &[t.source(), "-o", "tmp/split-dwarf.o"]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=thinlto",
        "--plugin-opt=dwo_dir=tmp/dwo_dir",
        "tmp/split-dwarf.o",
        "--shared",
        "-o",
        "tmp/split-dwarf",
    ]);
    t.check(
        &t.tool("llvm-dwarfdump", &["-debug-info", "tmp/split-dwarf"]).stdout,
        &["--check-prefix", "LTOCHECK", t.source()],
    );
    t.check(
        &t.tool("llvm-dwarfdump", &["-debug-info", "tmp/dwo_dir/0.dwo"]).stdout,
        &["--check-prefix", "LTODWOCHECK", t.source()],
    );
}
