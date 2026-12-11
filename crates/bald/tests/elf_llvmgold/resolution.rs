use super::support::{Case, remove_if_present};
use std::fs;

#[test]
fn alias2() {
    let Some(t) = Case::new("X86/alias2.ll", &["FileCheck", "llvm-as", "llvm-dis"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.link(&["-shared", "-o", "tmp2.bc", "tmp.o", "-plugin-opt=emit-llvm"]);
    t.check(&t.tool("llvm-dis", &["tmp2.bc", "-o", "-"]).stdout, &[t.source()]);
}

#[test]
fn asm_undefined2() {
    let Some(t) = Case::new("X86/asm_undefined2.ll", &["FileCheck", "llvm-as", "llvm-dis", "opt"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.link(&["-shared", "-m", "elf_x86_64", "-o", "tmp2", "tmp.o", "--plugin-opt=save-temps", "-upatatino"]);
    t.check(&t.tool_stdin("llvm-dis", &[], "tmp2.0.5.precodegen.bc").stdout, &[t.source()]);
    t.tool("opt", &["-module-summary", t.source(), "-o", "tmp.o"]);
    t.link(&["-m", "elf_x86_64", "--plugin-opt=save-temps", "--plugin-opt=thinlto", "-o", "tmp2", "tmp.o"]);
    t.check(&t.tool_stdin("llvm-dis", &[], "tmp.o.5.precodegen.bc").stdout, &["--check-prefix=CHECKTHIN", t.source()]);
}

#[test]
fn comdat_nodeduplicate() {
    let Some(t) =
        Case::new("X86/comdat-nodeduplicate.ll", &["FileCheck", "llvm-as", "llvm-readelf", "opt", "split-file"])
    else {
        return;
    };
    remove_if_present(fs::remove_dir_all(t.path("tmp")));
    t.tool("split-file", &[t.source(), "tmp"]);
    t.tool("llvm-as", &["tmp/a.ll", "-o", "tmp/a.bc"]);
    t.tool("llvm-as", &["tmp/b.ll", "-o", "tmp/b.bc"]);
    t.tool("llvm-as", &["tmp/c.ll", "-o", "tmp/c.bc"]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=save-temps",
        "-u",
        "foo",
        "tmp/a.bc",
        "--start-lib",
        "tmp/b.bc",
        "--end-lib",
        "-o",
        "tmp/ab",
    ]);
    t.check_file("tmp/ab.resolution.txt", &[t.source(), "--check-prefix=RESOL_AB"]);
    t.check(&t.tool("llvm-readelf", &["-x", ".data", "tmp/ab"]).stdout, &[t.source(), "--check-prefix=DATA"]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=save-temps",
        "-u",
        "foo",
        "-u",
        "c",
        "tmp/a.bc",
        "--start-lib",
        "tmp/b.bc",
        "tmp/c.bc",
        "--end-lib",
        "-o",
        "tmp/abc",
    ]);
    t.check_file("tmp/abc.resolution.txt", &[t.source(), "--check-prefix=RESOL_ABC"]);
    t.check(&t.tool("llvm-readelf", &["-x", ".data", "tmp/abc"]).stdout, &[t.source(), "--check-prefix=DATA"]);
    remove_if_present(fs::remove_dir_all(t.path("tmp")));
    t.tool("split-file", &[t.source(), "tmp"]);
    t.tool("opt", &["--module-summary", "tmp/a.ll", "-o", "tmp/a.bc"]);
    t.tool("opt", &["--module-summary", "tmp/b.ll", "-o", "tmp/b.bc"]);
    t.tool("opt", &["--module-summary", "tmp/c.ll", "-o", "tmp/c.bc"]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "-u",
        "foo",
        "tmp/a.bc",
        "--start-lib",
        "tmp/b.bc",
        "tmp/c.bc",
        "--end-lib",
        "-o",
        "tmp/abc",
        "--gc-sections",
    ]);
    t.check(&t.tool("llvm-readelf", &["-x", ".data", "tmp/abc"]).stdout, &[t.source(), "--check-prefix=DATA"]);
}

#[test]
fn comdat() {
    let Some(t) = Case::new("X86/comdat.ll", &["FileCheck", "llvm-as", "llvm-readobj"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp1.o"]);
    t.tool("llvm-as", &[&t.fixture("Inputs/comdat.ll"), "-o", "tmp2.o"]);
    t.link(&["-shared", "-o", "tmp3.o", "tmp1.o", "tmp2.o", "-m", "elf_x86_64", "-plugin-opt=save-temps"]);
    t.check_file("tmp3.o.resolution.txt", &["--check-prefix=RES", t.source()]);
    t.check(&t.tool("llvm-readobj", &["--symbols", "tmp3.o"]).stdout, &["--check-prefix=OBJ", t.source()]);
}

#[test]
fn comdat2() {
    let Some(t) = Case::new("X86/comdat2.ll", &["FileCheck", "llvm-as", "llvm-dis"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.bc"]);
    t.tool("llvm-as", &[&t.fixture("Inputs/comdat2.ll"), "-o", "tmp2.bc"]);
    t.link(&["--plugin-opt=emit-llvm", "-shared", "tmp.bc", "tmp2.bc", "-o", "tmp3.bc"]);
    t.check(&t.tool("llvm-dis", &["tmp3.bc", "-o", "-"]).stdout, &[t.source()]);
}

#[test]
fn common() {
    let Some(t) = Case::new("X86/common.ll", &["FileCheck", "llc", "llvm-as", "llvm-dis"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp1.o"]);
    t.tool("llvm-as", &[&t.fixture("Inputs/common.ll"), "-o", "tmp2.o"]);
    t.tool("llvm-as", &[&t.fixture("Inputs/common2.ll"), "-o", "tmp2b.o"]);
    t.tool("llvm-as", &[&t.fixture("Inputs/common3.ll"), "-o", "tmp2c.o"]);
    t.link(&["-m", "elf_x86_64", "--plugin-opt=emit-llvm", "-shared", "tmp1.o", "tmp2.o", "-o", "tmp3.o"]);
    t.check(&t.tool("llvm-dis", &["tmp3.o", "-o", "-"]).stdout, &[t.source(), "--check-prefix=A"]);
    t.link(&["-m", "elf_x86_64", "--plugin-opt=emit-llvm", "-shared", "tmp1.o", "tmp2b.o", "-o", "tmp3.o"]);
    t.check(&t.tool("llvm-dis", &["tmp3.o", "-o", "-"]).stdout, &[t.source(), "--check-prefix=B"]);
    t.link(&["-m", "elf_x86_64", "--plugin-opt=emit-llvm", "-shared", "tmp1.o", "tmp2c.o", "-o", "tmp3.o"]);
    t.check(&t.tool("llvm-dis", &["tmp3.o", "-o", "-"]).stdout, &[t.source(), "--check-prefix=C"]);
    t.link(&["-m", "elf_x86_64", "--plugin-opt=emit-llvm", "tmp1.o", "tmp2.o", "-o", "tmp3.o"]);
    t.check(&t.tool("llvm-dis", &["tmp3.o", "-o", "-"]).stdout, &["--check-prefix=EXEC", t.source()]);
    t.tool("llc", &[&t.fixture("Inputs/common.ll"), "-o", "tmp2native.o", "-filetype=obj"]);
    t.link(&["-m", "elf_x86_64", "--plugin-opt=emit-llvm", "tmp1.o", "tmp2native.o", "-o", "tmp3.o"]);
    t.check(&t.tool("llvm-dis", &["tmp3.o", "-o", "-"]).stdout, &["--check-prefix=MIXED", t.source()]);
}

#[test]
fn ctors2() {
    let Some(t) = Case::new("X86/ctors2.ll", &["FileCheck", "llvm-as", "llvm-dis"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.tool("llvm-as", &[&t.fixture("Inputs/ctors2.ll"), "-o", "tmp2.o"]);
    t.link(&["--plugin-opt=emit-llvm", "-shared", "tmp.o", "tmp2.o", "-o", "tmp3.o"]);
    t.check(&t.tool("llvm-dis", &["tmp3.o", "-o", "-"]).stdout, &[t.source()]);
}

#[test]
fn global_with_section() {
    let Some(t) = Case::new("X86/global_with_section.ll", &["FileCheck", "llvm-dis", "llvm-lto2", "opt"]) else {
        return;
    };
    t.tool("opt", &[t.source(), "-o", "tmp.o"]);
    t.check(&t.tool("llvm-lto2", &["dump-symtab", "tmp.o"]).stdout, &[t.source(), "--check-prefix=SYMTAB"]);
    t.tool("opt", &[&t.fixture("Inputs/global_with_section.ll"), "-o", "tmp2.o"]);
    t.link(&["-m", "elf_x86_64", "--plugin-opt=save-temps", "-o", "tmp3.o", "tmp.o", "tmp2.o"]);
    t.check(
        &t.tool("llvm-dis", &["tmp3.o.0.2.internalize.bc", "-o", "-"]).stdout,
        &[t.source(), "--check-prefix=CHECK", "--check-prefix=CHECK2-REGULARLTO"],
    );
    t.tool("opt", &["-module-summary", t.source(), "-o", "tmp.o"]);
    t.check(&t.tool("llvm-lto2", &["dump-symtab", "tmp.o"]).stdout, &[t.source(), "--check-prefix=SYMTAB"]);
    t.tool("opt", &["-module-summary", &t.fixture("Inputs/global_with_section.ll"), "-o", "tmp2.o"]);
    t.link(&["-m", "elf_x86_64", "--plugin-opt=thinlto", "--plugin-opt=save-temps", "-o", "tmp3.o", "tmp.o", "tmp2.o"]);
    t.check(
        &t.tool("llvm-dis", &["tmp.o.2.internalize.bc", "-o", "-"]).stdout,
        &[t.source(), "--check-prefix=CHECK", "--check-prefix=CHECK-THINLTO"],
    );
    t.check(
        &t.tool("llvm-dis", &["tmp2.o.2.internalize.bc", "-o", "-"]).stdout,
        &[t.source(), "--check-prefix=CHECK2-THINLTO"],
    );
}

#[test]
fn linkonce_weak() {
    let Some(t) = Case::new("X86/linkonce-weak.ll", &["FileCheck", "llvm-as", "llvm-dis"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.tool("llvm-as", &[&t.fixture("Inputs/linkonce-weak.ll"), "-o", "tmp2.o"]);
    t.link(&["--plugin-opt=emit-llvm", "-shared", "tmp.o", "tmp2.o", "-o", "tmp3.o"]);
    t.check(&t.tool("llvm-dis", &["tmp3.o", "-o", "-"]).stdout, &[t.source()]);
    t.link(&["--plugin-opt=emit-llvm", "-shared", "tmp2.o", "tmp.o", "-o", "tmp3.o"]);
    t.check(&t.tool("llvm-dis", &["tmp3.o", "-o", "-"]).stdout, &[t.source()]);
}

#[test]
fn linkonce_odr_unnamed_addr() {
    let Some(t) = Case::new("X86/linkonce_odr_unnamed_addr.ll", &["FileCheck", "llc", "llvm-dis", "opt"]) else {
        return;
    };
    t.tool("opt", &["-module-summary", t.source(), "-o", "tmp.o"]);
    t.tool("opt", &["-module-summary", &t.fixture("Inputs/linkonce_odr_unnamed_addr.ll"), "-o", "tmp2.o"]);
    t.link(&["-m", "elf_x86_64", "--plugin-opt=save-temps", "tmp.o", "tmp2.o", "-o", "tmp3.o"]);
    t.check(&t.tool("llvm-dis", &["tmp.o.1.promote.bc", "-o", "-"]).stdout, &[t.source()]);
    t.tool("llc", &[&t.fixture("Inputs/linkonce_odr_unnamed_addr.ll"), "-o", "tmp2native.o", "-filetype=obj"]);
    t.link(&["-m", "elf_x86_64", "--plugin-opt=save-temps", "tmp.o", "tmp2native.o", "-o", "tmp3.o"]);
    t.check(&t.tool("llvm-dis", &["tmp.o.1.promote.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=NOSUMMARY"]);
}

#[test]
fn module_asm() {
    let Some(t) = Case::new("X86/module_asm.ll", &["FileCheck", "llvm-as", "llvm-nm"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.link(&["-shared", "-m", "elf_x86_64", "-o", "tmp2", "tmp.o"]);
    t.check(&t.tool("llvm-nm", &["tmp2"]).stdout, &[t.source()]);
}

#[test]
fn pr19901() {
    let Some(t) = Case::new("X86/pr19901.ll", &["FileCheck", "llc", "llvm-as", "llvm-readobj"]) else { return };
    t.tool("llc", &[t.source(), "-o", "tmp.o", "-filetype=obj", "-relocation-model=pic"]);
    t.tool("llvm-as", &[&t.fixture("Inputs/pr19901-1.ll"), "-o", "tmp2.o"]);
    t.link(&["-shared", "-m", "elf_x86_64", "-o", "tmp.so", "tmp2.o", "tmp.o"]);
    t.check(&t.tool("llvm-readobj", &["--symbols", "tmp.so"]).stdout, &[t.source()]);
}

#[test]
fn pr25907() {
    let Some(t) = Case::new("X86/pr25907.ll", &["FileCheck", "llvm-as", "llvm-nm"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.link(&["-m", "elf_x86_64", "-shared", "tmp.o", "-o", "tmp2"]);
    t.check(&t.tool("llvm-nm", &["tmp2"]).stdout, &[t.source()]);
}

#[test]
fn pr25915() {
    let Some(t) = Case::new("X86/pr25915.ll", &["FileCheck", "llvm-as", "llvm-dis"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.link(&["-plugin-opt=emit-llvm", "-shared", "tmp.o", "-o", "tmp2"]);
    t.check(&t.tool("llvm-dis", &["tmp2", "-o", "-"]).stdout, &[t.source()]);
}

#[test]
fn type_merge() {
    let Some(t) = Case::new("X86/type-merge.ll", &["FileCheck", "llvm-as", "llvm-dis"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.tool("llvm-as", &[&t.fixture("Inputs/type-merge.ll"), "-o", "tmp2.o"]);
    t.link(&["--plugin-opt=emit-llvm", "-shared", "tmp.o", "tmp2.o", "-o", "tmp3.o"]);
    t.check(&t.tool("llvm-dis", &["tmp3.o", "-o", "-"]).stdout, &[t.source()]);
}

#[test]
fn type_merge2() {
    let Some(t) = Case::new("X86/type-merge2.ll", &["FileCheck", "llvm-as", "llvm-dis"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.tool("llvm-as", &[&t.fixture("Inputs/type-merge2.ll"), "-o", "tmp2.o"]);
    t.link(&["-m", "elf_x86_64", "--plugin-opt=save-temps", "-shared", "tmp.o", "tmp2.o", "-o", "tmp3.o"]);
    t.check(&t.tool("llvm-dis", &["tmp3.o.0.2.internalize.bc", "-o", "-"]).stdout, &[t.source()]);
}

#[test]
fn unnamed_addr() {
    let Some(t) = Case::new("X86/unnamed-addr.ll", &["FileCheck", "llvm-as", "llvm-dis"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.link(&["--plugin-opt=emit-llvm", "-shared", "tmp.o", "-o", "tmp2.o"]);
    t.check(&t.tool("llvm-dis", &["tmp2.o", "-o", "-"]).stdout, &[t.source()]);
}

#[test]
fn wrap_1() {
    let Some(t) = Case::new("X86/v1.16/wrap-1.ll", &["FileCheck", "llvm-as", "llvm-readobj", "opt"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.link(&["-m", "elf_x86_64", "tmp.o", "-o", "tmp.out", "-wrap=bar", "-plugin-opt=save-temps"]);
    t.check(&t.tool("llvm-readobj", &["--symbols", "tmp.out"]).stdout, &[t.source()]);
    t.check(&t.read("tmp.out.resolution.txt"), &["-check-prefix=RESOLS", t.source()]);
    t.tool("opt", &["-module-summary", t.source(), "-o", "tmp.o"]);
    t.link(&["-m", "elf_x86_64", "tmp.o", "-o", "tmp.out", "-wrap=bar", "-plugin-opt=save-temps"]);
    t.check(&t.tool("llvm-readobj", &["--symbols", "tmp.out"]).stdout, &[t.source()]);
    t.check(&t.read("tmp.out.resolution.txt"), &["-check-prefix=RESOLS", t.source()]);
}

#[test]
fn wrap_2() {
    let Some(t) = Case::new("X86/v1.16/wrap-2.ll", &["FileCheck", "llvm-objdump", "llvm-readobj", "opt"]) else {
        return;
    };
    t.tool("opt", &["-module-summary", t.source(), "-o", "tmp.o"]);
    t.tool("opt", &["-module-summary", &t.fixture("Inputs/wrap-bar.ll"), "-o", "tmp1.o"]);
    t.link(&["-m", "elf_x86_64", "tmp.o", "tmp1.o", "-shared", "-o", "tmp.so", "-wrap=bar"]);
    t.check(&t.tool("llvm-objdump", &["-d", "tmp.so"]).stdout, &[t.source(), "--check-prefix=THIN"]);
    let symbols = t.tool("llvm-readobj", &["--symbols", "tmp.so"]).stdout;
    t.check(&symbols, &["--check-prefix=BAR", t.source()]);
    t.check(&symbols, &["--check-prefix=WRAP", t.source()]);
}

#[test]
fn visibility() {
    let Some(t) = Case::new("X86/visibility.ll", &["FileCheck", "llvm-as", "llvm-dis", "llvm-readobj"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.tool("llvm-as", &[&t.fixture("Inputs/visibility.ll"), "-o", "tmp2.o"]);
    t.link(&["-m", "elf_x86_64", "--plugin-opt=save-temps", "-shared", "tmp.o", "tmp2.o", "-o", "tmp.so"]);
    t.check(&t.tool("llvm-readobj", &["--symbols", "tmp.so"]).stdout, &[t.source()]);
    t.check(&t.tool("llvm-dis", &["tmp.so.0.2.internalize.bc", "-o", "-"]).stdout, &["--check-prefix=IR", t.source()]);
}

#[test]
fn weak() {
    let Some(t) = Case::new("X86/weak.ll", &["FileCheck", "llvm-as", "llvm-dis"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.tool("llvm-as", &[&t.fixture("Inputs/weak.ll"), "-o", "tmp2.o"]);
    t.link(&["--plugin-opt=emit-llvm", "-shared", "tmp.o", "tmp2.o", "-o", "tmp3.o"]);
    t.check(&t.tool("llvm-dis", &["tmp3.o", "-o", "-"]).stdout, &[t.source()]);
}
