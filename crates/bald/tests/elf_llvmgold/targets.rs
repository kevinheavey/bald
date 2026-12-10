use super::support::Case;

#[test]
fn mtriple() {
    let Some(t) = Case::new("PowerPC/mtriple.ll", &["FileCheck", "llvm-as", "llvm-readobj"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.link(&[
        "-m",
        "elf32ppc",
        "-plugin-opt=mtriple=powerpc-linux-gnu",
        "-plugin-opt=obj-path=tmp3.o",
        "-shared",
        "tmp.o",
        "-o",
        "tmp2",
    ]);
    t.check(&t.tool("llvm-readobj", &["--file-headers", "tmp2"]).stdout, &["--check-prefix=DSO", t.source()]);
    t.check(&t.tool("llvm-readobj", &["--file-headers", "tmp3.o"]).stdout, &["--check-prefix=REL", t.source()]);
}
