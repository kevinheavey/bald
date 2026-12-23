use super::support::Case;

#[test]
fn mtriple() {
    let Some(t) = Case::new("PowerPC/mtriple.ll", &["FileCheck", "llc", "llvm-as", "llvm-readobj"]) else { return };
    let targets = t.tool("llc", &["--version"]);
    bald_test_support_host_tools::skip_unless!(
        String::from_utf8_lossy(&targets.stdout).lines().any(|line| line.split_whitespace().next() == Some("ppc32")),
        "skipping: {}: LLVM lacks the 32-bit PowerPC target",
        t.source()
    );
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
