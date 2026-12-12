use super::support::{Case, age_file, combined_output, count_entries, line_count, remove_if_present};
use bald_test_support_host_tools::skip_unless;
use std::fs;

#[test]
fn cache() {
    let Some(t) = Case::new("X86/cache.ll", &["opt"]) else { return };
    t.tool("opt", &["-module-summary", t.source(), "-o", "tmp.o"]);
    t.tool("opt", &["-module-summary", &t.fixture("Inputs/cache.ll"), "-o", "tmp2.o"]);
    remove_if_present(fs::remove_dir_all(t.path("tmp.cache")));
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=thinlto",
        "--plugin-opt=cache-dir=tmp.cache",
        "-o",
        "tmp3.o",
        "tmp2.o",
        "tmp.o",
    ]);
    assert!(!t.path("tmp.cache").exists());
    t.tool("opt", &["-module-hash", "-module-summary", t.source(), "-o", "tmp.o"]);
    t.tool("opt", &["-module-hash", "-module-summary", &t.fixture("Inputs/cache.ll"), "-o", "tmp2.o"]);
    remove_if_present(fs::remove_dir_all(t.path("tmp.cache")));
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=thinlto",
        "--plugin-opt=cache-dir=tmp.cache",
        "-o",
        "tmp3.o",
        "tmp2.o",
        "tmp.o",
    ]);
    assert_eq!(count_entries(&t.path("tmp.cache"), ""), 3);
    age_file(&t.path("tmp.cache/llvmcache-foo"));
    age_file(&t.path("tmp.cache/foo"));
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=thinlto",
        "--plugin-opt=cache-dir=tmp.cache",
        "--plugin-opt=cache-policy=prune_after=1h:prune_interval=0s",
        "-o",
        "tmp3.o",
        "tmp2.o",
        "tmp.o",
    ]);
    assert_eq!(count_entries(&t.path("tmp.cache"), ""), 4);
    t.write("tmp.cache/llvmcache-foo", [vec![b' '; 65536], vec![b'\n']].concat());
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=thinlto",
        "--plugin-opt=cache-dir=tmp.cache",
        "--plugin-opt=cache-policy=cache_size_bytes=128k:prune_interval=0s",
        "-o",
        "tmp3.o",
        "tmp2.o",
        "tmp.o",
    ]);
    assert_eq!(count_entries(&t.path("tmp.cache"), ""), 5);
    age_file(&t.path("tmp.cache/llvmcache-foo"));
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=thinlto",
        "--plugin-opt=save-temps",
        "--plugin-opt=cache-dir=tmp.cache",
        "--plugin-opt=cache-policy=cache_size_bytes=32k:prune_interval=0s",
        "-o",
        "tmp4.o",
        "tmp2.o",
        "tmp.o",
    ]);
    assert_eq!(count_entries(&t.path("tmp.cache"), ""), 4);
    assert!(t.path("tmp4.o.lto.o1").exists());
    assert!(t.path("tmp4.o.lto.o2").exists());
}

#[test]
fn mixed_lto() {
    let Some(t) = Case::new("X86/mixed_lto.ll", &["FileCheck", "llvm-nm", "opt"]) else { return };
    t.tool("opt", &[t.source(), "-o", "tmp.o"]);
    t.tool("opt", &["-module-summary", &t.fixture("Inputs/mixed_lto.ll"), "-o", "tmp2.o"]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "-shared",
        "--plugin-opt=thinlto",
        "--plugin-opt=-import-instr-limit=0",
        "-o",
        "tmp3.o",
        "tmp2.o",
        "tmp.o",
    ]);
    t.check(&t.tool("llvm-nm", &["tmp3.o"]).stdout, &[t.source()]);
}

#[test]
fn pr19901_thinlto() {
    let Some(t) = Case::new("X86/pr19901_thinlto.ll", &["FileCheck", "llc", "llvm-readobj", "opt"]) else { return };
    t.tool("llc", &[t.source(), "-o", "tmp.o", "-filetype=obj", "-relocation-model=pic"]);
    t.tool("opt", &["-module-summary", &t.fixture("Inputs/pr19901-1.ll"), "-o", "tmp2.o"]);
    t.link(&["--plugin-opt=thinlto", "-shared", "-m", "elf_x86_64", "-o", "tmp.so", "tmp2.o", "tmp.o"]);
    t.check(&t.tool("llvm-readobj", &["--symbols", "tmp.so"]).stdout, &[t.source()]);
}

#[test]
fn thinlto_emit_llvm() {
    let Some(t) = Case::new("X86/thinlto-emit-llvm.ll", &["FileCheck", "llvm-as", "llvm-dis"]) else { return };
    t.tool("llvm-as", &[&t.fixture("Inputs/emit-llvm.foo.ll"), "-o", "tmp.foo.bc"]);
    t.tool("llvm-as", &[&t.fixture("Inputs/emit-llvm.bar.ll"), "-o", "tmp.bar.bc"]);
    t.link(&[
        "--shared",
        "-plugin-opt",
        "thinlto",
        "-plugin-opt",
        "emit-llvm",
        "-m",
        "elf_x86_64",
        "tmp.foo.bc",
        "tmp.bar.bc",
        "-o",
        "tmp.bc",
    ]);
    t.check(&t.tool("llvm-dis", &["tmp.bc1", "-o", "-"]).stdout, &["--check-prefix=CHECK-BC1", t.source()]);
    t.check(&t.tool("llvm-dis", &["tmp.bc2", "-o", "-"]).stdout, &["--check-prefix=CHECK-BC2", t.source()]);
}

#[test]
fn thinlto() {
    let Some(t) = Case::new(
        "X86/thinlto.ll",
        &["FileCheck", "llvm-as", "llvm-bcanalyzer", "llvm-dis", "llvm-nm", "llvm-readobj", "opt"],
    ) else {
        return;
    };
    skip_unless!(t.llvm_at_least(20));
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.tool("llvm-as", &[&t.fixture("Inputs/thinlto.ll"), "-o", "tmp2.o"]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=thinlto",
        "--plugin-opt=thinlto-index-only",
        "-shared",
        "tmp.o",
        "tmp2.o",
        "-o",
        "tmp3",
    ]);
    assert!(t.path("tmp3").metadata().map_or(true, |meta| meta.len() == 0));
    t.link(&["-m", "elf_x86_64", "--plugin-opt=thinlto", "-shared", "tmp.o", "tmp2.o", "-o", "tmp4"]);
    t.check(&t.tool("llvm-nm", &["tmp4"]).stdout, &[t.source(), "--check-prefix=NM"]);
    t.tool("opt", &["-module-summary", t.source(), "-o", "tmp.o"]);
    t.tool("opt", &["-module-summary", &t.fixture("Inputs/thinlto.ll"), "-o", "tmp2.o"]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=thinlto",
        "--plugin-opt=thinlto-index-only",
        "-shared",
        "tmp.o",
        "tmp2.o",
        "-o",
        "tmp3",
    ]);
    t.check(
        &t.tool("llvm-bcanalyzer", &["-dump", "tmp.o.thinlto.bc"]).stdout,
        &[t.source(), "--check-prefix=BACKEND1"],
    );
    t.check(
        &t.tool("llvm-bcanalyzer", &["-dump", "tmp2.o.thinlto.bc"]).stdout,
        &[t.source(), "--check-prefix=BACKEND2"],
    );
    t.check(&t.tool("llvm-dis", &["tmp.o.thinlto.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=DIS1"]);
    t.check(&t.tool("llvm-dis", &["tmp2.o.thinlto.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=DIS2"]);
    assert!(t.path("tmp3").metadata().map_or(true, |meta| meta.len() == 0));
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=save-temps",
        "--plugin-opt=thinlto",
        "--plugin-opt=jobs=1",
        "-shared",
        "tmp.o",
        "tmp2.o",
        "-o",
        "tmp4",
    ]);
    t.check(&t.tool("llvm-bcanalyzer", &["-dump", "tmp4.index.bc"]).stdout, &[t.source(), "--check-prefix=COMBINED"]);
    t.check(&t.tool("llvm-nm", &["tmp4"]).stdout, &[t.source(), "--check-prefix=NM"]);
    assert_eq!(count_entries(&t.path(""), "tmp4.lto.o"), 2);
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=save-temps",
        "--plugin-opt=thinlto",
        "--plugin-opt=jobs=1",
        "--no-map-whole-files",
        "-shared",
        "tmp.o",
        "tmp2.o",
        "-o",
        "tmp4",
    ]);
    t.check(&t.tool("llvm-bcanalyzer", &["-dump", "tmp4.index.bc"]).stdout, &[t.source(), "--check-prefix=COMBINED"]);
    t.check(&t.tool("llvm-nm", &["tmp4"]).stdout, &[t.source(), "--check-prefix=NM"]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=save-temps",
        "--plugin-opt=thinlto",
        "--plugin-opt=jobs=2",
        "-shared",
        "tmp.o",
        "tmp2.o",
        "-o",
        "tmp4",
    ]);
    t.check(&t.tool("llvm-bcanalyzer", &["-dump", "tmp4.index.bc"]).stdout, &[t.source(), "--check-prefix=COMBINED"]);
    t.check(&t.tool("llvm-nm", &["tmp4"]).stdout, &[t.source(), "--check-prefix=NM"]);
    remove_if_present(fs::remove_file(t.path("tmp5.o")));
    remove_if_present(fs::remove_file(t.path("tmp5.o1")));
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=thinlto",
        "--plugin-opt=jobs=2",
        "--plugin-opt=obj-path=tmp5.o",
        "-shared",
        "tmp.o",
        "tmp2.o",
        "-o",
        "tmp4",
    ]);
    t.check(&t.tool("llvm-nm", &["tmp5.o1"]).stdout, &[t.source(), "--check-prefix=NM2"]);
    t.check(&t.tool("llvm-nm", &["tmp5.o2"]).stdout, &[t.source(), "--check-prefix=NM2"]);
    assert_eq!(count_entries(&t.path(""), "tmp5.o"), 3);
    remove_if_present(fs::remove_file(t.path("tmp5.o")));
    remove_if_present(fs::remove_file(t.path("tmp5.o1")));
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=thinlto",
        "--plugin-opt=jobs=2",
        "--plugin-opt=thinlto-index-only",
        "--plugin-opt=obj-path=tmp5.o",
        "-shared",
        "tmp.o",
        "tmp2.o",
        "-o",
        "tmp4",
    ]);
    t.check(&t.tool("llvm-readobj", &["-h", "tmp5.o"]).stdout, &[t.source(), "--check-prefix=FORMAT"]);
    assert_eq!(line_count(&combined_output(t.tool("llvm-nm", &["tmp5.o"]))), 0);
}

#[test]
fn thinlto_afdo() {
    let Some(t) = Case::new("X86/thinlto_afdo.ll", &["FileCheck", "opt"]) else { return };
    t.tool("opt", &["-module-summary", t.source(), "-o", "tmp1.o"]);
    t.tool("opt", &["-module-summary", &t.fixture("Inputs/thinlto.ll"), "-o", "tmp2.o"]);
    remove_if_present(fs::remove_file(t.path("tmp1.o.4.opt.bc")));
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=thinlto",
        "--plugin-opt=save-temps",
        &format!("--plugin-opt=sample-profile={}", t.fixture("Inputs/afdo.prof")),
        "--plugin-opt=jobs=1",
        "-shared",
        "tmp1.o",
        "tmp2.o",
        "-o",
        "tmp3",
    ]);
    t.check(&t.tool("opt", &["-S", "tmp1.o.4.opt.bc"]).stdout, &[t.source()]);
}

#[test]
#[ignore = "upstream expected failure: ThinLTO alias import"]
fn thinlto_alias() {
    let Some(t) = Case::new("X86/thinlto_alias.ll", &["FileCheck", "llvm-dis", "llvm-nm", "opt"]) else { return };
    t.tool("opt", &["-module-summary", t.source(), "-o", "tmp.o"]);
    t.tool("opt", &["-module-summary", &t.fixture("Inputs/thinlto_alias.ll"), "-o", "tmp2.o"]);
    t.link(&["-m", "elf_x86_64", "--plugin-opt=thinlto", "--plugin-opt=save-temps", "-o", "tmp3.o", "tmp2.o", "tmp.o"]);
    t.check(&t.tool("llvm-nm", &["tmp3.o"]).stdout, &[t.source()]);
    t.check(&t.tool("llvm-dis", &["tmp.o.4.opt.bc", "-o", "-"]).stdout, &["--check-prefix=OPT", t.source()]);
    t.check(&t.tool("llvm-dis", &["tmp2.o.4.opt.bc", "-o", "-"]).stdout, &["--check-prefix=OPT2", t.source()]);
}

#[test]
fn thinlto_archive() {
    let Some(t) = Case::new("X86/thinlto_archive.ll", &["FileCheck", "llvm-ar", "llvm-nm", "opt"]) else { return };
    t.tool("opt", &["-module-summary", t.source(), "-o", "tmp.o"]);
    t.tool("opt", &["-module-summary", &t.fixture("Inputs/thinlto_archive1.ll"), "-o", "tmp2.o"]);
    t.tool("opt", &["-module-summary", &t.fixture("Inputs/thinlto_archive2.ll"), "-o", "tmp3.o"]);
    t.tool("llvm-ar", &["--format=gnu", "r", "tmp.a", "tmp2.o", "tmp3.o"]);
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=thinlto",
            "--plugin-opt=-print-imports",
            "--plugin-opt=jobs=1",
            "-shared",
            "tmp.o",
            "tmp.a",
            "-o",
            "tmp4",
        ])),
        &[t.source()],
    );
    t.check(&t.tool("llvm-nm", &["tmp4"]).stdout, &[t.source(), "--check-prefix=NM"]);
}

#[test]
fn thinlto_cspgo() {
    let Some(t) = Case::new("X86/thinlto_cspgo.ll", &["FileCheck", "llvm-profdata", "opt"]) else { return };
    t.tool("opt", &["-module-summary", t.source(), "-o", "tmp1.o"]);
    t.tool("opt", &["-module-summary", &t.fixture("Inputs/thinlto_cspgo_bar.ll"), "-o", "tmp2.o"]);
    t.tool("llvm-profdata", &["merge", "-o", "tmp.profdata", &t.fixture("Inputs/cspgo.proftext")]);
    remove_if_present(fs::remove_file(t.path("tmp1.o.4.opt.bc")));
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=thinlto",
        "--plugin-opt=save-temps",
        "--plugin-opt=cs-profile-path=tmp.profdata",
        "--plugin-opt=jobs=1",
        "tmp1.o",
        "tmp2.o",
        "-o",
        "tmp3",
    ]);
    t.check(&t.tool("opt", &["-S", "tmp2.o.4.opt.bc"]).stdout, &[t.source()]);
}

#[test]
fn thinlto_emit_imports() {
    let Some(t) = Case::new("X86/thinlto_emit_imports.ll", &["opt"]) else { return };
    t.tool("opt", &["-module-summary", t.source(), "-o", "tmp.o"]);
    t.tool("opt", &["-module-summary", &t.fixture("Inputs/thinlto.ll"), "-o", "tmp2.o"]);
    t.tool("opt", &["-module-summary", &t.fixture("Inputs/thinlto_empty.ll"), "-o", "tmp3.o"]);
    remove_if_present(fs::remove_file(t.path("tmp3.o.imports")));
    remove_if_present(fs::remove_file(t.path("tmp3.o.thinlto.bc")));
    t.link(&[
        "--plugin-opt=thinlto",
        "--plugin-opt=thinlto-index-only",
        "--plugin-opt=thinlto-emit-imports-files",
        "-shared",
        "tmp.o",
        "tmp2.o",
        "tmp3.o",
        "-o",
        "tmp4",
    ]);
    assert_eq!(t.read("tmp.o.imports"), b"tmp2.o\n");
    assert_eq!(line_count(&t.read("tmp2.o.imports")), 0);
    assert_eq!(line_count(&t.read("tmp3.o.imports")), 0);
    assert!(t.path("tmp3.o.thinlto.bc").exists());
}

#[test]
fn thinlto_emit_linked_objects() {
    let Some(t) = Case::new("X86/thinlto_emit_linked_objects.ll", &["FileCheck", "opt"]) else { return };
    t.tool("opt", &["-module-summary", t.source(), "-o", "thinlto_emit_linked_objects.ll.tmp.o"]);
    t.tool(
        "opt",
        &[
            "-module-summary",
            &t.fixture("Inputs/thinlto_emit_linked_objects.ll"),
            "-o",
            "thinlto_emit_linked_objects.ll.tmp2.o",
        ],
    );
    t.link(&[
        "--plugin-opt=thinlto",
        "--plugin-opt=thinlto-index-only=thinlto_emit_linked_objects.ll.tmp3",
        "-o",
        "thinlto_emit_linked_objects.ll.tmp5",
        "thinlto_emit_linked_objects.ll.tmp.o",
        "--start-lib",
        "thinlto_emit_linked_objects.ll.tmp2.o",
        "--end-lib",
    ]);
    t.check(&t.read("thinlto_emit_linked_objects.ll.tmp3"), &[t.source()]);
}

#[test]
fn thinlto_funcimport() {
    let Some(t) = Case::new("X86/thinlto_funcimport.ll", &["FileCheck", "llvm-dis", "opt"]) else { return };
    t.tool("opt", &["-module-summary", t.source(), "-o", "tmp1.bc"]);
    t.tool("opt", &["-module-summary", &t.fixture("Inputs/thinlto_funcimport.ll"), "-o", "tmp2.bc"]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=save-temps",
        "--plugin-opt=thinlto",
        "-shared",
        "tmp1.bc",
        "tmp2.bc",
        "-o",
        "tmp",
    ]);
    t.check(&t.tool("llvm-dis", &["tmp2.bc.3.import.bc", "-o", "-"]).stdout, &[t.source()]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=save-temps",
        "--plugin-opt=thinlto",
        "--plugin-opt=O0",
        "-shared",
        "tmp1.bc",
        "tmp2.bc",
        "-o",
        "tmp",
    ]);
    t.check(&t.tool("llvm-dis", &["tmp2.bc.3.import.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=CHECKO0"]);
}

#[test]
fn thinlto_internalize() {
    let Some(t) = Case::new("X86/thinlto_internalize.ll", &["FileCheck", "llvm-dis", "opt"]) else { return };
    t.tool("opt", &["-module-summary", t.source(), "-o", "tmp.o"]);
    t.tool("opt", &["-module-summary", &t.fixture("Inputs/thinlto_internalize.ll"), "-o", "tmp2.o"]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=thinlto",
        "--plugin-opt=-import-instr-limit=0",
        "--plugin-opt=save-temps",
        "-o",
        "tmp3.o",
        "tmp2.o",
        "tmp.o",
    ]);
    t.check(&t.tool("llvm-dis", &["tmp.o.4.opt.bc", "-o", "-"]).stdout, &[t.source()]);
}

#[test]
fn thinlto_linkonceresolution() {
    let Some(t) = Case::new("X86/thinlto_linkonceresolution.ll", &["FileCheck", "llvm-dis", "llvm-nm", "opt"]) else {
        return;
    };
    t.tool("opt", &["-module-summary", t.source(), "-o", "tmp.o"]);
    t.tool("opt", &["-module-summary", &t.fixture("Inputs/thinlto_linkonceresolution.ll"), "-o", "tmp2.o"]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=thinlto",
        "--plugin-opt=-import-instr-limit=0",
        "--plugin-opt=save-temps",
        "-shared",
        "-o",
        "tmp3.o",
        "tmp2.o",
        "tmp.o",
    ]);
    t.check(&t.tool("llvm-nm", &["tmp3.o"]).stdout, &[t.source()]);
    t.check(&t.tool("llvm-dis", &["tmp.o.4.opt.bc", "-o", "-"]).stdout, &["--check-prefix=OPT", t.source()]);
    t.check(&t.tool("llvm-dis", &["tmp2.o.4.opt.bc", "-o", "-"]).stdout, &["--check-prefix=OPT2", t.source()]);
}

#[test]
fn thinlto_no_objects() {
    let Some(t) = Case::new("X86/thinlto_no_objects.ll", &["opt"]) else { return };
    t.tool("opt", &[t.source(), "-o", "tmp.o"]);
    remove_if_present(fs::remove_file(t.path("tmp3")));
    t.link(&["--plugin-opt=thinlto", "--plugin-opt=thinlto-index-only=tmp3", "-o", "tmp5", "tmp.o"]);
    assert_eq!(line_count(&t.read("tmp3")), 0);
}

#[test]
fn thinlto_object_suffix_replace() {
    let Some(t) = Case::new("X86/thinlto_object_suffix_replace.ll", &["opt"]) else { return };
    t.tool("opt", &["-thinlto-bc", t.source(), "-thin-link-bitcode-file=tmp1.thinlink.bc", "-o", "tmp1.o"]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=thinlto",
        "--plugin-opt=thinlto-index-only",
        "-shared",
        "tmp1.o",
        "-o",
        "tmp3",
    ]);
    fs::copy(t.path("tmp1.o.thinlto.bc"), t.path("tmp1.o.thinlto.bc.orig")).unwrap();
    remove_if_present(fs::remove_file(t.path("tmp1.o.thinlto.bc")));
    remove_if_present(fs::remove_file(t.path("tmp1.o")));
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=thinlto",
        "--plugin-opt=thinlto-index-only",
        "--plugin-opt=thinlto-object-suffix-replace=.thinlink.bc;.o",
        "-shared",
        "tmp1.thinlink.bc",
        "-o",
        "tmp3",
    ]);
    assert!(t.read("tmp1.o.thinlto.bc.orig") == t.read("tmp1.o.thinlto.bc"), "linked files differ");
    remove_if_present(fs::remove_file(t.path("tmp1.thinlink.bc.thinlto.bc")));
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=thinlto",
        "--plugin-opt=thinlto-index-only",
        "--plugin-opt=thinlto-object-suffix-replace=.abc;.o",
        "-shared",
        "tmp1.thinlink.bc",
        "-o",
        "discarded",
    ]);
    assert!(t.path("tmp1.thinlink.bc.thinlto.bc").exists());
}

#[test]
fn thinlto_prefix_replace() {
    let Some(t) = Case::new("X86/thinlto_prefix_replace.ll", &["opt"]) else { return };
    fs::create_dir_all(t.path("tmp/oldpath")).unwrap();
    t.tool("opt", &["-module-summary", t.source(), "-o", "tmp/oldpath/thinlto_prefix_replace.o"]);
    remove_if_present(fs::remove_file(t.path("tmp/newpath/thinlto_prefix_replace.o.thinlto.bc")));
    t.link(&[
        "--plugin-opt=thinlto",
        "--plugin-opt=thinlto-index-only",
        "--plugin-opt=thinlto-prefix-replace=tmp/oldpath/;tmp/newpath/",
        "-shared",
        "tmp/oldpath/thinlto_prefix_replace.o",
        "-o",
        "tmp/thinlto_prefix_replace",
    ]);
    assert!(t.path("tmp/newpath/thinlto_prefix_replace.o.thinlto.bc").exists());
}

#[test]
fn thinlto_weak_library() {
    let Some(t) = Case::new("X86/thinlto_weak_library.ll", &["FileCheck", "llvm-dis", "opt"]) else { return };
    t.tool("opt", &["-module-summary", t.source(), "-o", "tmp.o"]);
    t.tool("opt", &["-module-summary", &t.fixture("Inputs/thinlto_weak_library1.ll"), "-o", "tmp2.o"]);
    t.tool("opt", &["-module-summary", &t.fixture("Inputs/thinlto_weak_library2.ll"), "-o", "tmp3.o"]);
    t.link(&[
        "--plugin-opt=thinlto",
        "--plugin-opt=save-temps",
        "-m",
        "elf_x86_64",
        "-o",
        "tmp4",
        "tmp.o",
        "--start-lib",
        "tmp2.o",
        "tmp3.o",
        "--end-lib",
    ]);
    t.check(&t.tool("llvm-dis", &["tmp2.o.1.promote.bc", "-o", "-"]).stdout, &[t.source()]);
}

#[test]
fn thinlto_weak_resolution() {
    let Some(t) = Case::new("X86/thinlto_weak_resolution.ll", &["FileCheck", "llvm-dis", "llvm-nm", "opt"]) else {
        return;
    };
    t.tool("opt", &["-module-summary", t.source(), "-o", "tmp.o"]);
    t.tool("opt", &["-module-summary", &t.fixture("Inputs/thinlto_weak_resolution.ll"), "-o", "tmp2.o"]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=thinlto",
        "--plugin-opt=save-temps",
        "-shared",
        "-o",
        "tmp3.o",
        "tmp.o",
        "tmp2.o",
    ]);
    t.check(&t.tool("llvm-nm", &["tmp3.o"]).stdout, &[t.source()]);
    t.check(&t.tool("llvm-dis", &["tmp2.o.4.opt.bc", "-o", "-"]).stdout, &["--check-prefix=OPT2", t.source()]);
    t.check(&t.tool("llvm-dis", &["tmp.o.3.import.bc", "-o", "-"]).stdout, &["--check-prefix=IMPORT", t.source()]);
    t.check(&t.tool("llvm-dis", &["tmp2.o.3.import.bc", "-o", "-"]).stdout, &["--check-prefix=IMPORT2", t.source()]);
}

#[test]
fn unified_lto() {
    let Some(t) = Case::new("X86/unified-lto.ll", &["FileCheck", "llvm-as", "llvm-dis"]) else { return };
    skip_unless!(t.llvm_at_least(20));
    t.tool("llvm-as", &[t.source(), "-o", "tmp.bc"]);
    t.tool("llvm-as", &[&t.fixture("Inputs/unified-lto-foo.ll"), "-o", "tmp-foo.bc"]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "-plugin-opt=unifiedlto",
        "-plugin-opt=save-temps",
        "-u",
        "main",
        "tmp.bc",
        "tmp-foo.bc",
        "-o",
        "tmp-out",
    ]);
    t.check(&t.tool("llvm-dis", &["tmp-out.0.5.precodegen.bc", "-o", "-"]).stdout, &[t.source()]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "-plugin-opt=unifiedlto",
        "-plugin-opt=thinlto",
        "-plugin-opt=save-temps",
        "-u",
        "main",
        "tmp.bc",
        "tmp-foo.bc",
        "-o",
        "tmp-out",
    ]);
    t.check(&t.tool("llvm-dis", &["tmp.bc.5.precodegen.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=THIN"]);
}

#[test]
fn start_lib_common_gold_1_12() {
    let Some(t) = Case::new("X86/v1.12/start-lib-common.ll", &["FileCheck", "llvm-as", "llvm-dis"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp1.o"]);
    t.tool("llvm-as", &[&t.fixture("Inputs/start-lib-common.ll"), "-o", "tmp2.o"]);
    t.link(&["--plugin-opt=emit-llvm", "-shared", "tmp1.o", "--start-lib", "tmp2.o", "--end-lib", "-o", "tmp3.o"]);
    t.check(&t.tool("llvm-dis", &["tmp3.o", "-o", "-"]).stdout, &[t.source()]);
}

#[test]
fn thinlto_emit_linked_objects_gold_1_12() {
    let Some(t) = Case::new("X86/v1.12/thinlto_emit_linked_objects.ll", &["FileCheck", "llvm-bcanalyzer", "opt"])
    else {
        return;
    };
    remove_if_present(fs::remove_file(t.path("ptr.o.thinlto.bc")));
    remove_if_present(fs::remove_file(t.path("ptr.o.imports")));
    t.tool("opt", &["-module-summary", t.source(), "-o", "thinlto_emit_linked_objects.ll.tmp1.o"]);
    t.tool(
        "opt",
        &[
            "-module-summary",
            &t.fixture("Inputs/thinlto_emit_linked_objects2.ll"),
            "-o",
            "thinlto_emit_linked_objects.ll.tmp2.o",
        ],
    );
    t.tool(
        "opt",
        &[&t.fixture("Inputs/thinlto_emit_linked_objects3.ll"), "-o", "thinlto_emit_linked_objects.ll.tmp3.o"],
    );
    t.link(&[
        "--plugin-opt=thinlto",
        "--plugin-opt=thinlto-index-only=thinlto_emit_linked_objects.ll.tmp.index",
        "--plugin-opt=thinlto-emit-imports-files",
        "-m",
        "elf_x86_64",
        "-o",
        "thinlto_emit_linked_objects.ll.tmp4",
        "thinlto_emit_linked_objects.ll.tmp1.o",
        "thinlto_emit_linked_objects.ll.tmp3.o",
        "--start-lib",
        "thinlto_emit_linked_objects.ll.tmp2.o",
        "--end-lib",
    ]);
    assert!(t.path("thinlto_emit_linked_objects.ll.tmp1.o.thinlto.bc").exists());
    assert!(t.path("thinlto_emit_linked_objects.ll.tmp2.o.thinlto.bc").exists());
    assert!(t.path("thinlto_emit_linked_objects.ll.tmp3.o.thinlto.bc").exists());
    assert!(t.path("thinlto_emit_linked_objects.ll.tmp1.o.imports").exists());
    assert!(t.path("thinlto_emit_linked_objects.ll.tmp2.o.imports").exists());
    assert!(t.path("thinlto_emit_linked_objects.ll.tmp3.o.imports").exists());
    t.check(
        &t.tool("llvm-bcanalyzer", &["--dump", "thinlto_emit_linked_objects.ll.tmp1.o.thinlto.bc"]).stdout,
        &[t.source(), "-check-prefixes=CHECK-BC1"],
    );
    t.check(
        &t.tool("llvm-bcanalyzer", &["--dump", "thinlto_emit_linked_objects.ll.tmp2.o.thinlto.bc"]).stdout,
        &[t.source(), "-check-prefixes=CHECK-BC2"],
    );
    t.check(
        &combined_output(
            t.tool_error("llvm-bcanalyzer", &["--dump", "thinlto_emit_linked_objects.ll.tmp3.o.thinlto.bc"]),
        ),
        &[t.source(), "-check-prefixes=CHECK-BC3"],
    );
    t.check(&t.read("thinlto_emit_linked_objects.ll.tmp.index"), &[t.source()]);
}
