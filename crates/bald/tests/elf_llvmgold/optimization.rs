use super::support::{Case, combined_output, line_count};

#[test]
fn devirt_vcall_vis_export_dynamic() {
    let Some(t) = Case::new("X86/devirt_vcall_vis_export_dynamic.ll", &["FileCheck", "llvm-dis", "opt"]) else {
        return;
    };
    t.tool("opt", &["-thinlto-bc", "-o", "tmp2.o", t.source()]);
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=.",
            "tmp2.o",
            "-o",
            "tmp3",
        ])),
        &[t.source(), "--check-prefix=REMARK"],
    );
    t.check(&t.tool("llvm-dis", &["tmp2.o.4.opt.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=CHECK-IR"]);
    t.tool("opt", &["-thinlto-bc", "-thinlto-split-lto-unit", "-o", "tmp.o", t.source()]);
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=.",
            "tmp.o",
            "-o",
            "tmp3",
        ])),
        &[t.source(), "--check-prefix=REMARK"],
    );
    t.check(&t.tool("llvm-dis", &["tmp.o.4.opt.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=CHECK-IR"]);
    t.opt_with_guids(&["-o", "tmp4.o", t.source()]);
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=.",
            "tmp4.o",
            "-o",
            "tmp3",
        ])),
        &[t.source(), "--check-prefix=REMARK"],
    );
    t.check(&t.tool("llvm-dis", &["tmp3.0.4.opt.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=CHECK-IR"]);
    assert!(
        !String::from_utf8_lossy(&combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=.",
            "tmp2.o",
            "-o",
            "tmp3",
            "--export-dynamic"
        ])))
        .contains("single-impl")
    );
    t.check(
        &t.tool("llvm-dis", &["tmp2.o.4.opt.bc", "-o", "-"]).stdout,
        &[t.source(), "--check-prefix=CHECK-NODEVIRT-IR"],
    );
    assert!(
        !String::from_utf8_lossy(&combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=.",
            "tmp.o",
            "-o",
            "tmp3",
            "--export-dynamic"
        ])))
        .contains("single-impl")
    );
    t.check(
        &t.tool("llvm-dis", &["tmp.o.4.opt.bc", "-o", "-"]).stdout,
        &[t.source(), "--check-prefix=CHECK-NODEVIRT-IR"],
    );
    assert!(
        !String::from_utf8_lossy(&combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=.",
            "tmp4.o",
            "-o",
            "tmp3",
            "--export-dynamic"
        ])))
        .contains("single-impl")
    );
    t.check(
        &t.tool("llvm-dis", &["tmp3.0.4.opt.bc", "-o", "-"]).stdout,
        &[t.source(), "--check-prefix=CHECK-NODEVIRT-IR"],
    );
    t.tool("opt", &["-relocation-model=pic", "--thinlto-bc", "-o", "tmp5.o", t.source()]);
    t.link(&["-m", "elf_x86_64", "tmp5.o", "-o", "tmp5.so", "-shared"]);
    assert!(
        !String::from_utf8_lossy(&combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=-pass-remarks=.",
            "tmp5.o",
            "tmp5.so",
            "-o",
            "tmp5",
            "--export-dynamic"
        ])))
        .contains("single-impl")
    );
    t.tool("opt", &["-relocation-model=pic", "--thinlto-bc", "--thinlto-split-lto-unit", "-o", "tmp5.o", t.source()]);
    t.link(&["-m", "elf_x86_64", "tmp5.o", "-o", "tmp5.so", "-shared"]);
    assert!(
        !String::from_utf8_lossy(&combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=-pass-remarks=.",
            "tmp5.o",
            "tmp5.so",
            "-o",
            "tmp5",
            "--export-dynamic"
        ])))
        .contains("single-impl")
    );
    t.opt_with_guids(&["-relocation-model=pic", "-o", "tmp5.o", t.source()]);
    t.link(&["-m", "elf_x86_64", "tmp5.o", "-o", "tmp5.so", "-shared"]);
    assert!(
        !String::from_utf8_lossy(&combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=-pass-remarks=.",
            "tmp5.o",
            "tmp5.so",
            "-o",
            "tmp5",
            "--export-dynamic"
        ])))
        .contains("single-impl")
    );
}

#[test]
fn devirt_vcall_vis_public() {
    let Some(t) = Case::new("X86/devirt_vcall_vis_public.ll", &["FileCheck", "llvm-dis", "opt"]) else { return };
    t.tool("opt", &["-thinlto-bc", "-o", "tmp2.o", t.source()]);
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=.",
            "tmp2.o",
            "-o",
            "tmp3",
        ])),
        &[t.source(), "--check-prefix=REMARK"],
    );
    t.check(&t.tool("llvm-dis", &["tmp2.o.4.opt.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=CHECK-IR"]);
    t.tool("opt", &["-thinlto-bc", "-thinlto-split-lto-unit", "-o", "tmp.o", t.source()]);
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=.",
            "tmp.o",
            "-o",
            "tmp3",
        ])),
        &[t.source(), "--check-prefix=REMARK"],
    );
    t.check(&t.tool("llvm-dis", &["tmp.o.4.opt.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=CHECK-IR"]);
    t.opt_with_guids(&["-o", "tmp4.o", t.source()]);
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=.",
            "tmp4.o",
            "-o",
            "tmp3",
        ])),
        &[t.source(), "--check-prefix=REMARK"],
    );
    t.check(&t.tool("llvm-dis", &["tmp3.0.4.opt.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=CHECK-IR"]);
    assert!(
        !String::from_utf8_lossy(&combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=.",
            "tmp2.o",
            "-o",
            "tmp3"
        ])))
        .contains("single-impl")
    );
    t.check(
        &t.tool("llvm-dis", &["tmp2.o.4.opt.bc", "-o", "-"]).stdout,
        &[t.source(), "--check-prefix=CHECK-NODEVIRT-IR"],
    );
    assert!(
        !String::from_utf8_lossy(&combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=.",
            "tmp.o",
            "-o",
            "tmp3"
        ])))
        .contains("single-impl")
    );
    t.check(
        &t.tool("llvm-dis", &["tmp.o.4.opt.bc", "-o", "-"]).stdout,
        &[t.source(), "--check-prefix=CHECK-NODEVIRT-IR"],
    );
    assert!(
        !String::from_utf8_lossy(&combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=.",
            "tmp4.o",
            "-o",
            "tmp3"
        ])))
        .contains("single-impl")
    );
    t.check(
        &t.tool("llvm-dis", &["tmp3.0.4.opt.bc", "-o", "-"]).stdout,
        &[t.source(), "--check-prefix=CHECK-NODEVIRT-IR"],
    );
}

#[test]
fn devirt_vcall_vis_shared_def() {
    let Some(t) = Case::new("X86/devirt_vcall_vis_shared_def.ll", &["FileCheck", "llvm-dis", "opt"]) else { return };
    t.tool("opt", &["--thinlto-bc", "-o", "tmp1a.o", t.source()]);
    t.tool("opt", &["--thinlto-bc", "-o", "tmp2a.o", &t.fixture("Inputs/devirt_vcall_vis_shared_def.ll")]);
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=wholeprogramdevirt",
            "tmp1a.o",
            "tmp2a.o",
            "-o",
            "tmp3a",
        ])),
        &[t.source(), "--check-prefix=REMARK"],
    );
    t.check(&t.tool("llvm-dis", &["tmp1a.o.4.opt.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=CHECK-IR"]);
    t.tool("opt", &["--thinlto-bc", "--thinlto-split-lto-unit", "-o", "tmp1b.o", t.source()]);
    t.tool(
        "opt",
        &[
            "--thinlto-bc",
            "--thinlto-split-lto-unit",
            "-o",
            "tmp2b.o",
            &t.fixture("Inputs/devirt_vcall_vis_shared_def.ll"),
        ],
    );
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=wholeprogramdevirt",
            "tmp1b.o",
            "tmp2b.o",
            "-o",
            "tmp3b",
        ])),
        &[t.source(), "--check-prefix=REMARK"],
    );
    t.check(&t.tool("llvm-dis", &["tmp1b.o.4.opt.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=CHECK-IR"]);
    t.opt_with_guids(&["-o", "tmp1c.o", t.source()]);
    t.opt_with_guids(&["-o", "tmp2c.o", &t.fixture("Inputs/devirt_vcall_vis_shared_def.ll")]);
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=wholeprogramdevirt",
            "tmp1c.o",
            "tmp2c.o",
            "-o",
            "tmp3c",
        ])),
        &[t.source(), "--check-prefix=REMARK"],
    );
    t.check(&t.tool("llvm-dis", &["tmp3c.0.4.opt.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=CHECK-IR"]);
    t.link(&["-m", "elf_x86_64", "tmp2c.o", "-o", "tmp.so", "-shared"]);
    assert_eq!(
        line_count(&combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=-pass-remarks=wholeprogramdevirt",
            "tmp1a.o",
            "tmp.so",
            "-o",
            "tmp4a",
            "--export-dynamic"
        ]))),
        0
    );
    t.tool("opt", &["--thinlto-bc", "--thinlto-split-lto-unit", "-o", "tmp4.o", t.source()]);
    assert_eq!(
        line_count(&combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=-pass-remarks=wholeprogramdevirt",
            "tmp1b.o",
            "tmp.so",
            "-o",
            "tmp4b",
            "--export-dynamic"
        ]))),
        0
    );
    t.tool("opt", &["-o", "tmp4.o", t.source()]);
    assert_eq!(
        line_count(&combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=-pass-remarks=wholeprogramdevirt",
            "tmp1c.o",
            "tmp.so",
            "-o",
            "tmp4c",
            "--export-dynamic"
        ]))),
        0
    );
}

#[test]
fn disable_verify() {
    let Some(t) = Case::new("X86/disable-verify.ll", &["FileCheck", "llvm-as"]) else { return };
    if !t.llvm_assertions_enabled() {
        return;
    }
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=disable-verify",
            "--plugin-opt=debug-pass-manager",
            "-shared",
            "tmp.o",
            "-o",
            "tmp2.o",
        ])),
        &[t.source()],
    );
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=debug-pass-manager",
            "-shared",
            "tmp.o",
            "-o",
            "tmp2.o",
        ])),
        &[t.source(), "-check-prefix=VERIFY"],
    );
}

#[test]
fn drop_debug() {
    let Some(t) = Case::new("X86/drop-debug.ll", &["FileCheck"]) else { return };
    t.check(
        &combined_output(t.link(&[
            "--plugin-opt=emit-llvm",
            "-shared",
            &t.fixture("Inputs/drop-debug.bc"),
            "-o",
            "t2.bc",
        ])),
        &[t.source()],
    );
}

#[test]
fn merge_functions() {
    let Some(t) = Case::new("X86/merge-functions.ll", &["FileCheck", "llvm-as", "llvm-dis"]) else { return };
    if !t.llvm_at_least(20) {
        return;
    }
    t.tool("llvm-as", &[t.source(), "-o", "tmp.bc"]);
    t.tool("llvm-as", &[&t.fixture("Inputs/merge-functions-foo.ll"), "-o", "tmp-foo.bc"]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "-plugin-opt=merge-functions",
        "-plugin-opt=save-temps",
        "-u",
        "main",
        "tmp.bc",
        "tmp-foo.bc",
        "-o",
        "tmp-out",
    ]);
    t.check(&t.tool("llvm-dis", &["tmp-out.0.5.precodegen.bc", "-o", "-"]).stdout, &[t.source()]);
}

#[test]
fn new_pm() {
    let Some(t) = Case::new("X86/new-pm.ll", &["FileCheck", "opt"]) else { return };
    t.tool("opt", &["-module-summary", t.source(), "-o", "tmp.o"]);
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=thinlto",
            "--plugin-opt=new-pass-manager",
            "--plugin-opt=debug-pass-manager",
            "--plugin-opt=cache-dir=tmp.cache",
            "-o",
            "tmp2.o",
            "tmp.o",
        ])),
        &[t.source()],
    );
}

#[test]
fn opt_level() {
    let Some(t) = Case::new("X86/opt-level.ll", &["FileCheck", "llvm-as", "llvm-dis"]) else { return };
    t.tool("llvm-as", &["-o", "tmp.bc", t.source()]);
    t.link(&[
        "-plugin-opt=save-temps",
        "-m",
        "elf_x86_64",
        "--plugin-opt=new-pass-manager",
        "-plugin-opt=O0",
        "-r",
        "-o",
        "tmp.o",
        "tmp.bc",
    ]);
    t.check(
        &t.tool_stdin("llvm-dis", &["-o", "-"], "tmp.o.0.4.opt.bc").stdout,
        &["--check-prefix=CHECK-O0", t.source()],
    );
    t.link(&[
        "-plugin-opt=save-temps",
        "-m",
        "elf_x86_64",
        "--plugin-opt=new-pass-manager",
        "-plugin-opt=O1",
        "-r",
        "-o",
        "tmp.o",
        "tmp.bc",
    ]);
    t.check(
        &t.tool_stdin("llvm-dis", &["-o", "-"], "tmp.o.0.4.opt.bc").stdout,
        &["--check-prefix=CHECK-O1", t.source()],
    );
    t.link(&[
        "-plugin-opt=save-temps",
        "-m",
        "elf_x86_64",
        "--plugin-opt=new-pass-manager",
        "-plugin-opt=O2",
        "-r",
        "-o",
        "tmp.o",
        "tmp.bc",
    ]);
    t.check(
        &t.tool_stdin("llvm-dis", &["-o", "-"], "tmp.o.0.4.opt.bc").stdout,
        &["--check-prefix=CHECK-O2", t.source()],
    );
}

#[test]
fn opt_remarks() {
    let Some(t) = Case::new("X86/opt-remarks.ll", &["FileCheck", "llvm-as", "llvm-dis"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "-shared",
        "-plugin-opt=save-temps",
        "-plugin-opt=opt-remarks-passes=inline",
        "-plugin-opt=opt-remarks-format=yaml",
        "-plugin-opt=opt-remarks-filename=tmp.yaml",
        "tmp.o",
        "-o",
        "tmp2.o",
    ]);
    t.check(&t.tool("llvm-dis", &["tmp2.o.0.4.opt.bc", "-o", "-"]).stdout, &[t.source()]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "-shared",
        "-plugin-opt=opt-remarks-passes=inline",
        "-plugin-opt=opt-remarks-format=yaml",
        "-plugin-opt=opt-remarks-with-hotness",
        "-plugin-opt=opt-remarks-filename=tmp.hot.yaml",
        "tmp.o",
        "-o",
        "tmp2.o",
    ]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "-shared",
        "-plugin-opt=opt-remarks-passes=inline",
        "-plugin-opt=opt-remarks-format=yaml",
        "-plugin-opt=opt-remarks-with-hotness",
        "-plugin-opt=opt-remarks-hotness-threshold=300",
        "-plugin-opt=opt-remarks-filename=tmp.t300.yaml",
        "tmp.o",
        "-o",
        "tmp2.o",
    ]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "-shared",
        "-plugin-opt=opt-remarks-passes=inline",
        "-plugin-opt=opt-remarks-format=yaml",
        "-plugin-opt=opt-remarks-with-hotness",
        "-plugin-opt=opt-remarks-hotness-threshold=301",
        "-plugin-opt=opt-remarks-filename=tmp.t301.yaml",
        "tmp.o",
        "-o",
        "tmp2.o",
    ]);
    t.check(&t.read("tmp.yaml"), &[t.source(), "-check-prefix=YAML"]);
    t.check(&t.read("tmp.hot.yaml"), &[t.source(), "-check-prefix=YAML-HOT"]);
    t.check_file("tmp.t300.yaml", &[t.source(), "-check-prefix=YAML-HOT"]);
    assert_eq!(line_count(&t.read("tmp.t301.yaml")), 0);
}

#[test]
fn remarks() {
    let Some(t) = Case::new("X86/remarks.ll", &["FileCheck", "llvm-as"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.check(
        &combined_output(t.link_error(&[
            "-m",
            "elf_x86_64",
            "-plugin-opt=-pass-remarks=inline",
            "tmp.o",
            "-o",
            "tmp2.o",
        ])),
        &[t.source()],
    );
    t.check(
        &combined_output(t.link_error(&["-m", "elf_x86_64", "tmp.o", "-o", "tmp2.o"])),
        &["-allow-empty", "--check-prefix=NO-REMARK", t.source()],
    );
}

#[test]
fn slp_vectorize_pm() {
    let Some(t) = Case::new("X86/slp-vectorize-pm.ll", &["FileCheck", "llvm-dis", "opt"]) else { return };
    t.tool("opt", &["-module-summary", t.source(), "-o", "tmp.o"]);
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=thinlto",
            "--plugin-opt=new-pass-manager",
            "--plugin-opt=debug-pass-manager",
            "--plugin-opt=cache-dir=tmp.cache",
            "--plugin-opt=O0",
            "--plugin-opt=save-temps",
            "-shared",
            "-o",
            "tmp2.o",
            "tmp.o",
        ])),
        &[t.source(), "--check-prefix=CHECK-O0-SLP"],
    );
    t.check(&t.tool("llvm-dis", &["tmp.o.4.opt.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=CHECK-O0-LPV"]);
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=thinlto",
            "--plugin-opt=new-pass-manager",
            "--plugin-opt=debug-pass-manager",
            "--plugin-opt=cache-dir=tmp.cache",
            "--plugin-opt=O1",
            "--plugin-opt=save-temps",
            "-shared",
            "-o",
            "tmp3.o",
            "tmp.o",
        ])),
        &[t.source(), "--check-prefix=CHECK-O1-SLP"],
    );
    t.check(&t.tool("llvm-dis", &["tmp.o.4.opt.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=CHECK-O1-LPV"]);
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=thinlto",
            "--plugin-opt=new-pass-manager",
            "--plugin-opt=debug-pass-manager",
            "--plugin-opt=cache-dir=tmp.cache",
            "--plugin-opt=O2",
            "--plugin-opt=save-temps",
            "-shared",
            "-o",
            "tmp4.o",
            "tmp.o",
        ])),
        &[t.source(), "--check-prefix=CHECK-O2-SLP"],
    );
    t.check(&t.tool("llvm-dis", &["tmp.o.4.opt.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=CHECK-O2-LPV"]);
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=thinlto",
            "--plugin-opt=new-pass-manager",
            "--plugin-opt=debug-pass-manager",
            "--plugin-opt=cache-dir=tmp.cache",
            "--plugin-opt=O3",
            "--plugin-opt=save-temps",
            "-shared",
            "-o",
            "tmp5.o",
            "tmp.o",
        ])),
        &[t.source(), "--check-prefix=CHECK-O3-SLP"],
    );
    t.check(&t.tool("llvm-dis", &["tmp.o.4.opt.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=CHECK-O3-LPV"]);
}

#[test]
fn slp_vectorize() {
    let Some(t) = Case::new("X86/slp-vectorize.ll", &["FileCheck", "llvm-as", "llvm-dis"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.link(&["-m", "elf_x86_64", "--plugin-opt=save-temps", "-shared", "tmp.o", "-o", "tmp2.o"]);
    t.check(&t.tool("llvm-dis", &["tmp2.o.0.4.opt.bc", "-o", "-"]).stdout, &[t.source()]);
}

#[test]
fn stats_file_option() {
    let Some(t) = Case::new("X86/stats-file-option.ll", &["FileCheck", "llvm-as"]) else { return };
    if !t.llvm_assertions_enabled() {
        return;
    }
    t.tool("llvm-as", &["-o", "tmp.bc", t.source()]);
    t.link(&["-plugin-opt=stats-file=tmp2.stats", "-m", "elf_x86_64", "-r", "-o", "tmp.o", "tmp.bc"]);
    t.check_file("tmp2.stats", &[t.source()]);
    t.check(
        &combined_output(t.link_error(&[
            "-plugin-opt=stats-file=tmp2/foo.stats",
            "-m",
            "elf_x86_64",
            "-r",
            "-o",
            "tmp.o",
            "tmp.bc",
        ])),
        &["-DMSG=No such file or directory", "--check-prefix=ERROR", t.source()],
    );
}

#[test]
fn stats() {
    let Some(t) = Case::new("X86/stats.ll", &["FileCheck", "llvm-as"]) else { return };
    if !t.llvm_assertions_enabled() {
        return;
    }
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.check(
        &combined_output(t.link(&["-shared", "-m", "elf_x86_64", "-plugin-opt=-stats", "tmp.o", "-o", "tmp2"])),
        &[t.source()],
    );
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.check(
        &combined_output(t.link(&[
            "-shared",
            "-m",
            "elf_x86_64",
            "-plugin-opt=thinlto",
            "-plugin-opt=thinlto-index-only",
            "-plugin-opt=-stats",
            "tmp.o",
            "-o",
            "tmp2",
        ])),
        &[t.source()],
    );
}

#[test]
fn strip_names() {
    let Some(t) = Case::new("X86/strip_names.ll", &["FileCheck", "llvm-as", "llvm-dis"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.link(&["-m", "elf_x86_64", "--plugin-opt=save-temps", "-shared", "tmp.o", "-o", "tmp2.o"]);
    t.check(&t.tool("llvm-dis", &["tmp2.o.0.2.internalize.bc", "-o", "-"]).stdout, &[t.source()]);
    t.link(&["-m", "elf_x86_64", "--plugin-opt=emit-llvm", "-shared", "tmp.o", "-o", "tmp2.o"]);
    t.check(&t.tool("llvm-dis", &["tmp2.o", "-o", "-"]).stdout, &["--check-prefix=NONAME", t.source()]);
}

#[test]
fn time_trace() {
    let Some(t) = Case::new("X86/time-trace.ll", &["FileCheck", "llvm-as"]) else { return };
    if !t.plugin_knows("time-trace") {
        return;
    }
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.link(&["-m", "elf_x86_64", "--plugin-opt=time-trace=tmp2.json", "-shared", "tmp.o", "-o", "discarded"]);
    t.check_file("tmp2.json", &[t.source()]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=time-trace=tmp2.json",
        "--plugin-opt=time-trace-granularity=250",
        "-shared",
        "tmp.o",
        "-o",
        "discarded",
    ]);
    t.check_file("tmp2.json", &[t.source()]);
    t.write(
        "tmp4.txt",
        t.link_error(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=time-trace=tmp2.json",
            "--plugin-opt=time-trace-granularity=hello",
            "-shared",
            "tmp.o",
            "-o",
            "discarded",
        ])
        .stderr,
    );
    t.check_file("tmp4.txt", &[t.source(), "--check-prefix=ERR"]);
}

#[test]
#[ignore = "selective dynamic exports still allow LLVMgold to devirtualize the exported vtable"]
fn devirt_vcall_vis_export_dynamic_gold_1_16() {
    let Some(t) = Case::new("X86/v1.16/devirt_vcall_vis_export_dynamic.ll", &["FileCheck", "llvm-dis", "opt"]) else {
        return;
    };
    t.tool("opt", &["-thinlto-bc", "-o", "tmp2.o", t.source()]);
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=.",
            "tmp2.o",
            "-o",
            "tmp3",
        ])),
        &[t.source(), "--check-prefix=REMARK"],
    );
    t.check(&t.tool("llvm-dis", &["tmp2.o.4.opt.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=CHECK-IR"]);
    t.tool("opt", &["-thinlto-bc", "-thinlto-split-lto-unit", "-o", "tmp.o", t.source()]);
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=.",
            "tmp.o",
            "-o",
            "tmp3",
        ])),
        &[t.source(), "--check-prefix=REMARK"],
    );
    t.check(&t.tool("llvm-dis", &["tmp.o.4.opt.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=CHECK-IR"]);
    t.opt_with_guids(&["-o", "tmp4.o", t.source()]);
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=.",
            "tmp4.o",
            "-o",
            "tmp3",
        ])),
        &[t.source(), "--check-prefix=REMARK"],
    );
    t.check(&t.tool("llvm-dis", &["tmp3.0.4.opt.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=CHECK-IR"]);
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=.",
            "tmp2.o",
            "-o",
            "tmp3",
            "--export-dynamic-symbol=_ZTV1D",
        ])),
        &[t.source(), "--check-prefix=REMARK-AONLY"],
    );
    t.check(
        &t.tool("llvm-dis", &["tmp2.o.4.opt.bc", "-o", "-"]).stdout,
        &[t.source(), "--check-prefix=CHECK-AONLY-IR"],
    );
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=.",
            "tmp.o",
            "-o",
            "tmp3",
            "--export-dynamic-symbol=_ZTV1D",
        ])),
        &[t.source(), "--check-prefix=REMARK-AONLY"],
    );
    t.check(&t.tool("llvm-dis", &["tmp.o.4.opt.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=CHECK-AONLY-IR"]);
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=.",
            "tmp4.o",
            "-o",
            "tmp3",
            "--export-dynamic-symbol=_ZTV1D",
        ])),
        &[t.source(), "--check-prefix=REMARK-AONLY"],
    );
    t.check(
        &t.tool("llvm-dis", &["tmp3.0.4.opt.bc", "-o", "-"]).stdout,
        &[t.source(), "--check-prefix=CHECK-AONLY-IR"],
    );
    t.write("tmp.list", "{ _ZTV1D; };\n");
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=.",
            "tmp2.o",
            "-o",
            "tmp3",
            "--dynamic-list=tmp.list",
        ])),
        &[t.source(), "--check-prefix=REMARK-AONLY"],
    );
    t.check(
        &t.tool("llvm-dis", &["tmp2.o.4.opt.bc", "-o", "-"]).stdout,
        &[t.source(), "--check-prefix=CHECK-AONLY-IR"],
    );
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=.",
            "tmp.o",
            "-o",
            "tmp3",
            "--dynamic-list=tmp.list",
        ])),
        &[t.source(), "--check-prefix=REMARK-AONLY"],
    );
    t.check(&t.tool("llvm-dis", &["tmp.o.4.opt.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=CHECK-AONLY-IR"]);
    t.check(
        &combined_output(t.link(&[
            "-m",
            "elf_x86_64",
            "--plugin-opt=whole-program-visibility",
            "--plugin-opt=save-temps",
            "--plugin-opt=-pass-remarks=.",
            "tmp4.o",
            "-o",
            "tmp3",
            "--dynamic-list=tmp.list",
        ])),
        &[t.source(), "--check-prefix=REMARK-AONLY"],
    );
    t.check(
        &t.tool("llvm-dis", &["tmp3.0.4.opt.bc", "-o", "-"]).stdout,
        &[t.source(), "--check-prefix=CHECK-AONLY-IR"],
    );
}

#[test]
fn vectorize() {
    let Some(t) = Case::new("X86/vectorize.ll", &["FileCheck", "llvm-as", "llvm-dis"]) else { return };
    t.tool("llvm-as", &[t.source(), "-o", "tmp.o"]);
    t.link(&["-m", "elf_x86_64", "--plugin-opt=save-temps", "-shared", "tmp.o", "-o", "tmp2.o"]);
    t.check(&t.tool("llvm-dis", &["tmp2.o.0.4.opt.bc", "-o", "-"]).stdout, &[t.source()]);
    t.link(&[
        "-m",
        "elf_x86_64",
        "--plugin-opt=save-temps",
        "--plugin-opt=-vectorize-loops=0",
        "-shared",
        "tmp.o",
        "-o",
        "tmp3.so",
    ]);
    t.check(&t.tool("llvm-dis", &["tmp3.so.0.4.opt.bc", "-o", "-"]).stdout, &[t.source(), "--check-prefix=NOVEC"]);
}
