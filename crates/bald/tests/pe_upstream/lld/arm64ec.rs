//! ARM64EC images (stage 1: plain EC images), checked with the upstream
//! fixtures' runs that need neither ARM64X images nor lld-link's wording.

use crate::run::{Case, cmd};

fn assemble_codemap_inputs(test: &mut Case) {
    test.exec(&["split-file", "%s", "%t.dir"]);
    test.cd("%t.dir");
    test.assemble("-triple=arm64ec-windows", "arm64ec-func-sym.s", "arm64ec-func-sym.obj");
    test.assemble("-triple=arm64ec-windows", "arm64ec-func-sym2.s", "arm64ec-func-sym2.obj");
    test.assemble("-triple=arm64ec-windows", "data-sec.s", "data-sec.obj");
    test.assemble("-triple=arm64ec-windows", "data-sec2.s", "data-sec2.obj");
    test.assemble("-triple=arm64ec-windows", "empty-sec.s", "arm64ec-empty-sec.obj");
    test.assemble("-triple=x86_64-windows", "x86_64-func-sym.s", "x86_64-func-sym.obj");
    test.assemble("-triple=x86_64-windows", "empty-sec.s", "x86_64-empty-sec.obj");
    test.assemble("-triple=arm64ec-windows", "%S/Inputs/loadconfig-arm64ec.s", "loadconfig-arm64ec.obj");
}

/// arm64ec-codemap.test's ARM64EC runs: each machine's code on pages of its
/// own, data merged into code ahead of it, and the code map's ranges.
#[test]
fn code_map_orders_and_describes_each_machines_code() {
    let Some(mut test) = Case::start("COFF/arm64ec-codemap.test", &["aarch64", "x86"], &[]) else { return };
    assemble_codemap_inputs(&mut test);
    let common = ["loadconfig-arm64ec.obj", "-dll", "-noentry"];
    let link = |test: &mut Case, out: &str, inputs: &[&str], extra: &[&str]| {
        let args: Vec<&str> =
            [&[out, "-machine:arm64ec"][..], inputs, &common, extra].into_iter().flatten().copied().collect();
        test.link(&args);
    };
    let both = ["arm64ec-func-sym.obj", "x86_64-func-sym.obj"];
    link(&mut test, "-out:test.dll", &both, &[]);
    test.readobj(&["--coff-load-config", "test.dll"], &["-check-prefix=CODEMAP", "%s"]);
    test.objdump(&["-d", "test.dll"], &["-check-prefix=DISASM", "%s"]);
    link(&mut test, "-out:test2.dll", &["x86_64-func-sym.obj", "arm64ec-func-sym.obj"], &[]);
    test.readobj(&["--coff-load-config", "test2.dll"], &["-check-prefix=CODEMAP", "%s"]);
    test.objdump(&["-d", "test2.dll"], &["-check-prefix=DISASM", "%s"]);
    let empty = ["x86_64-empty-sec.obj", "arm64ec-empty-sec.obj", "arm64ec-func-sym.obj", "x86_64-func-sym.obj"];
    link(&mut test, "-out:test3.dll", &empty, &[]);
    test.readobj(&["--coff-load-config", "test3.dll"], &["-check-prefix=CODEMAP", "%s"]);
    link(&mut test, "-out:testm.dll", &both, &["-merge:test=.text"]);
    test.readobj(&["--coff-load-config", "testm.dll"], &["-check-prefix=CODEMAPM", "%s"]);
    test.objdump(&["-d", "testm.dll"], &["-check-prefix=DISASMM", "%s"]);
    let merged = ["-merge:test=.testdata", "-merge:.text=.testdata"];
    link(&mut test, "-out:testcm.dll", &["x86_64-func-sym.obj", "data-sec.obj"], &merged);
    test.readobj(&["--coff-load-config", "testcm.dll"], &["-check-prefix=CODEMAPCM", "%s"]);
    test.objdump(&["-d", "testcm.dll"], &["-check-prefix=DISASMCM", "%s"]);
    link(&mut test, "-out:testms.dll", &["arm64ec-func-sym.obj", "arm64ec-func-sym2.obj"], &[]);
    test.readobj(&["--coff-load-config", "testms.dll"], &["-check-prefix=CODEMAPMS", "%s"]);
    test.objdump(&["-d", "testms.dll"], &["-check-prefix=DISASMMS", "%s"]);
    test.assemble("-triple=arm64ec-windows", "entry-thunk.s", "entry-thunk.obj");
    link(&mut test, "-out:testpad.dll", &["entry-thunk.obj"], &["-include:func"]);
    test.readobj(&["--coff-load-config", "testpad.dll"], &["-check-prefix=CODEMAPPAD", "%s"]);
}

/// Data merged into a code section goes ahead of its code, which starts the
/// next page (arm64ec-codemap.test's testdm without `-merge:.rdata=test`:
/// Bald puts linker-made tables and late merges after a code section's code).
#[test]
fn data_merged_into_code_goes_first() {
    let Some(mut test) = Case::start("COFF/arm64ec-codemap.test", &["aarch64", "x86"], &[]) else { return };
    assemble_codemap_inputs(&mut test);
    test.link(&[
        "-out:testd.dll",
        "-machine:arm64ec",
        "arm64ec-func-sym.obj",
        "x86_64-func-sym.obj",
        "data-sec.obj",
        "data-sec2.obj",
        "loadconfig-arm64ec.obj",
        "-dll",
        "-noentry",
        "-merge:.testdata=.text",
    ]);
    test.run(&[cmd(&["llvm-readobj", "--coff-load-config", "testd.dll"]).output("%t.cfg")]);
    let config = String::from_utf8_lossy(&test.read("%t.cfg")).into_owned();
    let map: Vec<&str> = config.lines().skip_while(|line| !line.contains("CodeMap [")).skip(1).take(4).collect();
    let map: Vec<String> = map.iter().map(|line| line.split_whitespace().collect::<Vec<_>>().join(" ")).collect();
    // As lld-link 23 lays this link out.
    assert_eq!(
        map,
        ["0x2000 - 0x2008 ARM64EC", "0x3000 - 0x3006 X64", "0x7000 - 0x7008 ARM64EC", "0x8000 - 0x8006 X64"]
    );
    test.run(&[cmd(&["llvm-objdump", "-s", "--section=.text", "testd.dll"]).output("%t.text")]);
    let text = String::from_utf8_lossy(&test.read("%t.text")).into_owned();
    assert!(text.contains("180001000 01000000 00000000 02000000 00000000"), "{text}");
}

/// pdata-arm64ec.test's ARM64EC runs: `.pdata` holds the ARM64 records, the
/// extra RFE table, ahead of the x64 ones, the exception directory.
#[test]
fn pdata_splits_arm64_and_x64_records() {
    let Some(mut test) = Case::start("COFF/pdata-arm64ec.test", &["aarch64", "x86"], &[]) else { return };
    test.exec(&["split-file", "%s", "%t.dir"]);
    test.cd("%t.dir");
    test.assemble("-triple=arm64ec-windows", "arm64ec-func-sym.s", "arm64ec-func-sym.obj");
    test.assemble("-triple=x86_64-windows", "x86_64-func-sym.s", "x86_64-func-sym.obj");
    test.assemble("-triple=arm64ec-windows", "%p/Inputs/loadconfig-arm64ec.s", "loadconfig-arm64ec.obj");
    let link = |test: &mut Case, out: &str, inputs: &[&str]| {
        let tail = ["loadconfig-arm64ec.obj", "-dll", "-noentry"];
        test.link(&[&[out, "-machine:arm64ec"][..], inputs, &tail].concat());
    };
    link(&mut test, "-out:test1.dll", &["arm64ec-func-sym.obj"]);
    test.readobj(&["--coff-load-config", "test1.dll"], &["-check-prefix=LOADCFG", "%s"]);
    test.readobj(&["--headers", "test1.dll"], &["-check-prefix=NODIR", "%s"]);
    test.objdump(&["-s", "--section=.pdata", "test1.dll"], &["-check-prefix=DATA", "%s"]);
    link(&mut test, "-out:test2.dll", &["x86_64-func-sym.obj"]);
    test.readobj(&["--coff-load-config", "test2.dll"], &["-check-prefix=NOLOADCFG", "%s"]);
    test.readobj(&["--headers", "test2.dll"], &["-check-prefix=DIR", "%s"]);
    test.objdump(&["-s", "--section=.pdata", "test2.dll"], &["-check-prefix=DATA2", "%s"]);
    for (out, inputs) in [
        ("test3.dll", ["arm64ec-func-sym.obj", "x86_64-func-sym.obj"]),
        ("test5.dll", ["x86_64-func-sym.obj", "arm64ec-func-sym.obj"]),
    ] {
        link(&mut test, &format!("-out:{out}"), &inputs);
        test.readobj(&["--coff-load-config", out], &["-check-prefix=LOADCFG2", "%s"]);
        test.readobj(&["--headers", out], &["-check-prefix=DIR2", "%s"]);
        test.objdump(&["-s", "--section=.pdata", out], &["-check-prefix=DATA3", "%s"]);
    }
}

/// arm64ec.test's ARM64EC runs: the image's header names x64, the link takes
/// x64, ARM64 and ARM64X objects in command-line order, and an ARM64EC object
/// needs /MACHINE:ARM64EC, in Bald's wording.
#[test]
fn arm64ec_links_take_x64_arm64_and_arm64x_objects() {
    let Some(mut test) = Case::start("COFF/arm64ec.test", &["aarch64", "x86"], &[]) else { return };
    test.exec(&["split-file", "%s", "%t.dir"]);
    test.cd("%t.dir");
    test.assemble("-triple=aarch64-windows", "arm64-data-sym.s", "arm64-data-sym.obj");
    test.assemble("-triple=arm64ec-windows", "arm64ec-data-sym.s", "arm64ec-data-sym.obj");
    test.assemble("-triple=x86_64-windows", "x86_64-data-sym.s", "x86_64-data-sym.obj");
    test.assemble("-triple=i686-windows", "x86_64-data-sym.s", "i686-data-sym.obj");
    test.exec(&["llvm-cvtres", "-machine:arm64x", "-out:arm64x-resource.obj", "%S/Inputs/resource.res"]);
    test.link(&["-out:test.dll", "-machine:arm64ec", "arm64ec-data-sym.obj", "-dll", "-noentry"]);
    test.readobj(&["--file-headers", "test.dll"], &["-check-prefix=ARM64EC-HEADER", "%s"]);
    test.link(&["-out:test.dll", "-machine:arm64", "arm64x-resource.obj", "-dll", "-noentry"]);
    let mixed = ["arm64ec-data-sym.obj", "x86_64-data-sym.obj", "arm64x-resource.obj"];
    test.link(&[&["-out:test.dll", "-machine:arm64ec"][..], &mixed, &["-dll", "-noentry"]].concat());
    test.readobj(&["--file-headers", "test.dll"], &["-check-prefix=ARM64EC-HEADER", "%s"]);
    test.readobj(&["--hex-dump=.data", "test.dll"], &["-check-prefix=ARM64EC-DATA", "%s"]);
    let all = ["x86_64-data-sym.obj", "arm64-data-sym.obj", "arm64ec-data-sym.obj", "arm64x-resource.obj"];
    test.link(&[&["-out:test.dll", "-machine:arm64ec"][..], &all, &["-dll", "-noentry"]].concat());
    test.readobj(&["--file-headers", "test.dll"], &["-check-prefix=ARM64EC-HEADER", "%s"]);
    test.readobj(&["--hex-dump=.data", "test.dll"], &["-check-prefix=ARM64X-DATA", "%s"]);
    for inputs in [
        &["-machine:arm64", "arm64-data-sym.obj", "arm64ec-data-sym.obj"][..],
        &["-machine:arm64", "arm64-data-sym.obj", "x86_64-data-sym.obj"],
        &["i686-data-sym.obj", "arm64ec-data-sym.obj"],
        &["arm64-data-sym.obj", "arm64x-resource.obj", "x86_64-data-sym.obj"],
    ] {
        test.run(&[cmd(&[&["lld-link", "-out:test.dll"][..], inputs, &["-dll", "-noentry"]].concat()).fails()]);
    }
    for inputs in [
        &["arm64ec-data-sym.obj"][..],
        &["x86_64-data-sym.obj", "arm64ec-data-sym.obj"],
        &["arm64-data-sym.obj", "arm64ec-data-sym.obj"],
        &["arm64-data-sym.obj", "arm64x-resource.obj", "arm64ec-data-sym.obj"],
    ] {
        let args = [&["lld-link", "-out:test.dll"][..], inputs, &["-dll", "-noentry"]].concat();
        test.run(&[cmd(&args).fails().error("%t.err")]);
        let error = String::from_utf8_lossy(&test.read("%t.err")).into_owned();
        assert!(error.contains("arm64ec-data-sym.obj") && error.contains("/MACHINE:ARM64EC"), "{error}");
    }
}

/// An exported ARM64EC function's export table entry is its export thunk,
/// in `.hexpthk`, which redirects to it; x64 functions export as they are.
#[test]
fn exported_arm64ec_functions_get_export_thunks() {
    let Some(mut test) = Case::start("COFF/arm64ec-codemap.test", &["aarch64", "x86"], &[]) else { return };
    assemble_codemap_inputs(&mut test);
    let args = ["-out:exp.dll", "arm64ec-func-sym.obj", "-export:arm64ec_func_sym"];
    test.link(&[&["-machine:arm64ec", "-dll", "-noentry", "-noimplib", "loadconfig-arm64ec.obj"][..], &args].concat());
    let exports = normalized(&mut test, &["llvm-readobj", "--coff-exports", "--coff-load-config", "exp.dll"]);
    assert!(exports.contains("Name: arm64ec_func_sym\nRVA: 0x2000\n"), "{exports}");
    assert!(exports.contains("RedirectionMetadata [\n0x2000 -> 0x1000\n]"), "{exports}");
    test.link(&[
        "-out:x64.dll",
        "-machine:arm64ec",
        "-dll",
        "-noentry",
        "-noimplib",
        "loadconfig-arm64ec.obj",
        "x86_64-func-sym.obj",
        "-export:x86_64_func_sym",
    ]);
}

/// Stage 2's inputs from arm64ec-lib.test: ARM64EC, x64 and ARM64 objects
/// and the libraries made of them.
fn assemble_lib_inputs(test: &mut Case) {
    test.exec(&["split-file", "%s", "%t.dir"]);
    test.cd("%t.dir");
    for name in ["symref", "nsymref", "sym", "ref-alias", "ref-thunk", "func"] {
        test.assemble("-triple=arm64ec-windows", &format!("{name}.s"), &format!("{name}-arm64ec.obj"));
    }
    test.assemble("-triple=aarch64-windows", "nsym.s", "nsym-aarch64.obj");
    test.assemble("-triple=x86_64-windows", "sym.s", "sym-x86_64.obj");
    test.assemble("-triple=x86_64-windows", "func-x86_64.s", "func-x86_64.obj");
    test.assemble("-triple=arm64ec-windows", "%S/Inputs/loadconfig-arm64ec.s", "loadconfig-arm64ec.obj");
    test.exec(&["llvm-lib", "-machine:arm64ec", "-out:sym-arm64ec.lib", "sym-arm64ec.obj", "nsym-aarch64.obj"]);
    test.exec(&["llvm-lib", "-machine:amd64", "-out:sym-x86_64.lib", "sym-x86_64.obj"]);
    test.exec(&["llvm-lib", "-machine:arm64ec", "-out:func.lib", "func-arm64ec.obj"]);
    test.exec(&["llvm-lib", "-machine:arm64ec", "-out:func-x86_64.lib", "func-x86_64.obj"]);
    test.exec(&["llvm-lib", "-machine:arm64ec", "-out:func-imp.lib", "-def:func.def"]);
}

/// arm64ec-lib.test's ARM64EC runs: an ARM64EC link reads a library's
/// `/<ECSYMBOLS>/` index, not its native one; an anti-dependency alias
/// fetches a member as an undefined name does, and a real definition replaces
/// it; and a library does not offer a function whose other spelling (`f`,
/// `#f`) a library read earlier offers. Bald's ARM64 objects share the EC
/// namespace, so the run mixing in a native reference stays out.
#[test]
fn ec_libraries_and_anti_dependencies() {
    let Some(mut test) = Case::start("COFF/arm64ec-lib.test", &["aarch64", "x86"], &[]) else { return };
    assemble_lib_inputs(&mut test);
    let link = |test: &mut Case, out: &str, inputs: &[&str]| {
        test.link(&[&[out, "-machine:arm64ec", "-dll", "-noentry"][..], inputs].concat());
    };
    link(&mut test, "-out:test.dll", &["symref-arm64ec.obj", "sym-arm64ec.lib", "loadconfig-arm64ec.obj"]);
    link(&mut test, "-out:test2.dll", &["symref-arm64ec.obj", "sym-x86_64.lib", "loadconfig-arm64ec.obj"]);
    let native_only = ["-machine:arm64ec", "-dll", "-noentry", "nsymref-arm64ec.obj", "sym-arm64ec.lib"];
    let args = [&["lld-link", "-out:test-err.dll"][..], &native_only, &["loadconfig-arm64ec.obj"]].concat();
    test.run(&[cmd(&args).fails().error("%t.err")]);
    let error = String::from_utf8_lossy(&test.read("%t.err")).into_owned();
    assert!(error.contains("undefined symbol `nsym`"), "{error}");
    let lc = "loadconfig-arm64ec.obj";
    let thunk = "ref-thunk-arm64ec.obj";
    let ec: [(&str, &[&str]); 9] = [
        ("ref-alias-1.dll", &["ref-alias-arm64ec.obj", "func.lib", lc]),
        ("ref-alias-2.dll", &["func.lib", "ref-alias-arm64ec.obj", lc]),
        ("ref-thunk-1.dll", &[thunk, "func.lib", lc]),
        ("ref-thunk-2.dll", &["func.lib", thunk, lc]),
        ("ref-thunk-3.dll", &["func.lib", lc, "func-x86_64.lib", "func-imp.lib", thunk]),
        ("ref-thunk-4.dll", &[thunk, "func.lib", lc, "func-x86_64.lib", "func-imp.lib"]),
        ("impl.dll", &["func-x86_64.lib", "func-arm64ec.obj", thunk, lc]),
        ("start-lib-1.dll", &[thunk, "-start-lib", "func-arm64ec.obj", "-end-lib", lc]),
        (
            "start-lib-2.dll",
            &[
                thunk,
                "-start-lib",
                "func-arm64ec.obj",
                "-end-lib",
                lc,
                "-start-lib",
                "func-x86_64.obj",
                "-end-lib",
                "func-imp.lib",
            ],
        ),
    ];
    for (out, inputs) in ec {
        link(&mut test, &format!("-out:{out}"), inputs);
        test.objdump(&["-d", out], &["-check-prefix=DISASM", "%s"]);
        test.readobj(&["--hex-dump=.test", out], &["-check-prefix=TESTSEC", "%s"]);
    }
    for (out, inputs) in
        [("ref-x86-1.dll", [thunk, "func-x86_64.lib", lc]), ("ref-x86-2.dll", ["func-x86_64.lib", thunk, lc])]
    {
        link(&mut test, &format!("-out:{out}"), &inputs);
        test.objdump(&["-d", out], &["-check-prefix=DISASM-X86", "%s"]);
        test.readobj(&["--hex-dump=.test", out], &["-check-prefix=TESTSEC", "%s"]);
    }
}

/// arm64ec-entry-mangle.test's runs a plain ARM64EC image can link: the
/// entry point, found by its plain name, its ARM64EC name, a `.drectve` or a
/// library, is ARM64EC code the loader enters through an x64 export thunk;
/// an x64 object's undefined `func` reaches ARM64EC `#func`, from an object
/// or a library; an x64 entry point is its own; and a missing `#func` entry
/// is an error, in Bald's wording. Exports of ARM64EC functions need export
/// thunks for exports, which later stages add.
#[test]
fn ec_entry_points_and_x64_references_find_arm64ec_names() {
    let Some(mut test) = Case::start("COFF/arm64ec-entry-mangle.test", &["aarch64", "x86"], &[]) else { return };
    test.exec(&["split-file", "%s", "%t.dir"]);
    test.cd("%t.dir");
    for name in [
        "demangled-dll-main",
        "mangled-dll-main",
        "demangled-func",
        "mangled-func",
        "demangled-entry-drectve",
        "ref-demangled",
    ] {
        test.assemble("-triple=arm64ec-windows", &format!("{name}.s"), &format!("{name}.obj"));
    }
    test.assemble("-triple=x86_64-windows", "demangled-dll-main.s", "x64-dll-main.obj");
    test.assemble("-triple=x86_64-windows", "ref-demangled.s", "ref-x64.obj");
    test.assemble("-triple=arm64ec-windows", "%S/Inputs/loadconfig-arm64ec.s", "loadconfig-arm64ec.obj");
    test.exec(&["llvm-lib", "-machine:arm64ec", "-out:func.lib", "mangled-func.obj"]);
    test.exec(&["llvm-lib", "-machine:arm64ec", "-out:dllmain.lib", "mangled-dll-main.obj"]);
    let base = ["-machine:arm64ec", "-dll", "loadconfig-arm64ec.obj"];
    for inputs in [
        &["demangled-dll-main.obj"][..],
        &["mangled-dll-main.obj"],
        &["dllmain.lib"],
        &["demangled-func.obj", "-entry:func"],
        &["mangled-func.obj", "-entry:func"],
        &["mangled-func.obj", "demangled-entry-drectve.obj"],
        &["func.lib", "-entry:func"],
        &["mangled-func.obj", "-entry:#func"],
    ] {
        test.link(&[&["-out:entry.dll"][..], &base, inputs].concat());
        test.objdump(&["-d", "entry.dll"], &["-check-prefix=DISASM", "%s"]);
    }
    for inputs in [["mangled-func.obj", "ref-x64.obj"], ["func.lib", "ref-x64.obj"]] {
        test.link(&[&["-out:x64-ref.dll", "-noentry"][..], &base, &inputs].concat());
        test.objdump(&["-d", "x64-ref.dll"], &["-check-prefix=DISASM2", "%s"]);
    }
    // An exported function goes through its export thunk, whichever its
    // spelling, and a plain reference reaches an exported `#f`.
    for inputs in [
        &["demangled-func.obj", "-export:func"][..],
        &["mangled-func.obj", "-export:func"],
        &["mangled-func.obj", "-export:#func"],
        &["mangled-func.obj", "ref-demangled.obj", "-export:#func"],
    ] {
        test.link(&[&["-out:export.dll", "-noentry"][..], &base, inputs].concat());
        test.objdump(&["-d", "export.dll"], &["-check-prefix=DISASM", "%s"]);
    }
    test.link(&[&["-out:test.dll"][..], &base, &["x64-dll-main.obj"]].concat());
    test.objdump(&["-d", "test.dll"], &["-check-prefix=DISASM-X64", "%s"]);
    for extra in [&["-entry:#func"][..], &["-noentry", "-export:#func"]] {
        let args = [&["lld-link", "-out:test.dll"][..], &base, &["demangled-func.obj"], extra].concat();
        test.run(&[cmd(&args).fails().error("%t.err")]);
        let error = String::from_utf8_lossy(&test.read("%t.err")).into_owned();
        assert!(error.contains("#func") && error.contains("undefined"), "{error}");
    }
}

/// arm64ec-invalid-name.s's library run: a C++ name LLVM's demangler cannot
/// read has no other ARM64EC spelling, in a library's EC index too.
#[test]
fn unreadable_cpp_names_in_ec_indexes_link() {
    let Some(mut test) = Case::start("COFF/arm64ec-invalid-name.s", &["aarch64"], &[]) else { return };
    test.assemble("-triple=arm64ec-windows", "%s", "%t.obj");
    test.assemble("-triple=arm64ec-windows", "%S/Inputs/loadconfig-arm64ec.s", "%t-loadconfig.obj");
    test.exec(&["llvm-lib", "-machine:arm64ec", "-out:%t.lib", "%t.obj"]);
    test.link(&["-machine:arm64ec", "-dll", "-noentry", "%t-loadconfig.obj", "%t.lib"]);
    // Its import library cannot name such a function's import, in Bald's words.
    let args = ["lld-link", "-machine:arm64ec", "-dll", "-noentry", "-export:?func", "%t-loadconfig.obj", "%t.obj"];
    test.run(&[cmd(&args).fails().error("%t.err")]);
    let error = String::from_utf8_lossy(&test.read("%t.err")).into_owned();
    assert!(error.contains("invalid ARM64EC function name `?func`"), "{error}");
}

/// An anti-dependency resolves through a strong definition in a COMDAT
/// /OPT:REF collected, as lld-link resolves names before it collects
/// anything: a real ARM64EC object's guest exit thunk refers to `f`, which
/// aliases `#f`; unreferenced, both are collected. x64 links alike.
#[test]
fn anti_dependencies_reach_collected_definitions() {
    let Some(mut test) = Case::start("COFF/arm64ec-lib.test", &["aarch64", "x86"], &[]) else { return };
    test.exec(&["split-file", "%s", "%t.dir"]);
    test.cd("%t.dir");
    let definition = ".section .text,\"xr\",discard,\"#func\"\n.globl \"#func\"\n\"#func\":\n";
    let reference = ".weak_anti_dep func\n.set func, \"#func\"\n.weak_anti_dep \"#func\"\n.set \"#func\", thunk\n\
                     .section .thnk,\"xr\",discard,thunk\nthunk:\n";
    std::fs::write(test.path("def.s"), format!("{definition}    ret\n")).unwrap();
    std::fs::write(test.path("def64.s"), format!("{definition}    retq\n")).unwrap();
    std::fs::write(test.path("ref.s"), format!("{reference}    adrp x0, func\n    ret\n")).unwrap();
    std::fs::write(test.path("ref64.s"), format!("{reference}    leaq func(%rip), %rax\n    retq\n")).unwrap();
    test.assemble("-triple=arm64ec-windows", "def.s", "def.obj");
    test.assemble("-triple=arm64ec-windows", "ref.s", "ref.obj");
    test.assemble("-triple=x86_64-windows", "def64.s", "def64.obj");
    test.assemble("-triple=x86_64-windows", "ref64.s", "ref64.obj");
    test.assemble("-triple=arm64ec-windows", "%S/Inputs/loadconfig-arm64ec.s", "loadconfig-arm64ec.obj");
    for inputs in [["def.obj", "ref.obj"], ["ref.obj", "def.obj"]] {
        let base = ["-out:ec.dll", "-machine:arm64ec", "-dll", "-noentry", "loadconfig-arm64ec.obj"];
        test.link(&[&base[..], &inputs].concat());
    }
    test.link(&["-out:x64.dll", "-machine:x64", "-dll", "-noentry", "def64.obj", "ref64.obj"]);
}

/// arm64ec-entry-thunk.s's ARM64EC runs: each live function with an entry
/// thunk (`.hybmp$x`, in its object or another) has the thunk's offset in
/// the four bytes ahead of it, whatever its alignment; the thunk stays live
/// and leaves the image's sections; and identical functions fold only when
/// their thunks are the same.
#[test]
fn entry_thunk_offsets_precede_their_functions() {
    let Some(mut test) = Case::start("COFF/arm64ec-entry-thunk.s", &["aarch64"], &[]) else { return };
    test.exec(&["split-file", "%s", "%t.dir"]);
    test.cd("%t.dir");
    test.assemble("-triple=arm64ec-windows", "%S/Inputs/loadconfig-arm64ec.s", "loadcfg.obj");
    for name in [
        "test-simple",
        "test-split-func",
        "test-split-thunk",
        "test-split-hybmp",
        "test-split-data",
        "test-align",
        "test-icf-thunk",
        "test-icf-diff-thunk",
        "test-icf-both",
    ] {
        test.assemble("-triple=arm64ec-windows", &format!("{name}.s"), &format!("{name}.obj"));
    }
    let link = |test: &mut Case, out: &str, inputs: &[&str]| {
        test.link(&[&[out, "-machine:arm64ec", "-dll", "-noentry", "loadcfg.obj"][..], inputs].concat());
    };
    link(&mut test, "-out:out-simple.dll", &["test-simple.obj"]);
    test.objdump(&["-d", "out-simple.dll"], &["--check-prefix=DISASM", "%s"]);
    test.readobj(&["--sections", "out-simple.dll"], &["--check-prefix=HYBMP", "%s"]);
    let split = ["test-split-func.obj", "test-split-thunk.obj", "test-split-data.obj", "test-split-hybmp.obj"];
    link(&mut test, "-out:out-split.dll", &split);
    test.objdump(&["-d", "out-split.dll"], &["--check-prefix=DISASM", "%s"]);
    for (name, prefix) in [
        ("test-align", "ALIGN"),
        ("test-icf-thunk", "ICF-THUNK"),
        ("test-icf-diff-thunk", "ICF-DIFF-THUNK"),
        ("test-icf-both", "DISASM"),
    ] {
        let out = format!("out-{}.dll", name.trim_start_matches("test-"));
        link(&mut test, &format!("-out:{out}"), &[&format!("{name}.obj")]);
        test.objdump(&["-d", &out], &[&format!("--check-prefix={prefix}"), "%s"]);
    }
}

/// arm64ec-hybmp.s's runs, in Bald's wording: a function with an entry thunk
/// must start a COMDAT section, live or not; its or its thunk's missing
/// definition is an undefined symbol; an entry of unknown type is ignored
/// with a warning; and a `.hybmp$x` that is not a list of entries is an error.
#[test]
fn hybrid_maps_are_checked() {
    let Some(mut test) = Case::start("COFF/arm64ec-hybmp.s", &["aarch64"], &[]) else { return };
    test.exec(&["split-file", "%s", "%t.dir"]);
    test.cd("%t.dir");
    for (name, message) in [
        ("text-func", "ARM64EC function `func` has an entry thunk but does not start a COMDAT section"),
        ("offset-func", "ARM64EC function `func` has an entry thunk but does not start a COMDAT section"),
        ("undef-func", "undefined symbol `func`"),
        ("undef-thunk", "undefined symbol `thunk`"),
        ("invalid-size", ".hybmp$x section of 8 bytes is not a list of 12-byte entries"),
        ("invalid-type", "warning: invalid-type.obj: ignoring .hybmp$x entry of unknown type 3"),
    ] {
        test.assemble("-triple=arm64ec-windows", &format!("{name}.s"), &format!("{name}.obj"));
        let object = format!("{name}.obj");
        let args = ["lld-link", "-machine:arm64ec", "-dll", "-noentry", "-out:test.dll", object.as_str()];
        let step = if name == "invalid-type" { cmd(&args) } else { cmd(&args).fails() };
        test.run(&[step.error("%t.err")]);
        let error = String::from_utf8_lossy(&test.read("%t.err")).into_owned();
        assert!(error.contains(message), "{error}");
    }
}

/// arm64ec-patchable-thunks.test's ARM64EC runs: a reference to `EXP+f`
/// gets an export thunk in `.hexpthk` jumping to hybrid patchable function
/// `f$hp_target`, which it keeps live, with its x64 code range and its
/// redirection; a weak alias reaches it too; and with no `f$hp_target` the
/// reference is undefined, in Bald's wording.
#[test]
fn patchable_functions_get_export_thunks() {
    let Some(mut test) = Case::start("COFF/arm64ec-patchable-thunks.test", &["aarch64", "x86"], &[]) else { return };
    test.exec(&["split-file", "%s", "%t.dir"]);
    test.cd("%t.dir");
    for name in ["arm64ec-patchable", "arm64ec-alias", "test-sec"] {
        test.assemble("-triple=arm64ec-windows", &format!("{name}.s"), &format!("{name}.obj"));
    }
    test.assemble("-triple=arm64ec-windows", "%S/Inputs/loadconfig-arm64ec.s", "loadconfig-arm64ec.obj");
    for (out, input) in [("test.dll", "arm64ec-patchable.obj"), ("test2.dll", "arm64ec-alias.obj")] {
        let output = format!("-out:{out}");
        test.link(&[&output, "-machine:arm64ec", input, "test-sec.obj", "loadconfig-arm64ec.obj", "-dll", "-noentry"]);
        test.objdump(&["-d", out], &["-check-prefix=PATCH-DISASM", "%s"]);
        test.readobj(&["--hex-dump=.test", out], &["-check-prefix=RVA", "%s"]);
        test.readobj(&["--coff-load-config", out], &["-check-prefix=PATCH-CHPE", "%s"]);
    }
    let inputs = ["arm64ec-alias.obj", "test-sec.obj", "loadconfig-arm64ec.obj", "-export:patchable_func"];
    test.link(&[&["-out:test3.dll", "-machine:arm64ec", "-dll", "-noentry"][..], &inputs].concat());
    test.objdump(&["-d", "test3.dll"], &["-check-prefix=PATCH-DISASM", "%s"]);
    test.readobj(&["--hex-dump=.test", "test3.dll"], &["-check-prefix=RVA", "%s"]);
    test.readobj(&["--coff-load-config", "test3.dll"], &["-check-prefix=PATCH-CHPE", "%s"]);
    let args = ["lld-link", "-out:test4.dll", "-machine:arm64ec", "test-sec.obj", "loadconfig-arm64ec.obj"];
    test.run(&[cmd(&[&args[..], &["-dll", "-noentry"]].concat()).fails().error("%t.err")]);
    let error = String::from_utf8_lossy(&test.read("%t.err")).into_owned();
    assert!(error.contains("undefined symbol `EXP+#patchable_func`"), "{error}");
}

/// arm64ec-cust-export-thunk.s's hybrid patchable run: an x64 `EXP+f` an
/// object defines is the export thunk, whose code range and redirection the
/// image describes, and keeps `f$hp_target` live.
#[test]
fn custom_export_thunks_are_described() {
    let Some(mut test) = Case::start("COFF/arm64ec-cust-export-thunk.s", &["aarch64", "x86"], &[]) else { return };
    test.exec(&["split-file", "%s", "%t.dir"]);
    test.cd("%t.dir");
    test.assemble("-triple=arm64ec-windows", "hp-func.s", "hp-func.obj");
    test.assemble("-triple=x86_64-windows", "thunk.s", "thunk.obj");
    test.assemble("-triple=arm64ec-windows", "%S/Inputs/loadconfig-arm64ec.s", "loadconfig-arm64ec.obj");
    let inputs = ["hp-func.obj", "thunk.obj", "loadconfig-arm64ec.obj", "-dll", "-noentry"];
    test.link(&[&["-out:out2.dll", "-machine:arm64ec"][..], &inputs].concat());
    test.objdump(&["-d", "out2.dll"], &["--check-prefix=DISASM", "%s"]);
    test.readobj(&["--coff-load-config", "out2.dll"], &["--check-prefix=CHPE", "%s"]);
}

/// arm64ec-range-thunks.test's ARM64EC run: an ARM64EC branch out of reach
/// goes through a thunk after its section, which stays ARM64EC code in the
/// code map, with the x64 code between on pages of its own. Bald pads an
/// island to its section's alignment, so the last function starts four
/// bytes after lld-link's.
#[test]
fn range_extension_thunks_stay_arm64ec_code() {
    let Some(mut test) = Case::start("COFF/arm64ec-range-thunks.s", &["aarch64", "x86"], &[]) else { return };
    test.exec(&["split-file", "%s", "%t.dir"]);
    test.cd("%t.dir");
    test.assemble("-triple=arm64ec-windows", "funcs.s", "funcs-arm64ec.obj");
    test.assemble("-triple=x86_64-windows", "space.s", "space-x86_64.obj");
    test.assemble("-triple=arm64ec-windows", "%S/Inputs/loadconfig-arm64ec.s", "loadconfig-arm64ec.obj");
    let inputs = ["funcs-arm64ec.obj", "space-x86_64.obj", "loadconfig-arm64ec.obj"];
    test.link(&[&["-machine:arm64ec", "-noentry", "-dll", "-out:test.dll"][..], &inputs].concat());
    let code = normalized(&mut test, &["llvm-objdump", "-d", "test.dll"]);
    for expected in [
        "180004000: 36000040 tbz w0, #0x0, 0x180004008",
        "180004008: b0000050 adrp x16, 0x18000d000",
        "18000400c: 91000210 add x16, x16, #0x0",
        "18000d000: 36000060 tbz w0, #0x0, 0x18000d00c",
        "18000d00c: 90000050 adrp x16, 0x180015000",
        "18000d010: 91007210 add x16, x16, #0x1c",
        "18001501c: 36000040 tbz w0, #0x0, 0x180015024",
        "180015024: f0ffff70 adrp x16, 0x180004000",
    ] {
        assert!(code.contains(expected), "{expected}\n{code}");
    }
    let config = normalized(&mut test, &["llvm-readobj", "--coff-load-config", "test.dll"]);
    let map: Vec<&str> = config.lines().skip_while(|line| !line.contains("CodeMap [")).skip(1).take(3).collect();
    assert_eq!(map, ["0x4000 - 0x4014 ARM64EC", "0x5000 - 0x5300 X64", "0x6000 - 0x15030 ARM64EC"]);
}

/// A command's output, each line's words single-spaced.
fn normalized(test: &mut Case, args: &[&str]) -> String {
    test.run(&[cmd(args).output("%t.out")]);
    let output = String::from_utf8_lossy(&test.read("%t.out")).into_owned();
    output.lines().map(|line| line.split_whitespace().collect::<Vec<_>>().join(" ") + "\n").collect()
}

/// arm64ec-pdb.test's image: the PDB's import module holds the x64 thunk,
/// and the linker's module the ARM64EC and check thunks, at their sizes.
#[test]
fn pdb_records_arm64ec_import_thunks() {
    let Some(mut test) = Case::start("COFF/arm64ec-pdb.test", &["aarch64", "x86"], &[]) else { return };
    test.exec(&["split-file", "%s", "%t.dir"]);
    test.cd("%t.dir");
    test.assemble("-triple=arm64ec-windows", "test-arm64ec.s", "test-arm64ec.obj");
    test.assemble("-triple=x86_64-windows", "test-x86_64.s", "test-x86_64.obj");
    test.assemble("-triple=arm64ec-windows", "%S/Inputs/loadconfig-arm64ec.s", "loadconfig-arm64ec.obj");
    test.exec(&["llvm-lib", "-out:test.lib", "-def:test.def", "-machine:arm64ec"]);
    let inputs = ["test-arm64ec.obj", "test-x86_64.obj", "loadconfig-arm64ec.obj", "test.lib"];
    test.link(&[&["-out:out.dll", "-debug", "-machine:arm64ec", "-dll", "-noentry"][..], &inputs].concat());
    let dump = normalized(&mut test, &["llvm-pdbutil", "dump", "out.pdb", "-all"]);
    for expected in [
        "SC[.text] | mod = 4, 0001:4096, size = 6,",
        "SC[.text] | mod = 5, 0001:0008, size = 12,",
        "SC[.text] | mod = 5, 0001:0020, size = 20,",
        "S_PUB32 [size = 20] `#func`\nflags = function, addr = 0001:0008",
        "S_PUB32 [size = 28] `__impchk_func`\nflags = function, addr = 0001:0020",
        // At an address the PDB's path moves.
        "S_PUB32 [size = 32] `__auximpcopy_func`\nflags = none, addr = 0002:",
    ] {
        assert!(dump.contains(expected), "{expected}\n{dump}");
    }
}

/// An ARM64EC image's import library is llvm-lib's for the same exports:
/// a function's member is named for its ARM64EC spelling, imports the plain
/// name, and only the `/<ECSYMBOLS>/` index lists the imports.
#[test]
fn arm64ec_import_library_matches_llvm_lib() {
    let Some(mut test) = Case::start("COFF/arm64ec-codemap.test", &["aarch64", "x86"], &[]) else { return };
    assemble_codemap_inputs(&mut test);
    test.link(&[
        "-out:exp.dll",
        "-machine:arm64ec",
        "-dll",
        "-noentry",
        "loadconfig-arm64ec.obj",
        "x86_64-func-sym.obj",
        "-export:x86_64_func_sym",
        "-export:x86_64_func_sym2,DATA",
    ]);
    let def = "LIBRARY exp.dll\\nEXPORTS\\n  x86_64_func_sym\\n  x86_64_func_sym2 DATA\\n";
    test.run(&[cmd(&["sh", "-c", &format!("printf '{def}' > exp.def")])]);
    test.exec(&["llvm-lib", "-machine:arm64ec", "-def:exp.def", "-out:expected.lib"]);
    assert_eq!(test.read("exp.lib"), test.read("expected.lib"));
    let map = normalized(&mut test, &["llvm-nm", "--print-armap", "exp.lib"]);
    assert!(map.contains("Archive EC map\n#x86_64_func_sym in exp.dll"), "{map}");
}

/// link-dll-arm64ec.s: a DLL linked directly offers an ARM64EC link its
/// functions' ARM64EC names (`#f`, `__imp_aux_f`) too. Bald's hints are GNU
/// ld's (the name table index), where lld-link's are zero.
#[test]
fn directly_linked_dlls_offer_arm64ec_names() {
    let Some(mut test) = Case::start("COFF/link-dll-arm64ec.s", &["aarch64", "x86"], &[]) else { return };
    test.exec(&["split-file", "%s", "%t.dir"]);
    test.cd("%t.dir");
    test.assemble("-triple=arm64ec-windows", "test.s", "test.obj");
    test.assemble("-triple=arm64ec-windows", "dll.s", "dll.obj");
    test.assemble("-triple=arm64ec-windows", "%S/Inputs/loadconfig-arm64ec.s", "loadconfig-arm64ec.obj");
    let exports = ["-export:func", "-export:func2=func", "-export:func3=func", "-export:func4=func"];
    let dll = ["-out:import.dll", "loadconfig-arm64ec.obj", "dll.obj", "-export:data,DATA", "-noimplib"];
    test.link(&[&["-machine:arm64ec", "-dll", "-noentry"][..], &dll, &exports].concat());
    let user = ["-out:out.dll", "loadconfig-arm64ec.obj", "test.obj", "import.dll", "-lldmingw"];
    test.link(
        &[&["-machine:arm64ec", "-dll", "-noentry"][..], &user, &["-exclude-all-symbols", "-auto-import:no"]].concat(),
    );
    let imports = normalized(&mut test, &["llvm-readobj", "--coff-imports", "out.dll"]);
    let names: Vec<&str> = imports.lines().filter_map(|line| line.strip_prefix("Symbol: ")).collect();
    assert_eq!(names, ["data (0)", "func (1)", "func2 (2)", "func3 (3)", "func4 (4)"], "{imports}");
}

/// autoimport-arm64ec-data.test: x64 and ARM64EC code auto-import data, each
/// through a pseudo-relocation of its own width from the regular IAT, and
/// MinGW's automatic exports export an ARM64EC function by its plain name
/// through an export thunk. (lld-link writes its MinGW constructor lists
/// twice here, which moves its later tables.)
#[test]
fn arm64ec_auto_imports_and_exports() {
    let Some(mut test) = Case::start("COFF/autoimport-arm64ec-data.test", &["aarch64", "x86"], &[]) else { return };
    test.exec(&["split-file", "%s", "%t.dir"]);
    test.cd("%t.dir");
    test.exec(&["llvm-lib", "-machine:arm64ec", "-out:libtest.a", "-def:test.def"]);
    test.mc(&["-triple=arm64ec-windows-gnu", "arm64ec.s", "-filetype=obj", "-o", "arm64ec.obj"]);
    test.mc(&["-triple=arm64ec-windows-gnu", "x86_64.s", "-filetype=obj", "-o", "x86_64.obj"]);
    let inputs = ["x86_64.obj", "arm64ec.obj", "libtest.a", "-lldmingw"];
    test.link(&[&["-machine:arm64ec", "-out:out.dll", "-dll", "-noentry"][..], &inputs].concat());
    let dump = normalized(&mut test, &["llvm-objdump", "-s", "-p", "out.dll"]);
    for expected in [
        "180004010 00200000 10200000 00200000 00000000",
        "180004020 00000000 01000000 00300000 00700000",
        "180004030 40000000 00300000 08700000 40000000",
        "180007000 00300080 01000000 00300080 01000000",
        "0x2000 _pei386_runtime_relocator",
    ] {
        assert!(dump.contains(expected), "{expected}\n{dump}");
    }
}

/// Clang aliases `#callee` to `callee` in an object that only takes the
/// address, and to `#callee$exit_thunk` in one that calls the function. The
/// call uses the exit thunk in either order: an ARM64EC branch cannot reach
/// x64 code. lld-link 23 takes the first alias, and branches into it.
#[test]
fn calls_use_the_exit_thunk_when_another_object_takes_the_address_first() {
    let Some(mut test) = Case::start("COFF/arm64ec-codemap.test", &["aarch64", "x86"], &[]) else { return };
    test.exec(&["split-file", "%s", "%t.dir"]);
    test.cd("%t.dir");
    let alias = ".weak_anti_dep callee\n.set callee, \"#callee\"\n.weak_anti_dep \"#callee\"\n";
    let address = format!("{alias}.set \"#callee\", callee\n.data\n.globl pointer\npointer:\n .xword callee\n");
    let call = format!(
        "{alias}.set \"#callee\", \"#callee$exit_thunk\"\n.text\n.globl \"#caller\"\n.p2align 2\n\"#caller\":\n \
         bl \"#callee\"\n ret\n.section .wowthk$aa,\"xr\",discard,\"#callee$exit_thunk\"\n\
         .globl \"#callee$exit_thunk\"\n.p2align 2\n\"#callee$exit_thunk\":\n adrp x11, callee\n \
         add x11, x11, :lo12:callee\n brk #0x77\n"
    );
    for (name, text) in [("address.s", address), ("call.s", call), ("x64.s", ".globl callee\ncallee:\n retq\n".into())]
    {
        std::fs::write(test.path(name), text).unwrap();
    }
    test.assemble("-triple=arm64ec-windows", "address.s", "address.obj");
    test.assemble("-triple=arm64ec-windows", "call.s", "call.obj");
    test.assemble("-triple=x86_64-windows", "x64.s", "x64.obj");
    test.assemble("-triple=arm64ec-windows", "%S/Inputs/loadconfig-arm64ec.s", "loadconfig-arm64ec.obj");
    let common = ["x64.obj", "loadconfig-arm64ec.obj", "-include:#caller", "-include:pointer"];
    for objects in [["address.obj", "call.obj"], ["call.obj", "address.obj"]] {
        test.link(&[&["-out:out.dll", "-machine:arm64ec", "-dll", "-noentry"][..], &objects, &common].concat());
        let code = normalized(&mut test, &["llvm-objdump", "-d", "--no-show-raw-insn", "out.dll"]);
        let after = |what: &str| code.lines().skip_while(|line| !line.contains(what)).take(4).collect::<String>();
        let target = code.lines().find_map(|line| line.split_once(" bl 0x")).expect("no call").1;
        let target = target.split(' ').next().unwrap();
        assert!(after(&format!("{target}:")).contains("brk #0x77"), "{objects:?}\n{code}");
    }
}

/// Functions whose entry thunks differ stay apart, so their equal unwind rows
/// do too: folding the rows would leave one function without any.
#[test]
fn functions_with_distinct_entry_thunks_keep_their_unwind_rows() {
    let Some(mut test) = Case::start("COFF/arm64ec-codemap.test", &["aarch64", "x86"], &[]) else { return };
    test.exec(&["split-file", "%s", "%t.dir"]);
    test.cd("%t.dir");
    let mut source = String::new();
    for (name, immediate) in [("first", 1), ("second", 2)] {
        source += &format!(
            ".section .text,\"xr\",discard,\"#{name}\"\n.globl \"#{name}\"\n.p2align 2\n.seh_proc \"#{name}\"\n\
             \"#{name}\":\n stp x29, x30, [sp, #-16]!\n .seh_save_fplr_x 16\n .seh_endprologue\n nop\n \
             .seh_startepilogue\n ldp x29, x30, [sp], #16\n .seh_save_fplr_x 16\n .seh_endepilogue\n ret\n\
             .seh_endproc\n.section .wowthk$aa,\"xr\",discard,\"thunk_{name}\"\n.globl thunk_{name}\n.p2align 2\n\
             thunk_{name}:\n mov w0, #{immediate}\n ret\n\
             .section .hybmp$x,\"yi\"\n.symidx \"#{name}\"\n.symidx thunk_{name}\n.word 1\n"
        );
    }
    std::fs::write(test.path("functions.s"), source).unwrap();
    test.assemble("-triple=arm64ec-windows", "functions.s", "functions.obj");
    test.assemble("-triple=arm64ec-windows", "%S/Inputs/loadconfig-arm64ec.s", "loadconfig-arm64ec.obj");
    let mut sizes = Vec::new();
    for folding in ["-opt:noicf", "-opt:icf"] {
        test.link(&[
            "-out:out.dll",
            "-machine:arm64ec",
            "-dll",
            "-noentry",
            "functions.obj",
            "loadconfig-arm64ec.obj",
            "-include:#first",
            "-include:#second",
            "-opt:ref",
            folding,
        ]);
        let config = normalized(&mut test, &["llvm-readobj", "--coff-load-config", "out.dll"]);
        let size = config.lines().find_map(|line| line.strip_prefix("ExtraRFETableSize: ")).expect("no table");
        sizes.push(size.to_owned());
    }
    assert_eq!(sizes, ["0x10", "0x10"]);
}

/// arm64ec-delayimport.test's objects and libraries.
fn delay_import_inputs() -> Option<Case> {
    let mut test = Case::start("COFF/arm64ec-delayimport.test", &["aarch64", "x86"], &[])?;
    test.exec(&["split-file", "%s", "%t.dir"]);
    test.cd("%t.dir");
    test.assemble("-triple=arm64ec-windows", "test.s", "test.obj");
    test.assemble("-triple=arm64ec-windows", "helper-mangled.s", "helper.obj");
    test.assemble("-triple=arm64ec-windows", "%S/Inputs/loadconfig-arm64ec.s", "loadconfig-arm64ec.obj");
    test.exec(&["llvm-lib", "-machine:arm64ec", "-def:test.def", "-out:test.lib"]);
    test.exec(&["llvm-lib", "-machine:arm64ec", "-def:test2.def", "-out:test2.lib"]);
    Some(test)
}

const EC_DLL: [&str; 5] = ["-out:out.dll", "-machine:arm64ec", "-dll", "-noentry", "loadconfig-arm64ec.obj"];

/// `-merge:.data=.text` puts the delay-load address table in the code
/// section, where it must not share its place with the x64 import thunks.
#[test]
fn delay_load_tables_merged_into_code_stay_apart_from_thunks() {
    let Some(mut test) = delay_import_inputs() else { return };
    let caller = ".globl caller\ncaller:\n callq func\n callq func2\n retq\n .p2align 4, 0x90\n";
    std::fs::write(test.path("caller.s"), caller).unwrap();
    test.assemble("-triple=x86_64-windows", "caller.s", "caller.obj");
    let inputs = ["test.obj", "helper.obj", "caller.obj", "test.lib", "test2.lib", "-delayload:test.dll"];
    test.link(&[&EC_DLL[..], &inputs, &["-merge:.data=.text"]].concat());
    let code = normalized(&mut test, &["llvm-objdump", "-d", "--no-show-raw-insn", "out.dll"]);
    let calls: Vec<&str> = code.lines().filter_map(|line| line.split_once(": callq 0x")).map(|(_, to)| to).collect();
    for call in &calls[..2] {
        let thunk = format!("{}: jmpq *", call.split(' ').next().unwrap());
        assert!(code.contains(&thunk), "{thunk}\n{code}");
    }
}

/// The section holds an empty x64 contribution on the page after the
/// ARM64EC code, which a PDB records.
#[test]
fn empty_x64_code_is_inside_the_section_of_a_debug_link() {
    let Some(mut test) = delay_import_inputs() else { return };
    let source = ".section .test,\"r\"\n.rva \"#func\"\n.text\n.section .wowthk$aa,\"xr\",discard,exit\n\
                  .globl exit\nexit:\n ret\n.section .test,\"r\"\n.rva exit\n\
                  .text\n.globl __icall_helper_arm64ec\n__icall_helper_arm64ec:\n ret\n";
    std::fs::write(test.path("user.s"), source).unwrap();
    let source = ".text\n.section .text,\"xr\",discard,unused\n.globl unused\nunused:\n retq\n";
    std::fs::write(test.path("x64.s"), source).unwrap();
    test.assemble("-triple=arm64ec-windows", "user.s", "user.obj");
    test.assemble("-triple=x86_64-windows", "x64.s", "x64.obj");
    let inputs = ["user.obj", "helper.obj", "x64.obj", "test.lib", "-debug", "-pdb:out.pdb", "-opt:ref"];
    test.link(&[&EC_DLL[..], &inputs].concat());
    let headers = normalized(&mut test, &["llvm-readobj", "--sections", "out.dll"]);
    let text = headers.lines().skip_while(|line| !line.starts_with("Name: .text")).nth(1).unwrap();
    let size = u32::from_str_radix(text.strip_prefix("VirtualSize: 0x").unwrap(), 16).unwrap();
    assert!(size >= 0x1000, "{headers}");
}

/// An exported inline function a library offers too takes the selection of
/// members another pass, which must load the import the first pass did.
#[test]
fn an_exported_function_a_library_offers_keeps_the_imports() {
    let Some(mut test) = delay_import_inputs() else { return };
    let inline = ".section .drectve,\"yni\"\n.ascii \" /EXPORT:#inl,EXPORTAS,inl\"\n\
                  .section .text,\"xr\",discard,\"#inl\"\n.globl \"#inl\"\n\"#inl\":\n ret\n\
                  .weak_anti_dep inl\n.set inl, \"#inl\"\n";
    let user = ".text\n.globl \"#user\"\n\"#user\":\n b \"#func\"\n.weak_anti_dep func\n.set func, \"#func\"\n\
                .weak_anti_dep \"#func\"\n.set \"#func\", \"#func$exit_thunk\"\n\
                .section .wowthk$aa,\"xr\",discard,\"#func$exit_thunk\"\n.globl \"#func$exit_thunk\"\n\
                \"#func$exit_thunk\":\n adrp x10, func\n ret\n\
                .text\n.globl __icall_helper_arm64ec\n__icall_helper_arm64ec:\n ret\n";
    std::fs::write(test.path("inline.s"), inline).unwrap();
    std::fs::write(test.path("user.s"), format!("{inline}{user}")).unwrap();
    test.assemble("-triple=arm64ec-windows", "inline.s", "inline.obj");
    test.assemble("-triple=arm64ec-windows", "user.s", "user.obj");
    test.exec(&["llvm-lib", "-machine:arm64ec", "-out:inline.lib", "inline.obj"]);
    test.link(&[&EC_DLL[..], &["user.obj", "inline.lib", "test.lib"]].concat());
    let imports = normalized(&mut test, &["llvm-readobj", "--coff-imports", "out.dll"]);
    assert!(imports.contains("Symbol: func"), "{imports}");
}

/// x64 code a library offers reaches an ARM64EC function of the library that
/// no other input names.
#[test]
fn x64_members_fetch_arm64ec_functions() {
    let Some(mut test) = delay_import_inputs() else { return };
    let source = ".text\n.globl \"#func\"\n\"#func\":\n mov w0, #7\n ret\n.weak_anti_dep func\n.set func, \"#func\"\n";
    std::fs::write(test.path("callee.s"), source).unwrap();
    std::fs::write(test.path("caller.s"), ".globl caller\ncaller:\n jmp func\n").unwrap();
    test.assemble("-triple=arm64ec-windows", "callee.s", "callee.obj");
    test.assemble("-triple=x86_64-windows", "caller.s", "caller.obj");
    test.exec(&["llvm-lib", "-machine:arm64ec", "-out:both.lib", "callee.obj", "caller.obj"]);
    test.link(&[&EC_DLL[..], &["-include:caller", "both.lib", "helper.obj"]].concat());
    let code = normalized(&mut test, &["llvm-objdump", "-d", "--no-show-raw-insn", "out.dll"]);
    assert!(code.contains("mov w0, #0x7"), "{code}");
}
