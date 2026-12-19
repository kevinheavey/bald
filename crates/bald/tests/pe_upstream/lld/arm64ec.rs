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

/// What a plain ARM64EC image cannot hold yet is refused, not linked without
/// it: a live function's entry thunk (`.hybmp$x`), and an exported ARM64EC
/// function's export thunk. x64 functions export as they are.
#[test]
fn entry_and_export_thunks_are_refused() {
    let Some(mut test) = Case::start("COFF/arm64ec-codemap.test", &["aarch64", "x86"], &[]) else { return };
    assemble_codemap_inputs(&mut test);
    test.assemble("-triple=arm64ec-windows", "entry-thunk.s", "entry-thunk.obj");
    let refused = |test: &mut Case, args: &[&str], message: &str| {
        let common = ["lld-link", "-machine:arm64ec", "-dll", "-noentry", "-noimplib", "loadconfig-arm64ec.obj"];
        test.run(&[cmd(&[&common[..], args].concat()).fails().error("%t.err")]);
        let error = String::from_utf8_lossy(&test.read("%t.err")).into_owned();
        assert!(error.contains(message), "{error}");
    };
    refused(&mut test, &["-out:pad.dll", "entry-thunk.obj", "-include:func"], "entry thunks (.hybmp$x)");
    refused(&mut test, &["-out:exp.dll", "arm64ec-func-sym.obj", "-export:arm64ec_func_sym"], "export thunk");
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

/// arm64ec-entry-mangle.test's runs a plain ARM64EC image can link: an x64
/// object's undefined `func` reaches ARM64EC `#func`, from an object or a
/// library; an x64 entry point links; and a missing `#func` entry is an
/// error, in Bald's wording. An ARM64EC entry point, found by its plain name,
/// its ARM64EC name, a `.drectve` or a library, needs the export thunk later
/// stages add: until then it is refused, naming the function it found.
#[test]
fn ec_entry_points_and_x64_references_find_arm64ec_names() {
    let Some(mut test) = Case::start("COFF/arm64ec-entry-mangle.test", &["aarch64", "x86"], &[]) else { return };
    test.exec(&["split-file", "%s", "%t.dir"]);
    test.cd("%t.dir");
    for name in ["demangled-dll-main", "mangled-dll-main", "demangled-func", "mangled-func", "demangled-entry-drectve"]
    {
        test.assemble("-triple=arm64ec-windows", &format!("{name}.s"), &format!("{name}.obj"));
    }
    test.assemble("-triple=x86_64-windows", "demangled-dll-main.s", "x64-dll-main.obj");
    test.assemble("-triple=x86_64-windows", "ref-demangled.s", "ref-x64.obj");
    test.assemble("-triple=arm64ec-windows", "%S/Inputs/loadconfig-arm64ec.s", "loadconfig-arm64ec.obj");
    test.exec(&["llvm-lib", "-machine:arm64ec", "-out:func.lib", "mangled-func.obj"]);
    test.exec(&["llvm-lib", "-machine:arm64ec", "-out:dllmain.lib", "mangled-dll-main.obj"]);
    let base = ["-machine:arm64ec", "-dll", "loadconfig-arm64ec.obj"];
    for inputs in [["mangled-func.obj", "ref-x64.obj"], ["func.lib", "ref-x64.obj"]] {
        test.link(&[&["-out:x64-ref.dll", "-noentry"][..], &base, &inputs].concat());
        test.objdump(&["-d", "x64-ref.dll"], &["-check-prefix=DISASM2", "%s"]);
    }
    test.link(&[&["-out:test.dll"][..], &base, &["x64-dll-main.obj"]].concat());
    test.objdump(&["-d", "test.dll"], &["-check-prefix=DISASM-X64", "%s"]);
    let fails = |test: &mut Case, args: &[&str], message: &str| {
        let args = [&["lld-link", "-out:test.dll"][..], &base, args].concat();
        test.run(&[cmd(&args).fails().error("%t.err")]);
        let error = String::from_utf8_lossy(&test.read("%t.err")).into_owned();
        assert!(error.contains(message), "{error}");
    };
    fails(&mut test, &["demangled-func.obj", "-entry:#func"], "undefined symbol: #func");
    let entry = |name: &str| format!("an ARM64EC entry point (`{name}`) is not supported yet");
    fails(&mut test, &["demangled-dll-main.obj"], &entry("_DllMainCRTStartup"));
    fails(&mut test, &["mangled-dll-main.obj"], &entry("#_DllMainCRTStartup"));
    fails(&mut test, &["dllmain.lib"], &entry("#_DllMainCRTStartup"));
    fails(&mut test, &["mangled-func.obj", "-entry:func"], &entry("#func"));
    fails(&mut test, &["mangled-func.obj", "demangled-entry-drectve.obj"], &entry("#func"));
    fails(&mut test, &["func.lib", "-entry:func"], &entry("#func"));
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
