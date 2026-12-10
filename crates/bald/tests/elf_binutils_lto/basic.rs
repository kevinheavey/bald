use crate::support::{Case, Step, messages};

case!(lto_1, 56, "LTO 1", [], |case, _| {
    let (command, output) = case.link(
        "gcc",
        "-flto -fuse-linker-plugin",
        "lto-1a.c lto-1b.c",
        "-O2 -flto -fuse-linker-plugin",
        "tmpdir/lto-1.exe",
        "",
    );
    case.status(&command, &output, true);
});

case!(compile_2, 59, "Compile 2", [], |case, _| {
    case.compile("gcc", "-O2 -flto -fuse-linker-plugin", "lto-2.c");
});

case!(lto_2, 62, "LTO 2", [compile_2::STEP], |case, _| {
    let (command, output) = case.link(
        "gcc",
        "",
        "dummy.c",
        "-static -O2 -flto -fuse-linker-plugin tmpdir/lto-2.o -lm",
        "tmpdir/lto-2.exe",
        "",
    );
    case.status(&command, &output, true);
});

case!(compile_3a, 66, "Compile 3a", [], |case, _| {
    case.compile("gcc", "-flto", "lto-3a.c");
});

case!(compile_3c, 69, "Compile 3c", [], |case, _| {
    case.compile("gcc", "-O2", "lto-3c.c");
});

case!(build_liblto_3_a, 72, "Build liblto-3.a", [], |case, _| {
    let objects = case.compile("gcc", "-flto -ffat-lto-objects", "lto-3b.c");
    case.archive("", "tmpdir/liblto-3.a", &objects);
});

case!(compile_4a, 75, "Compile 4a", [], |case, _| {
    case.compile("gcc", "-flto -ffat-lto-objects", "lto-4a.c");
});

case!(compile_4b, 78, "Compile 4b", [], |case, _| {
    case.compile("gcc", "-O2", "lto-4b.c");
});

case!(compile_4c, 81, "Compile 4c", [], |case, _| {
    case.compile("gcc", "-O2", "lto-4c.c");
});

case!(compile_5a, 84, "Compile 5a", [], |case, _| {
    case.compile("gcc", "-flto -ffat-lto-objects", "lto-5a.c");
});

case!(compile_5b, 87, "Compile 5b", [], |case, _| {
    case.compile("gcc", "-flto -ffat-lto-objects", "lto-5b.c");
});

case!(compile_pr_ld_12365, 90, "Compile PR ld/12365", [], |case, _| {
    case.compile("gcc", "-flto -O2 -ffat-lto-objects -finline", "pr12365a.c pr12365b.c pr12365c.c");
});

case!(compile_9, 93, "Compile 9", [], |case, _| {
    case.compile("g++", "-O2 -finline -flto", "lto-9.cc");
});

case!(compile_10a, 96, "Compile 10a", [], |case, _| {
    case.compile("gcc", "-O2", "lto-10a.c");
});

case!(compile_10b, 99, "Compile 10b", [], |case, _| {
    case.compile("gcc", "-O2 -flto -ffat-lto-objects", "lto-10b.c");
});

case!(compile_11a, 102, "Compile 11a", [], |case, _| {
    case.compile("gcc", "-O -flto", "lto-11a.c");
});

case!(compile_11b, 105, "Compile 11b", [], |case, _| {
    case.compile("gcc", "-O -flto", "lto-11b.c");
});

case!(compile_11c, 108, "Compile 11c", [], |case, _| {
    case.compile("gcc", "-O", "lto-11c.c");
});

case!(build_liblto_12_a, 111, "Build liblto-12.a", [], |case, _| {
    let objects = case.compile("gcc", "-O2 -flto", "lto-12c.c");
    case.archive("--plugin=PLUGIN", "tmpdir/liblto-12.a", &objects);
});

case!(compile_12, 114, "Compile 12", [], |case, _| {
    case.compile("gcc", "-O2 -flto", "lto-12a.c lto-12b.c");
});

case!(compile_13, 117, "Compile 13", [], |case, _| {
    case.compile("gcc", "-O2 -flto", "lto-13a.c lto-13b.c");
});

case!(build_liblto_13_a, 120, "Build liblto-13.a", [], |case, _| {
    let objects = case.compile("gcc", "-O2", "lto-13c.c");
    case.archive("", "tmpdir/liblto-13.a", &objects);
});

case!(compile_14a, 123, "Compile 14a", [], |case, _| {
    case.compile("gcc", "-flto", "lto-14a.c lto-14b.c");
});

case!(build_liblto_14_a, 126, "Build liblto-14.a", [], |case, _| {
    let objects = case.compile("gcc", "-flto", "lto-14c.c");
    case.archive("--plugin=PLUGIN", "tmpdir/liblto-14.a", &objects);
});

case!(compile_15a, 129, "Compile 15a", [], |case, _| {
    case.compile("gcc", "-flto", "lto-15a.c");
});

case!(build_liblto_15_a, 132, "Build liblto-15.a", [], |case, _| {
    let objects = case.compile("gcc", "-flto", "lto-15b.c");
    case.archive("--plugin=PLUGIN", "tmpdir/liblto-15.a", &objects);
});

case!(pr_12696, 135, "PR ld/12696", [], |case, _| {
    let (command, output) = case.link(
        "g++",
        "-O2 -flto",
        "pr12696-1.cc",
        "-O2 -flto -fuse-linker-plugin -r -nostdlib",
        "tmpdir/pr12696-1r.o",
        "",
    );
    case.status(&command, &output, true);
});

case!(compile_pr_ld_12758, 138, "Compile PR ld/12758", [], |case, _| {
    case.compile("gcc", "", "pr12758a.s");
});

case!(build_libpr12758_a, 141, "Build libpr12758.a", [], |case, _| {
    let objects = case.compile("gcc", "-flto -O2 -ffat-lto-objects", "pr12758b.c");
    case.archive("", "tmpdir/libpr12758.a", &objects);
});

case!(pr_12758, 144, "PR ld/12758", [compile_pr_ld_12758::STEP, build_libpr12758_a::STEP], |case, _| {
    let (command, output) = case.link("gcc", "", "dummy.c", "-no-pie -O2 -Wl,-e,foo -nostdlib -flto -fuse-linker-plugin tmpdir/pr12758a.o -Wl,--start-group tmpdir/libpr12758.a -Wl,--end-group -Wl,--no-error-execstack", "tmpdir/pr12758.exe", "");
    case.status(&command, &output, true);
});

case!(build_libpr13183_a, 148, "Build libpr13183.a", [], |case, _| {
    let objects = case.compile("gcc", "-flto -O2 -ffat-lto-objects -finline", "pr13183a.c");
    case.archive("-T", "tmpdir/libpr13183.a", &objects);
});

case!(compile_pr_ld_13183, 151, "Compile PR ld/13183", [], |case, _| {
    case.compile("gcc", "-flto -O2 -finline", "pr13183b.c");
});

case!(compile_pr_ld_13201, 154, "Compile PR ld/13201", [], |case, _| {
    case.compile("gcc", "-flto -O2", "pr13201.c");
});

case!(pr_13287, 157, "PR ld/13287", [], |case, _| {
    let (command, output) =
        case.link("g++", "-flto", "pr13287.cc", "-flto -fuse-linker-plugin -Wl,--as-needed", "tmpdir/pr13287.exe", "");
    case.status(&command, &output, true);
});

case!(pr_15323_1, 160, "PR ld/15323 (1)", [], |case, _| {
    case.compile("gcc", "-O2", "pr15323a.c");
});

case!(pr_15323_2, 163, "PR ld/15323 (2)", [], |case, _| {
    let (command, output) =
        case.link("gcc", "-O2 -flto", "pr15323a.c", "-O2 -flto -r -nostdlib", "tmpdir/pr15323a-r.o", "");
    case.status(&command, &output, true);
});

case!(compile_1_pr_ld_pr16846, 166, "Compile(1) PR ld/pr16846", [], |case, _| {
    case.compile("gcc", "-flto", "pr16846a.c pr16846b.c");
});

case!(compile_2_pr_ld_pr16846, 169, "Compile(2) PR ld/pr16846", [], |case, _| {
    case.compile("gcc", "", "pr16846c.c");
});

case!(
    pr_pr16846_1,
    172,
    "PR ld/pr16846(1)",
    [compile_1_pr_ld_pr16846::STEP, compile_2_pr_ld_pr16846::STEP],
    |case, _| {
        let (command, output) = case.link(
            "gcc",
            "",
            "dummy.c",
            "-flto -fuse-linker-plugin tmpdir/pr16846a.o tmpdir/pr16846b.o tmpdir/pr16846c.o",
            "tmpdir/pr16846a.exe",
            "",
        );
        case.status(&command, &output, true);
    }
);

case!(
    pr_pr16846_2,
    175,
    "PR ld/pr16846(2)",
    [compile_1_pr_ld_pr16846::STEP, compile_2_pr_ld_pr16846::STEP],
    |case, _| {
        let (command, output) = case.link(
            "gcc",
            "",
            "dummy.c",
            "-flto -fuse-linker-plugin tmpdir/pr16846a.o tmpdir/pr16846c.o tmpdir/pr16846b.o",
            "tmpdir/pr16846b.exe",
            "",
        );
        case.status(&command, &output, true);
    }
);

case!(pr_19317_1, 178, "PR ld/19317 (1)", [], |case, _| {
    let objects = case.compile("gcc", "-flto -fno-fat-lto-objects", "pr19317.c");
    case.archive("--plugin=PLUGIN", "tmpdir/libpr19317.a", &objects);
});

case!(build_pr20276a_o, 181, "Build pr20276a.o", [], |case, _| {
    case.compile("gcc", "-fno-lto -fcommon", "pr20276a.c");
});

case!(build_pr20276b_o, 184, "Build pr20276b.o", [], |case, _| {
    case.compile("gcc", "-flto -fno-fat-lto-objects -fcommon", "pr20276b.c");
});

case!(build_pr20267a_o, 187, "Build pr20267a.o", [], |case, _| {
    case.compile("gcc", "-fcommon", "pr20267a.c");
});

case!(build_libpr20267a_a, 190, "Build libpr20267a.a", [], |case, _| {
    let objects = case.compile("gcc", "-flto -ffat-lto-objects -fcommon", "pr20267b.c");
    case.archive("--plugin=PLUGIN", "tmpdir/libpr20267a.a", &objects);
});

case!(build_libpr20267b_a, 193, "Build libpr20267b.a", [], |case, _| {
    let objects = case.compile("gcc", "-flto -fno-fat-lto-objects -fcommon", "pr20267b.c");
    case.archive("--plugin=PLUGIN", "tmpdir/libpr20267b.a", &objects);
});

case!(build_pr20321, 196, "Build pr20321", [], |case, _| {
    let (command, output) = case.link("gcc", "-flto", "pr20321.c", "-flto -Wl,-plugin,PLUGIN", "tmpdir/pr20321", "");
    case.status(&command, &output, true);
    case.pattern(".*: duplicated plugin", &messages(&output));
});

case!(build_pr22502a_o, 200, "Build pr22502a.o", [], |case, _| {
    case.compile("gcc", "", "pr22502a.c");
});

case!(build_pr22502b_o, 203, "Build pr22502b.o", [], |case, _| {
    case.compile("gcc", "-flto -fno-fat-lto-objects", "pr22502b.c");
});

case!(build_pr22751_a, 206, "Build pr22751.a", [], |case, _| {
    let objects = case.compile("gcc", "-flto -fno-fat-lto-objects", "pr22751.c");
    case.archive("--plugin=PLUGIN", "tmpdir/pr22751.a", &objects);
});

case!(build_pr24406_2b_o, 209, "Build pr24406-2b.o", [], |case, _| {
    case.compile("gcc", "-O2 -fno-lto", "pr24406-2b.c");
});

case!(build_pr26163a_o, 212, "Build pr26163a.o", [], |case, _| {
    case.compile("gcc", "-O2 -fno-lto", "pr26163a.c");
});

case!(build_pr26262b_o, 215, "Build pr26262b.o", [], |case, _| {
    case.compile("gcc", "-O2", "pr26262b.c");
});

case!(build_pr26262c_o, 218, "Build pr26262c.o", [], |case, _| {
    case.compile("gcc", "-O2", "pr26262c.c");
});

case!(build_pr26267a_o, 221, "Build pr26267a.o", [], |case, _| {
    case.compile("gcc", "-O2 -flto -fno-fat-lto-objects", "pr26267a.c");
});

case!(build_pr26267b_o, 224, "Build pr26267b.o", [], |case, _| {
    case.compile("gcc", "-O2", "pr26267b.c");
});

case!(build_pr26267c_o, 227, "Build pr26267c.o", [], |case, _| {
    case.compile("gcc", "-O2", "pr26267c.c");
});

case!(build_pr26267a_object, 230, "Build pr26267a", [], |case, _| {
    case.compile("gcc", "-O2", "pr26267a.c");
});

case!(
    build_pr26267a_duplicate_symbol,
    233,
    "Build pr26267a",
    [build_pr26267a_object::STEP, build_pr26267b_o::STEP, build_pr26267c_o::STEP],
    |case, _| {
        let (command, output) = case.link(
            "gcc",
            "-flto -fno-fat-lto-objects",
            "dummy.c",
            "-flto tmpdir/pr26267a.o tmpdir/pr26267b.o tmpdir/pr26267c.o",
            "tmpdir/pr26267a",
            "",
        );
        case.status(&command, &output, false);
        let diagnostics = messages(&output);
        case.pattern(r"duplicate symbol: bar\b", &diagnostics);
        for object in ["pr26267a.o", "pr26267b.o"] {
            assert!(diagnostics.contains(object), "{diagnostics}");
        }
    }
);

case!(
    build_pr26267b,
    239,
    "Build pr26267b",
    [build_pr26267b_o::STEP, build_pr26267c_o::STEP, build_pr26267a_object::STEP],
    |case, _| {
        let (command, output) = case.link(
            "gcc",
            "-flto -fno-fat-lto-objects",
            "dummy.c",
            "-flto tmpdir/pr26267b.o tmpdir/pr26267c.o tmpdir/pr26267a.o",
            "tmpdir/pr26267b",
            "",
        );
        case.status(&command, &output, false);
        let diagnostics = messages(&output);
        case.pattern(r"duplicate symbol: bar\b", &diagnostics);
        for object in ["pr26267a.o", "pr26267b.o"] {
            assert!(diagnostics.contains(object), "{diagnostics}");
        }
    }
);

case!(build_pr26389_o, 245, "Build pr26389.o", [], |case, _| {
    case.compile("gcc", "-flto -fno-fat-lto-objects -fcommon", "pr26389.c");
});

case!(nm_pr26389, 248, "nm", [build_pr26389_o::STEP], |case, _| {
    let dump = case.dump("nm", "--plugin=PLUGIN", "tmpdir/pr26389.o");
    case.compare("pr26389.d", &dump);
});

case!(build_libdefinition_1_a, 249, "Build libdefinition-1.a", [], |case, _| {
    let objects = case.compile("gcc", "-O2 -fcommon -flto -fno-fat-lto-objects", "definition-1.c");
    case.archive("--plugin=PLUGIN", "tmpdir/libdefinition-1.a", &objects);
});

case!(build_common_2a_o, 256, "Build common-2a.o", [], |case, _| {
    case.compile("gcc", "-O2 -fcommon -flto -fno-fat-lto-objects", "common-2a.c");
});

case!(build_libcommon_2_a, 265, "Build libcommon-2.a", [], |case, _| {
    let objects = case.compile("gcc", "-O2 -fcommon -flto -fno-fat-lto-objects", "common-2b.c");
    case.archive("--plugin=PLUGIN", "tmpdir/libcommon-2.a", &objects);
});

case!(pr25355_o, 277, "pr25355.o", [], |case, _| {
    case.compile("gcc", "-flto -fno-common -fno-fat-lto-objects", "pr25355.c");
});

case!(nm_pr25355, 281, "nm", [pr25355_o::STEP], |case, _| {
    let dump = case.dump("nm", "--plugin=PLUGIN", "tmpdir/pr25355.o");
    case.compare("pr25355.d", &dump);
});

case!(pr28264_so, 282, "pr28264.so", [], |case, check| {
    let (command, output) = case.link(
        "gcc",
        "-flto -fno-fat-lto-objects -fPIC",
        "pr28264.c",
        "-shared -Wl,--version-script=pr28264.ver",
        "tmpdir/pr28264.so",
        "",
    );
    case.status(&command, &output, true);
    if check {
        case.compare("pr28264-1.d", &case.dump("readelf", "--dyn-syms --wide", "tmpdir/pr28264.so"));
    }
    if check {
        case.compare("pr28264-2.d", &case.dump("readelf", "--dyn-syms --wide", "tmpdir/pr28264.so"));
    }
    if check {
        case.compare("pr28264-3.d", &case.dump("readelf", "--dyn-syms --wide", "tmpdir/pr28264.so"));
    }
    if check {
        case.compare("pr28264-4.d", &case.dump("readelf", "--dyn-syms --wide", "tmpdir/pr28264.so"));
    }
});

case!(compile_pr_ld_12942_1, 296, "Compile PR ld/12942 (1)", [], |case, _| {
    case.compile("g++", "-flto -O2", "pr12942a.cc pr12942c.cc");
});

case!(compile_pr_ld_12942_2, 299, "Compile PR ld/12942 (2)", [], |case, _| {
    case.compile("g++", "-O0", "pr12942b.cc");
});

case!(compile_7, 306, "Compile 7", [], |case, _| {
    case.compile("gcc", "-flto -O2", "lto-7a.c lto-7b.c lto-7c.c");
});

case!(compile_8a, 309, "Compile 8a", [], |case, _| {
    case.compile("gcc", "-O2", "lto-8a.c");
});

case!(compile_8b, 312, "Compile 8b", [], |case, _| {
    case.compile("gcc", "-flto -O2", "lto-8b.c");
});

case!(pr_23309, 315, "PR ld/23309", [], |case, check| {
    let (command, output) = case.link(
        "gcc",
        "-O2 -flto -fuse-linker-plugin -fvisibility=hidden -ffunction-sections",
        "pr23309.c",
        "-O2 -flto -fuse-linker-plugin -fvisibility=hidden -ffunction-sections -Wl,--gc-sections,-u,KeepMe",
        "tmpdir/pr23309.exe",
        "",
    );
    case.status(&command, &output, true);
    if check {
        case.compare("pr23309.d", &case.dump("nm", "", "tmpdir/pr23309.exe"));
    }
});
