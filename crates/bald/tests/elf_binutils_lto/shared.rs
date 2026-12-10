//! Dynamic links, symbol visibility, version scripts, and dependency selection.

use crate::support::{Case, Step, messages};

case!(lto_6, 323, "LTO 6", [], |case, _| {
    case.link_ok("gcc", "", "lto-6.c", "-O2 -flto -fuse-linker-plugin", "tmpdir/lto-6.exe", "");
});

case!(build_liblto_7_so, 326, "Build liblto-7.so", [], |case, _| {
    case.link_ok("gcc", "-O2 -fpic", "lto-7d.c", "-shared", "tmpdir/liblto-7.so", "");
});

case!(build_liblto_17a_so, 329, "Build liblto-17a.so", [], |case, check| {
    case.link_ok(
        "gcc",
        "-O2 -fpic -flto -finline",
        "lto-17a.c",
        "-shared -O2 -fpic -flto -fuse-linker-plugin",
        "tmpdir/liblto-17a.so",
        "",
    );
    if check {
        case.compare("lto-17a.d", &case.dump("nm", "", "tmpdir/liblto-17a.so"));
    }
});

case!(build_liblto_17b_so_1, 332, "Build liblto-17b.so 1", [build_liblto_17a_so::STEP], |case, check| {
    case.link_ok(
        "gcc",
        "-O2 -fpic -flto -finline",
        "lto-17b.c",
        "-shared -O2 -fpic -flto -fuse-linker-plugin tmpdir/lto-17a.o",
        "tmpdir/liblto-17b.so",
        "",
    );
    if check {
        case.compare("lto-17b-1.d", &case.dump("nm", "", "tmpdir/liblto-17b.so"));
    }
});

case!(build_liblto_17b_so_2, 335, "Build liblto-17b.so 2", [build_liblto_17a_so::STEP], |case, check| {
    case.link_ok(
        "gcc",
        "-O2 -fpic -flto",
        "lto-17b.c",
        "-shared -O2 -fpic -flto -fuse-linker-plugin tmpdir/lto-17a.o",
        "tmpdir/liblto-17b.so",
        "",
    );
    if check {
        case.compare("lto-17b-2.d", &case.dump("nm", "", "tmpdir/liblto-17b.so"));
    }
});

case!(compile_pr_ld_12760, 338, "Compile PR ld/12760", [], |case, _| {
    case.compile("gcc", "-g -O0", "pr12760a.c");
});

case!(build_libpr12760_a, 341, "Build libpr12760.a", [], |case, _| {
    let objects = case.compile("gcc", "-flto -O2 -ffat-lto-objects", "pr12760b.c");
    case.archive("", "tmpdir/libpr12760.a", &objects);
});

fn pr12760_warning(case: &Case) -> String {
    let mut command = case.linker(
        "gcc",
        "-O2 -Wl,-e,foo -nostdlib -flto -fuse-linker-plugin tmpdir/pr12760a.o -Wl,--start-group tmpdir/libpr12760.a -Wl,--end-group",
        "tmpdir/pr12760.exe",
    );
    let dummy = case.compile("gcc", "", "dummy.c");
    messages(&case.ok(command.args(dummy)))
}

case!(pr_12760, 344, "PR ld/12760", [compile_pr_ld_12760::STEP, build_libpr12760_a::STEP], |case, _| {
    case.pattern(r"(?m)warning: Bad \.?bar$", &pr12760_warning(case));
});

case!(
    #[ignore = "Bald omits the native call site's source location from .gnu.warning diagnostics"]
    pr_12760_warning_location,
    344,
    "PR ld/12760 warning location",
    [compile_pr_ld_12760::STEP, build_libpr12760_a::STEP],
    |case, _| {
        case.pattern(r"pr12760a\.c:6:\(.*\): warning: Bad \.?bar", &pr12760_warning(case));
    },
);

case!(pr_12975, 348, "PR ld/12975", [], |case, check| {
    case.link_ok(
        "gcc",
        "-O2 -flto",
        "pr12975.c",
        "-shared -O2 -fPIC -flto -fuse-linker-plugin -nostdlib -Wl,-version-script,pr12975.t",
        "tmpdir/pr12975.so",
        "",
    );
    if check {
        case.compare("pr12975.d", &case.dump("readelf", "-s --wide", "tmpdir/pr12975.so"));
    }
});

case!(pr_13229, 351, "PR ld/13229", [], |case, check| {
    case.link_ok(
        "g++",
        "-O2 -finline -fno-early-inlining -flto",
        "pr13229.cc",
        "-shared -O2 -fPIC -flto -fuse-linker-plugin -nostdlib",
        "tmpdir/pr13229.so",
        "",
    );
    if check {
        case.compare("pr13229.d", &case.dump("readelf", "-s --wide", "tmpdir/pr13229.so"));
    }
});

case!(pr_13244, 354, "PR ld/13244", [], |case, check| {
    case.link_ok(
        "gcc",
        "-O2 -fno-early-inlining -flto",
        "pr13244.c",
        "-shared -O2 -fPIC -flto -fuse-linker-plugin -nostdlib",
        "tmpdir/pr13244.so",
        "",
    );
    if check {
        case.compare("pr13244.d", &case.dump("readelf", "-s --wide", "tmpdir/pr13244.so"));
    }
});

case!(build_libpr15146a_a, 357, "Build libpr15146a.a", [], |case, _| {
    let objects = case.compile("gcc", "-flto -O2", "pr15146a.c");
    case.archive("--plugin=PLUGIN", "tmpdir/lib15146a.a", &objects);
});

case!(build_pr15146b_so, 360, "Build pr15146b.so", [], |case, _| {
    case.link_ok("gcc", "-O2 -fpic", "pr15146b.c", "-shared", "tmpdir/pr15146b.so", "");
});

case!(build_pr15146c_so, 363, "Build pr15146c.so", [build_pr15146b_so::STEP], |case, _| {
    case.link_ok(
        "gcc",
        "-O2 -fpic -fno-lto",
        "pr15146c.c",
        "-shared -Wl,--no-as-needed tmpdir/pr15146b.so",
        "tmpdir/pr15146c.so",
        "",
    );
});

case!(pr_15146_1, 366, "PR ld/15146 (1)", [build_libpr15146a_a::STEP, build_pr15146c_so::STEP], |case, check| {
    case.link_ok("gcc", "", "dummy.c", "-O2 -flto -fuse-linker-plugin -Wl,-rpath-link,. -Wl,--no-copy-dt-needed-entries -Wl,--no-as-needed tmpdir/pr15146a.o tmpdir/pr15146c.so", "tmpdir/pr15146a.exe", "");
    if check {
        case.compare("pr15146.d", &case.dump("readelf", "-d", "tmpdir/pr15146a.exe"));
    }
});

case!(build_libpr15146d_a, 369, "Build libpr15146d.a", [], |case, _| {
    let objects = case.compile("gcc", "-flto -O2", "pr15146d.c");
    case.archive("--plugin=PLUGIN", "tmpdir/lib15146d.a", &objects);
});

case!(build_libpr16746a_a, 372, "Build libpr16746a.a", [], |case, _| {
    let objects = case.compile("gcc", "", "pr16746a.c pr16746b.c");
    case.archive("", "tmpdir/lib15146a.a", &objects);
});

case!(build_libpr16746b_a, 375, "Build libpr16746b.a", [], |case, _| {
    let objects = case.compile("gcc", "-O2 -flto", "pr16746c.c pr16746d.c");
    case.archive("--plugin=PLUGIN", "tmpdir/lib15146b.a", &objects);
});

case!(pr_16746_1, 378, "PR ld/16746 (1)", [build_libpr16746a_a::STEP, build_libpr16746b_a::STEP], |case, _| {
    case.link_ok(
        "gcc",
        "-O2 -flto",
        "dummy.c",
        "-O2 -flto -fuse-linker-plugin tmpdir/pr16746a.o tmpdir/pr16746c.o",
        "tmpdir/pr16746a.exe",
        "",
    );
});

case!(pr_16746_2, 381, "PR ld/16746 (2)", [build_libpr16746b_a::STEP, build_libpr16746a_a::STEP], |case, _| {
    case.link_ok(
        "gcc",
        "-O2 -flto",
        "dummy.c",
        "-O2 -flto -fuse-linker-plugin tmpdir/pr16746c.o tmpdir/pr16746a.o",
        "tmpdir/pr16746b.exe",
        "",
    );
});

case!(build_pr21382a_o, 384, "Build pr21382a.o", [], |case, _| {
    case.compile("gcc", "-O2 -flto", "pr21382a.c");
});

case!(build_pr21382_so, 387, "Build pr21382.so", [], |case, _| {
    case.link_ok("gcc", "-O2 -fpic", "pr21382b.c", "-shared", "tmpdir/pr21382.so", "");
});

case!(build_pr22220lib_so, 390, "Build pr22220lib.so", [], |case, _| {
    case.link_ok(
        "g++",
        "-fPIC",
        "pr22220lib.cc",
        "-shared -Wl,--version-script=pr22220lib.ver",
        "tmpdir/pr22220lib.so",
        "",
    );
});

case!(build_pr22220main_o, 393, "Build pr22220main.o", [], |case, _| {
    case.compile("g++", "-flto", "pr22220main.cc");
});

case!(build_libpr23818_so, 396, "Build libpr23818.so", [], |case, check| {
    case.link_ok(
        "gcc",
        "-g -flto -ffat-lto-objects",
        "pr23818a.c pr23818b.c",
        "-shared -flto -g -Wl,-version-script,pr23818.t",
        "tmpdir/libpr23818.so",
        "",
    );
    if check {
        case.compare("pr23818.d", &case.dump("readelf", "-s --wide", "tmpdir/libpr23818.so"));
    }
});

case!(build_libpr23958_so, 402, "Build libpr23958.so", [], |case, _| {
    case.link_ok(
        "gcc",
        "-g -flto -ffat-lto-objects",
        "pr23958.c",
        "-shared -flto -Wl,-version-script,pr23958.t",
        "tmpdir/libpr23958.so",
        "",
    );
});

case!(build_pr24486a_o, 408, "Build pr24486a.o", [], |case, _| {
    case.compile("gcc", "-flto -O2", "pr24486a.c");
});

case!(build_pr24486b_so, 411, "Build pr24486b.so", [], |case, _| {
    case.link_ok("gcc", "-O2 -fpic", "pr24486b.c", "-shared", "tmpdir/pr24486b.so", "");
});

case!(build_pr24486c_so, 414, "Build pr24486c.so", [build_pr24486b_so::STEP], |case, _| {
    case.link_ok(
        "gcc",
        "-O2 -fpic",
        "pr24486c.c",
        "-shared -Wl,--no-as-needed tmpdir/pr24486b.so",
        "tmpdir/pr24486c.so",
        "",
    );
});

case!(
    pr_24486,
    417,
    "PR ld/24486",
    [build_pr24486a_o::STEP, build_pr24486c_so::STEP, build_pr24486b_so::STEP],
    |case, _| {
        case.link_ok(
            "gcc",
            "",
            "dummy.c",
            "-O2 -flto tmpdir/pr24486a.o tmpdir/pr24486c.so -Wl,--as-needed tmpdir/pr24486b.so",
            "tmpdir/pr24486.exe",
            "",
        );
    }
);

case!(build_pr25593a_1_o, 420, "Build pr25593a-1.o", [], |case, _| {
    case.compile("gcc", "-flto -O2", "pr25593a-1.c");
});

case!(build_pr25593a_2_o, 423, "Build pr25593a-2.o", [], |case, _| {
    case.compile("gcc", "-O2", "pr25593a-2.c");
});

case!(build_pr25593b_o, 426, "Build pr25593b.o", [], |case, _| {
    case.compile("gcc", "-O2", "pr25593b.c");
});

case!(build_pr25593c_so, 429, "Build pr25593c.so", [], |case, _| {
    case.link_ok("gcc", "-O2 -fpic", "pr25593c.c", "-shared", "tmpdir/pr25593c.so", "");
});

case!(build_pr25593d_so, 432, "Build pr25593d.so", [], |case, _| {
    case.link_ok("gcc", "-O2 -fpic", "pr25593d.c", "-shared", "tmpdir/pr25593d.so", "");
});

case!(build_pr25593e_so, 435, "Build pr25593e.so", [], |case, _| {
    case.link_ok("gcc", "-O2 -fpic", "pr25593e.c", "-shared", "tmpdir/pr25593e.so", "");
});

case!(
    pr_r25593_lto,
    438,
    "PR ld/r25593 (LTO)",
    [
        build_pr25593a_1_o::STEP,
        build_pr25593b_o::STEP,
        build_pr25593c_so::STEP,
        build_pr25593d_so::STEP,
        build_pr25593e_so::STEP
    ],
    |case, check| {
        case.link_ok("gcc", "", "dummy.c", "-O2 -flto -Wl,--as-needed tmpdir/pr25593a-1.o tmpdir/pr25593b.o tmpdir/pr25593c.so tmpdir/pr25593d.so tmpdir/pr25593e.so", "tmpdir/pr25593a.exe", "");
        if check {
            case.compare("pr25593.d", &case.dump("readelf", "-d --wide", "tmpdir/pr25593a.exe"));
        }
    }
);

case!(
    pr_r25593,
    442,
    "PR ld/r25593",
    [
        build_pr25593a_2_o::STEP,
        build_pr25593b_o::STEP,
        build_pr25593c_so::STEP,
        build_pr25593d_so::STEP,
        build_pr25593e_so::STEP
    ],
    |case, check| {
        case.link_ok("gcc", "", "dummy.c", "-O2 -flto -Wl,--as-needed tmpdir/pr25593a-2.o tmpdir/pr25593b.o tmpdir/pr25593c.so tmpdir/pr25593d.so tmpdir/pr25593e.so", "tmpdir/pr25593b.exe", "");
        if check {
            case.compare("pr25593.d", &case.dump("readelf", "-d --wide", "tmpdir/pr25593b.exe"));
        }
    }
);

case!(build_pr25618a_o, 446, "Build pr25618a.o", [], |case, _| {
    case.compile("g++", "-O2 -flto -fpic", "pr25618a.cc");
});

case!(build_pr25618_a, 449, "Build pr25618.a", [], |case, _| {
    let objects = case.compile("g++", "-O2 -flto -fpic", "pr25618b.cc");
    case.archive("--plugin=PLUGIN", "tmpdir/pr25618.a", &objects);
});

case!(build_pr25618_so, 452, "Build pr25618.so", [build_pr25618a_o::STEP, build_pr25618_a::STEP], |case, check| {
    case.link_ok(
        "g++",
        "-fpic",
        "dummy.c",
        "-shared -Wl,--exclude-libs,ALL tmpdir/pr25618a.o tmpdir/pr25618.a",
        "tmpdir/pr25618.so",
        "",
    );
    if check {
        case.compare("pr25618.d", &case.dump("readelf", "--dyn-syms --wide", "tmpdir/pr25618.so"));
    }
});

case!(liblto_18b_so, 456, "liblto-18b.so", [], |case, _| {
    case.link_ok("gcc", "-O2 -fpic", "lto-18b.c", "-shared", "tmpdir/liblto-18b.so", "");
});

case!(liblto_18b_a, 459, "liblto-18b.a", [], |case, _| {
    let objects = case.compile("gcc", "-flto -O2", "lto-18b.c");
    case.archive("--plugin=PLUGIN", "tmpdir/liblto-18b.a", &objects);
});

case!(liblto_18c_so, 462, "liblto-18c.so", [], |case, _| {
    case.link_ok("gcc", "-O2 -fpic", "lto-18c.c", "-shared", "tmpdir/liblto-18c.so", "");
});

case!(liblto_18c_a, 465, "liblto-18c.a", [], |case, _| {
    let objects = case.compile("gcc", "-flto -O2", "lto-18c.c");
    case.archive("--plugin=PLUGIN", "tmpdir/liblto-18c.a", &objects);
});

case!(lto_18d_o, 468, "lto-18d.o", [], |case, _| {
    case.compile("gcc", "-flto -O2", "lto-18d.c");
});

case!(liblto_19_a, 471, "liblto-19.a", [], |case, _| {
    let objects = case.compile("gcc", "-flto -O2 -fPIC", "lto-19a.c");
    case.archive("--plugin=PLUGIN", "tmpdir/liblto-19.a", &objects);
});

case!(compile_lto_19b_c, 474, "compile lto-19b.c", [], |case, _| {
    case.compile("gcc", "-flto -O2 -fPIC", "lto-19b.c");
});

case!(liblto_19_so, 477, "liblto-19.so", [compile_lto_19b_c::STEP, liblto_19_a::STEP], |case, _| {
    case.link_ok(
        "gcc",
        "-O2 -fPIC",
        "dummy.c",
        "-shared tmpdir/lto-19b.o tmpdir/liblto-19.a",
        "tmpdir/liblto-19.so",
        "",
    );
});

case!(pr26806_so, 480, "pr26806.so", [], |case, check| {
    case.link_ok("gcc", "-fpic -O2 -flto", "pr26806.c", "-shared", "tmpdir/pr26806.so", "");
    if check {
        case.compare("pr26806.d", &case.dump("nm", "-D", "tmpdir/pr26806.so"));
    }
});

case!(pr27311a_so, 483, "pr27311a.so", [], |case, _| {
    case.link_ok("gcc", "-fPIC", "pr27311a.c", "-shared -Wl,--version-script=pr27311.ver", "tmpdir/pr27311a.so", "");
});

case!(pr27311b_so, 486, "pr27311b.so", [pr27311a_so::STEP], |case, _| {
    case.link_ok(
        "gcc",
        "-fPIC",
        "pr27311b.c",
        "-shared -Wl,--no-as-needed tmpdir/pr27311a.so",
        "tmpdir/pr27311b.so",
        "",
    );
});

case!(pr27311c_o, 489, "pr27311c.o", [], |case, _| {
    case.compile("gcc", "-flto", "pr27311c.c");
});

case!(pr27311d_o, 492, "pr27311d.o", [], |case, _| {
    case.compile("gcc", "-flto", "pr27311d.c");
});

case!(pr27311_1, 495, "pr27311-1", [pr27311c_o::STEP, pr27311b_so::STEP, pr27311a_so::STEP], |case, check| {
    case.link_ok(
        "gcc",
        "",
        "dummy.c",
        "tmpdir/pr27311c.o -Wl,--no-as-needed,--rpath-link=. tmpdir/pr27311b.so",
        "tmpdir/pr27311-1",
        "",
    );
    if check {
        case.compare("pr27311.d", &case.dump("readelf", "--dyn-syms --wide", "tmpdir/pr27311-1"));
    }
});

case!(pr27311_2, 498, "pr27311-2", [pr27311d_o::STEP, pr27311b_so::STEP, pr27311a_so::STEP], |case, check| {
    case.link_ok(
        "gcc",
        "",
        "dummy.c",
        "tmpdir/pr27311d.o -Wl,--no-as-needed,--rpath-link=. tmpdir/pr27311b.so",
        "tmpdir/pr27311-2",
        "",
    );
    if check {
        case.compare("pr27311.d", &case.dump("readelf", "--dyn-syms --wide", "tmpdir/pr27311-2"));
    }
});

case!(pr27441a_so, 501, "pr27441a.so", [], |case, _| {
    case.link_ok("gcc", "-fPIC", "pr27441a.c", "-shared", "tmpdir/pr27441a.so", "");
});

case!(pr27441b_so, 504, "pr27441b.so", [], |case, _| {
    case.link_ok("gcc", "-fPIC", "pr27441b.c", "-shared", "tmpdir/pr27441b.so", "");
});

case!(pr27441c_o, 507, "pr27441c.o", [], |case, _| {
    case.compile("gcc", "-fPIC -flto", "pr27441c.c");
});

case!(pr27441c_so, 510, "pr27441c.so", [pr27441c_o::STEP, pr27441b_so::STEP, pr27441a_so::STEP], |case, check| {
    case.link_ok(
        "gcc",
        "-fPIC",
        "dummy.c",
        "-shared -fPIC -Wl,--as-needed tmpdir/pr27441c.o tmpdir/pr27441b.so tmpdir/pr27441a.so",
        "tmpdir/pr27441c.so",
        "",
    );
    if check {
        case.compare("pr27441c.d", &case.dump("readelf", "-dW", "tmpdir/pr27441c.so"));
    }
});

case!(build_libpr28879a_so, 513, "Build libpr28879a.so", [], |case, _| {
    case.link_ok("g++", "-O0 -fpic", "pr28879a.cc", "-shared", "tmpdir/libpr28879a.so", "");
});

case!(build_libpr28879b_so, 522, "Build libpr28879b.so", [build_libpr28879a_so::STEP], |case, _| {
    case.link_ok(
        "gcc",
        "-O2 -fpic",
        "dummy.c",
        "-shared -Wl,--no-as-needed tmpdir/libpr28879a.so",
        "tmpdir/libpr28879b.so",
        "",
    );
});

case!(build_pr28879, 530, "Build pr28879", [build_libpr28879b_so::STEP, build_libpr28879a_so::STEP], |case, _| {
    case.link_ok(
        "g++",
        "-O0 -flto -D_GLIBCXX_ASSERTIONS",
        "pr28879b.cc",
        "-Wl,--no-as-needed tmpdir/libpr28879b.so -Wl,-rpath-link,.",
        "tmpdir/pr28879",
        "",
    );
});

case!(build_libpr28849a_so, 539, "Build libpr28849a.so", [], |case, _| {
    case.link_ok("gcc", "-fPIC", "pr28849a.c", "-shared", "tmpdir/libpr28849a.so", "");
});

case!(build_libpr28849b_so, 547, "Build libpr28849b.so", [build_libpr28849a_so::STEP], |case, _| {
    case.link_ok("gcc", "", "dummy.c", "-shared -Wl,--no-as-needed,tmpdir/libpr28849a.so", "tmpdir/libpr28849b.so", "");
});

case!(build_pr28849, 555, "Build pr28849", [build_libpr28849b_so::STEP], |case, check| {
    case.link_ok(
        "gcc",
        "-O2 -flto",
        "pr28849b.c",
        "-Wl,--no-as-needed,--copy-dt-needed-entries,-rpath-link,. tmpdir/libpr28849b.so",
        "tmpdir/pr28849",
        "",
    );
    if check {
        case.compare("pr28849.d", &case.dump("nm", "-D", "tmpdir/pr28849"));
    }
});

case!(pr_pr29086, 564, "PR ld/pr29086", [], |case, _| {
    case.link_ok("gcc", "-O0 -flto", "pr29086.c", "-Wl,--wrap=foo", "tmpdir/pr29086", "");
});

case!(pr_31956_a, 572, "PR ld/31956 (a)", [], |case, _| {
    case.link_ok("gcc", "-O2 -flto", "pr31956a.c pr31956b.c", "-Wl,--wrap=parse_line", "tmpdir/pr31956a", "");
});

case!(pr_31956_b, 580, "PR ld/31956 (b)", [], |case, _| {
    case.link_ok("gcc", "-O2 -flto", "pr31956b.c pr31956a.c", "-Wl,--wrap=parse_line", "tmpdir/pr31956b", "");
});

case!(pr_31956_malloc, 588, "PR ld/31956 (malloc)", [], |case, _| {
    case.link_ok("gcc", "-O2 -flto", "pr31956c.c", "-Wl,--wrap=malloc", "tmpdir/pr31956c", "");
});

case!(pr_31956_unused, 596, "PR ld/31956 (unused)", [], |case, check| {
    case.link_ok("gcc", "-O2 -flto", "pr31956d.c", "-Wl,--wrap=parse_line", "tmpdir/pr31956d", "");
    if check {
        case.compare("pr31956d.d", &case.dump("nm", "", "tmpdir/pr31956d"));
    }
});

case!(build_pr30281_so, 604, "Build pr30281.so", [], |case, _| {
    case.link_ok(
        "gcc",
        "-O2 -fPIC -flto-partition=max -flto=2",
        "pr30281.c",
        "-shared -Wl,--version-script,pr30281.t -O2 -fPIC -flto-partition=max -flto=2",
        "tmpdir/pr30281.so",
        "",
    );
});

case!(build_pr31482b_a, 613, "Build pr31482b.a", [], |case, _| {
    let objects = case.compile("gcc", "", "pr31482b.c");
    case.archive("", "tmpdir/pr31482b.a", &objects);
});

case!(build_pr31482c_so, 621, "Build pr31482c.so", [], |case, _| {
    case.link_ok("gcc", "-fPIC", "pr31482c.c", "-shared", "tmpdir/pr31482c.so", "");
});

case!(build_pr31615b_so, 629, "Build pr31615b.so", [], |case, _| {
    case.link_ok("gcc", "-fPIC", "pr31615b.c", "-shared -Wl,--version-script=pr31615.ver", "tmpdir/pr31615b.so", "");
});

case!(build_pr31615c_so, 637, "Build pr31615c.so", [], |case, _| {
    case.link_ok("gcc", "-fPIC", "pr31615c.c", "-shared -Wl,--version-script=pr31615.ver", "tmpdir/pr31615c.so", "");
});

case!(build_pr31615d_so, 645, "Build pr31615d.so", [], |case, _| {
    case.link_ok("gcc", "-fPIC", "pr31615d.c", "-shared -Wl,--version-script=pr31615.ver", "tmpdir/pr31615d.so", "");
});

case!(build_pr31644b_a, 653, "Build pr31644b.a", [], |case, _| {
    let objects = case.compile("gcc", "", "pr31644b.c");
    case.archive("", "tmpdir/pr31644b.a", &objects);
});

case!(build_pr31644c_so, 661, "Build pr31644c.so", [], |case, _| {
    case.link_ok("gcc", "-fPIC", "pr31644c.c", "-shared", "tmpdir/pr31644c.so", "");
});

case!(pr_14918, 678, "PR ld/14918", [], |case, check| {
    case.link_ok("gcc", "-flto", "pr14918.c", "-flto", "tmpdir/pr14918.exe", "");
    if check {
        case.compare("pr14918.d", &case.dump("readelf", "-d --wide", "tmpdir/pr14918.exe"));
    }
});

case!(pr_12982, 689, "PR ld/12982", [], |case, check| {
    case.link_ok("gcc", "-O2 -flto", "pr12982.c", "-O2 -flto -fuse-linker-plugin", "tmpdir/pr12982.exe", "");
    if check {
        case.compare("pr12982.d", &case.dump("readelf", "-l --wide", "tmpdir/pr12982.exe"));
    }
});
