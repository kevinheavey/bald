//! Final symbol tables and executable behavior after GCC LTO.

use crate::support::{Case, Step};

case!(
    lto_3_symbol,
    696,
    "LTO 3 symbol",
    [crate::basic::compile_3a::STEP, crate::basic::compile_3c::STEP, crate::basic::build_liblto_3_a::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "",
            "dummy.c",
            "-O2 -flto -fuse-linker-plugin tmpdir/lto-3a.o tmpdir/lto-3c.o tmpdir/liblto-3.a",
            "tmpdir/lto-3.exe",
            "",
        );
        if check {
            case.compare("lto-3.d", &case.dump("nm", "", "tmpdir/lto-3.exe"));
        }
    }
);

case!(lto_5_symbol, 699, "LTO 5 symbol", [crate::standalone::lto_5r::STEP], |case, check| {
    case.link_ok("gcc", "", "dummy.c", "-O2 -flto -fuse-linker-plugin tmpdir/lto-5.o", "tmpdir/lto-5.exe", "");
    if check {
        case.compare("lto-5.d", &case.dump("nm", "", "tmpdir/lto-5.exe"));
    }
});

case!(lto_9_symbol, 702, "LTO 9 symbol", [crate::basic::compile_9::STEP], |case, check| {
    case.link_ok("g++", "", "dummy.c", "-O2 -flto -fuse-linker-plugin tmpdir/lto-9.o", "tmpdir/lto-9.exe", "");
    if check {
        case.compare("lto-9.d", &case.dump("nm", "-C", "tmpdir/lto-9.exe"));
    }
});

case!(lto_16a_symbol, 705, "LTO 16a symbol", [], |case, check| {
    case.link_ok(
        "gcc",
        "-flto",
        "lto-16a.c",
        "-O2 -Wl,-e,foo -nostdlib -flto -fuse-linker-plugin",
        "tmpdir/lto-16.exe",
        "",
    );
    if check {
        case.compare("lto-16a.d", &case.dump("nm", "", "tmpdir/lto-16.exe"));
    }
});

case!(lto_16b_symbol, 709, "LTO 16b symbol", [], |case, check| {
    case.link_ok(
        "gcc",
        "-flto",
        "lto-16a.c lto-16b.c",
        "-O2 -Wl,-e,foo -u bar -nostdlib -flto -fuse-linker-plugin",
        "tmpdir/lto-16b.exe",
        "",
    );
    if check {
        case.compare("lto-16b.d", &case.dump("nm", "", "tmpdir/lto-16b.exe"));
    }
});

case!(
    pr_13183,
    713,
    "PR ld/13183",
    [crate::basic::compile_pr_ld_13183::STEP, crate::basic::build_libpr13183_a::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "",
            "dummy.c",
            "-O2 -flto -fuse-linker-plugin tmpdir/pr13183b.o tmpdir/libpr13183.a",
            "tmpdir/pr13183.exe",
            "",
        );
        if check {
            case.compare("pr13183.d", &case.dump("nm", "", "tmpdir/pr13183.exe"));
        }
    }
);

case!(
    lto_3a,
    720,
    "LTO 3a",
    [crate::basic::compile_3a::STEP, crate::basic::compile_3c::STEP, crate::basic::build_liblto_3_a::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "",
            "dummy.c",
            "-O2 -flto -fuse-linker-plugin tmpdir/lto-3a.o tmpdir/lto-3c.o tmpdir/liblto-3.a",
            "tmpdir/lto-3b.exe",
            "",
        );
        if check {
            case.run("tmpdir/lto-3b.exe", "lto-3.out");
        }
    }
);

case!(
    lto_3b,
    723,
    "LTO 3b",
    [crate::basic::compile_3a::STEP, crate::basic::compile_3c::STEP, crate::standalone::lto_3r::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "",
            "dummy.c",
            "-O2 -flto -fuse-linker-plugin tmpdir/lto-3a.o tmpdir/lto-3c.o tmpdir/lto-3.o",
            "tmpdir/lto-3c.exe",
            "",
        );
        if check {
            case.run("tmpdir/lto-3c.exe", "lto-3.out");
        }
    }
);

case!(
    lto_3c,
    726,
    "LTO 3c",
    [crate::basic::compile_3a::STEP, crate::basic::compile_3c::STEP, crate::basic::build_liblto_3_a::STEP],
    |case, check| {
        case.link_ok("gcc", "", "dummy.c", "-O2 -flto -fuse-linker-plugin tmpdir/lto-3a.o tmpdir/lto-3c.o -Wl,--whole-archive tmpdir/liblto-3.a -Wl,--no-whole-archive tmpdir/liblto-3.a", "tmpdir/lto-3d.exe", "");
        if check {
            case.run("tmpdir/lto-3d.exe", "lto-3.out");
        }
    }
);

case!(lto_4a, 729, "LTO 4a", [crate::standalone::lto_4r_a::STEP], |case, check| {
    case.link_ok(
        "gcc",
        "",
        "dummy.c",
        "-O2 -flto -fuse-linker-plugin -Wl,--no-warn-execstack,--no-error-execstack tmpdir/lto-4r-a.o",
        "tmpdir/lto-4a.exe",
        "",
    );
    if check {
        case.run("tmpdir/lto-4a.exe", "lto-4.out");
    }
});

case!(lto_4c, 734, "LTO 4c", [crate::standalone::lto_4r_c::STEP], |case, check| {
    case.link_ok(
        "gcc",
        "",
        "dummy.c",
        "-O2 -flto -fuse-linker-plugin -Wl,--no-warn-execstack,--no-error-execstack tmpdir/lto-4r-c.o",
        "tmpdir/lto-4c.exe",
        "",
    );
    if check {
        case.run("tmpdir/lto-4c.exe", "lto-4.out");
    }
});

case!(lto_4d, 739, "LTO 4d", [crate::standalone::lto_4r_d::STEP], |case, check| {
    case.link_ok(
        "gcc",
        "",
        "dummy.c",
        "-O2 -flto -fuse-linker-plugin -Wl,--no-warn-execstack,--no-error-execstack tmpdir/lto-4r-d.o",
        "tmpdir/lto-4d.exe",
        "",
    );
    if check {
        case.run("tmpdir/lto-4d.exe", "lto-4.out");
    }
});

case!(lto_5, 744, "LTO 5", [crate::standalone::lto_5r::STEP], |case, check| {
    case.link_ok("gcc", "", "dummy.c", "-O2 -flto -fuse-linker-plugin tmpdir/lto-5.o", "tmpdir/lto-5.exe", "");
    if check {
        case.run("tmpdir/lto-5.exe", "lto-5.out");
    }
});

case!(lto_10, 747, "LTO 10", [crate::standalone::lto_10r::STEP], |case, check| {
    case.link_ok(
        "gcc",
        "",
        "dummy.c",
        "-O2 -flto -fuse-linker-plugin -Wl,--no-warn-execstack,--no-error-execstack tmpdir/lto-10.o",
        "tmpdir/lto-10.exe",
        "",
    );
    if check {
        case.run("tmpdir/lto-10.exe", "lto-10.out");
    }
});

case!(lto_11, 752, "LTO 11", [crate::standalone::build_liblto_11_a::STEP], |case, check| {
    case.link_ok("gcc", "", "dummy.c", "-O -flto -fuse-linker-plugin tmpdir/liblto-11.a", "tmpdir/lto-11.exe", "");
    if check {
        case.run("tmpdir/lto-11.exe", "lto-11.out");
    }
});

case!(
    lto_12a,
    755,
    "LTO 12a",
    [crate::basic::compile_12::STEP, crate::basic::build_liblto_12_a::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "",
            "dummy.c",
            "-O -flto -fuse-linker-plugin tmpdir/lto-12a.o tmpdir/liblto-12.a tmpdir/lto-12b.o",
            "tmpdir/lto-12a.exe",
            "",
        );
        if check {
            case.run("tmpdir/lto-12a.exe", "lto-12.out");
        }
    }
);

case!(
    lto_12b,
    758,
    "LTO 12b",
    [crate::basic::compile_12::STEP, crate::basic::build_liblto_12_a::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "",
            "dummy.c",
            "-O -flto -fuse-linker-plugin tmpdir/lto-12a.o tmpdir/lto-12b.o tmpdir/liblto-12.a",
            "tmpdir/lto-12b.exe",
            "",
        );
        if check {
            case.run("tmpdir/lto-12b.exe", "lto-12.out");
        }
    }
);

case!(lto_13, 761, "LTO 13", [crate::basic::compile_13::STEP, crate::basic::build_liblto_13_a::STEP], |case, check| {
    case.link_ok(
        "gcc",
        "",
        "dummy.c",
        "-O -flto -fuse-linker-plugin tmpdir/lto-13a.o tmpdir/liblto-13.a tmpdir/lto-13b.o",
        "tmpdir/lto-13.exe",
        "",
    );
    if check {
        case.run("tmpdir/lto-13.exe", "lto-13.out");
    }
});

case!(
    lto_14,
    764,
    "LTO 14",
    [crate::basic::compile_14a::STEP, crate::basic::build_liblto_14_a::STEP],
    |case, check| {
        case.link_ok("gcc", "", "dummy.c", "-O2 -flto -fuse-linker-plugin tmpdir/lto-14a.o -Wl,--whole-archive tmpdir/liblto-14.a -Wl,--no-whole-archive tmpdir/lto-14b.o", "tmpdir/lto-14.exe", "");
        if check {
            case.run("tmpdir/lto-14.exe", "lto-14.out");
        }
    }
);

case!(
    lto_15,
    767,
    "LTO 15",
    [crate::basic::build_liblto_15_a::STEP, crate::basic::compile_15a::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "",
            "dummy.c",
            "-O2 -flto -fuse-linker-plugin -Wl,--start-group tmpdir/liblto-15.a tmpdir/lto-15a.o -Wl,--end-group",
            "tmpdir/lto-15.exe",
            "",
        );
        if check {
            case.run("tmpdir/lto-15.exe", "lto-15.out");
        }
    }
);

case!(pr_13066, 770, "PR ld/13066", [], |case, check| {
    case.link_ok("g++", "", "pr13066.cc", "-O2 -flto -fuse-linker-plugin", "tmpdir/pr13066.exe", "");
    if check {
        case.run("tmpdir/pr13066.exe", "pr13066.out");
    }
});

case!(pr_13201, 773, "PR ld/13201", [crate::basic::compile_pr_ld_13201::STEP], |case, check| {
    case.link_ok(
        "gcc",
        "",
        "dummy.c",
        "-O2 -flto -fuse-linker-plugin -Wl,--as-needed tmpdir/pr13201.o -lm",
        "tmpdir/pr13201.exe",
        "",
    );
    if check {
        case.run("tmpdir/pr13201.exe", "pr13201.out");
    }
});

case!(pr_15323_3, 776, "PR ld/15323 (3)", [crate::basic::pr_15323_1::STEP], |case, check| {
    case.link_ok(
        "gcc",
        "-flto -O2",
        "pr15323b.c",
        "-O2 -flto -fuse-linker-plugin tmpdir/pr15323a.o",
        "tmpdir/pr15323.exe",
        "",
    );
    if check {
        case.run("tmpdir/pr15323.exe", "pr15323.out");
    }
});

case!(pr_15323_4, 779, "PR ld/15323 (4)", [crate::basic::pr_15323_2::STEP], |case, check| {
    case.link_ok("gcc", "-flto -O2", "dummy.c", "-O2 -flto tmpdir/pr15323a-r.o", "tmpdir/pr15323a.exe", "");
    if check {
        case.run("tmpdir/pr15323a.exe", "pr15323.out");
    }
});

case!(pr_19317_3, 782, "PR ld/19317 (3)", [crate::standalone::pr_19317_2::STEP], |case, check| {
    case.link_ok("gcc", "-flto -O2", "dummy.c", "-O2 -flto tmpdir/pr19317-r.o", "tmpdir/pr19317.exe", "");
    if check {
        case.run("tmpdir/pr19317.exe", "pr19317.out");
    }
});

case!(
    run_pr20276,
    785,
    "Run pr20276",
    [crate::basic::build_pr20276a_o::STEP, crate::basic::build_pr20276b_o::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "-flto -O2",
            "dummy.c",
            "-O2 -flto tmpdir/pr20276a.o tmpdir/pr20276b.o",
            "tmpdir/pr20276",
            "",
        );
        if check {
            case.run("tmpdir/pr20276", "pass.out");
        }
    }
);

case!(
    run_pr20267a,
    788,
    "Run pr20267a",
    [crate::basic::build_pr20267a_o::STEP, crate::basic::build_libpr20267a_a::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "-flto -O2 -fcommon",
            "dummy.c",
            "-O2 -flto -fcommon tmpdir/pr20267a.o tmpdir/libpr20267a.a",
            "tmpdir/pr20267a",
            "",
        );
        if check {
            case.run("tmpdir/pr20267a", "pass.out");
        }
    }
);

case!(
    run_pr20267b,
    791,
    "Run pr20267b",
    [crate::basic::build_pr20267a_o::STEP, crate::basic::build_libpr20267b_a::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "-flto -O2 -fcommon",
            "dummy.c",
            "-O2 -flto -fcommon tmpdir/pr20267a.o tmpdir/libpr20267b.a",
            "tmpdir/pr20267b",
            "",
        );
        if check {
            case.run("tmpdir/pr20267b", "pass.out");
        }
    }
);

case!(
    run_pr22502,
    794,
    "Run pr22502",
    [crate::basic::build_pr22502a_o::STEP, crate::basic::build_pr22502b_o::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "-flto -O2 -fcommon",
            "dummy.c",
            "-O2 -flto tmpdir/pr22502a.o tmpdir/pr22502b.o",
            "tmpdir/pr20267",
            "",
        );
        if check {
            case.run("tmpdir/pr20267", "pass.out");
        }
    }
);

case!(run_pr22751, 797, "Run pr22751", [crate::basic::build_pr22751_a::STEP], |case, check| {
    case.link_ok(
        "gcc",
        "-flto -O2",
        "dummy.c",
        "-O2 -flto",
        "tmpdir/pr22751",
        "-Wl,--whole-archive tmpdir/pr22751.a -Wl,--no-whole-archive",
    );
    if check {
        case.run("tmpdir/pr22751", "pass.out");
    }
});

case!(run_pr24406_1, 801, "Run pr24406-1", [], |case, check| {
    case.link_ok("gcc", "-flto -O2", "pr24406-1.c", "-O2 -flto", "tmpdir/pr24406-1", "-Wl,--wrap=read");
    if check {
        case.run("tmpdir/pr24406-1", "pass.out");
    }
});

case!(run_pr24406_2, 805, "Run pr24406-2", [crate::basic::build_pr24406_2b_o::STEP], |case, check| {
    case.link_ok(
        "gcc",
        "-flto -O2",
        "pr24406-2a.c",
        "-O2 -flto",
        "tmpdir/pr24406-2",
        "tmpdir/pr24406-2b.o -Wl,--wrap=cook",
    );
    if check {
        case.run("tmpdir/pr24406-2", "pass.out");
    }
});

case!(run_pr26163, 810, "Run pr26163", [crate::basic::build_pr26163a_o::STEP], |case, check| {
    case.link_ok(
        "gcc",
        "-flto -O2",
        "pr26163b.c",
        "-O2 -flto",
        "tmpdir/pr24406-2",
        "tmpdir/pr26163a.o -Wl,--defsym,g=real_g",
    );
    if check {
        case.run("tmpdir/pr24406-2", "pass.out");
    }
});

case!(
    run_pr26262a,
    815,
    "Run pr26262a",
    [crate::basic::build_pr26262b_o::STEP, crate::basic::build_pr26262c_o::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "-flto -O2",
            "pr26262a.c",
            "-O2 -flto",
            "tmpdir/pr26262a",
            "tmpdir/pr26262b.o tmpdir/pr26262c.o",
        );
        if check {
            case.run("tmpdir/pr26262a", "pass.out");
        }
    }
);

case!(
    run_pr26262b,
    820,
    "Run pr26262b",
    [crate::basic::build_pr26262b_o::STEP, crate::basic::build_pr26262c_o::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "-flto -O2",
            "pr26262a.c",
            "-flto -O2 tmpdir/pr26262b.o tmpdir/pr26262c.o",
            "tmpdir/pr26262b",
            "",
        );
        if check {
            case.run("tmpdir/pr26262b", "pass.out");
        }
    }
);

case!(run_common_1, 825, "Run common-1", [crate::basic::build_libdefinition_1_a::STEP], |case, check| {
    case.link_ok(
        "gcc",
        "-O2 -fcommon -flto -fno-fat-lto-objects",
        "common-1.c",
        "-O2 -flto",
        "tmpdir/common-1",
        "tmpdir/libdefinition-1.a",
    );
    if check {
        case.run("tmpdir/common-1", "pass.out");
    }
});

case!(
    pr_12942_1,
    840,
    "PR ld/12942 (1)",
    [crate::basic::compile_pr_ld_12942_1::STEP, crate::basic::compile_pr_ld_12942_2::STEP],
    |case, check| {
        case.link_ok(
            "g++",
            "",
            "dummy.c",
            "-O2 -flto -fuse-linker-plugin tmpdir/pr12942a.o tmpdir/pr12942b.o",
            "tmpdir/pr12942a.exe",
            "",
        );
        if check {
            case.run("tmpdir/pr12942a.exe", "pr12942.out");
        }
    }
);

case!(pr_12942_2, 843, "PR ld/12942 (2)", [crate::basic::compile_pr_ld_12942_1::STEP], |case, check| {
    case.link_ok(
        "g++",
        "",
        "dummy.c",
        "-O2 -flto -fuse-linker-plugin tmpdir/pr12942a.o tmpdir/pr12942c.o",
        "tmpdir/pr12942c.exe",
        "",
    );
    if check {
        case.run("tmpdir/pr12942c.exe", "pr12942.out");
    }
});

case!(lto_7, 851, "LTO 7", [crate::basic::compile_7::STEP, crate::shared::build_liblto_7_so::STEP], |case, check| {
    case.link_ok("gcc", "", "dummy.c", "-O2 -flto -fuse-linker-plugin tmpdir/lto-7b.o tmpdir/lto-7c.o tmpdir/lto-7a.o -Wl,--no-as-needed tmpdir/liblto-7.so", "tmpdir/lto-7.exe", "");
    if check {
        case.run("tmpdir/lto-7.exe", "lto-7.out");
    }
});

case!(
    run_pr21382,
    854,
    "Run pr21382",
    [crate::shared::build_pr21382a_o::STEP, crate::shared::build_pr21382_so::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "",
            "dummy.c",
            "-O2 -flto -fuse-linker-plugin -Wl,--as-needed tmpdir/pr21382a.o tmpdir/pr21382.so",
            "tmpdir/pr21382.exe",
            "",
        );
        if check {
            case.run("tmpdir/pr21382.exe", "pass.out");
        }
    }
);

case!(
    pr22220a,
    857,
    "pr22220a",
    [crate::shared::build_pr22220main_o::STEP, crate::shared::build_pr22220lib_so::STEP],
    |case, check| {
        case.link_ok(
            "g++",
            "",
            "dummy.c",
            "-flto -fuse-linker-plugin tmpdir/pr22220main.o tmpdir/pr22220lib.so",
            "tmpdir/pr22220a.exe",
            "",
        );
        if check {
            case.run("tmpdir/pr22220a.exe", "pass.out");
        }
    }
);

case!(
    pr22220b,
    860,
    "pr22220b",
    [crate::shared::build_pr22220lib_so::STEP, crate::shared::build_pr22220main_o::STEP],
    |case, check| {
        case.link_ok(
            "g++",
            "",
            "dummy.c",
            "-flto -fuse-linker-plugin -Wl,--no-as-needed tmpdir/pr22220lib.so tmpdir/pr22220main.o",
            "tmpdir/pr22220b.exe",
            "",
        );
        if check {
            case.run("tmpdir/pr22220b.exe", "pass.out");
        }
    }
);

case!(
    lto_18_1,
    863,
    "lto-18 (1)",
    [crate::shared::lto_18d_o::STEP, crate::shared::liblto_18b_so::STEP, crate::shared::liblto_18c_so::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "-flto -O2",
            "lto-18a.c",
            "-flto -fuse-linker-plugin",
            "tmpdir/lto-18-1.exe",
            "tmpdir/lto-18d.o -Wl,--as-needed,-R,tmpdir -Ltmpdir -llto-18b -llto-18c",
        );
        if check {
            case.run("tmpdir/lto-18-1.exe", "lto-18.out");
        }
    }
);

case!(
    lto_18_2,
    867,
    "lto-18 (2)",
    [crate::shared::lto_18d_o::STEP, crate::shared::liblto_18b_so::STEP, crate::shared::liblto_18c_so::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "-flto -O2",
            "lto-18a.c",
            "-flto -fuse-linker-plugin",
            "tmpdir/lto-18-2.exe",
            "-Wl,--as-needed,-R,tmpdir -Ltmpdir -llto-18b -llto-18c tmpdir/lto-18d.o",
        );
        if check {
            case.run("tmpdir/lto-18-2.exe", "lto-18.out");
        }
    }
);

case!(
    lto_18_3,
    871,
    "lto-18 (3)",
    [crate::shared::lto_18d_o::STEP, crate::shared::liblto_18b_a::STEP, crate::shared::liblto_18c_a::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "-flto -O2",
            "lto-18a.c",
            "-static -flto -fuse-linker-plugin",
            "tmpdir/lto-18-3.exe",
            "tmpdir/lto-18d.o -Ltmpdir -llto-18b -llto-18c",
        );
        if check {
            case.run("tmpdir/lto-18-3.exe", "lto-18.out");
        }
    }
);

case!(
    lto_18_4,
    875,
    "lto-18 (4)",
    [crate::shared::lto_18d_o::STEP, crate::shared::liblto_18b_a::STEP, crate::shared::liblto_18c_a::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "-flto -O2",
            "lto-18a.c",
            "-static -flto -fuse-linker-plugin",
            "tmpdir/lto-18-4.exe",
            "-Ltmpdir -llto-18b -llto-18c tmpdir/lto-18d.o",
        );
        if check {
            case.run("tmpdir/lto-18-4.exe", "lto-18.out");
        }
    }
);

case!(lto_19, 879, "lto-19", [crate::shared::liblto_19_so::STEP, crate::shared::liblto_19_a::STEP], |case, check| {
    case.link_ok(
        "gcc",
        "-flto -O2",
        "lto-19c.c",
        "-Wl,--as-needed,-R,tmpdir",
        "tmpdir/lto-19.exe",
        "tmpdir/liblto-19.so tmpdir/liblto-19.a",
    );
    if check {
        case.run("tmpdir/lto-19.exe", "pass.out");
    }
});

case!(
    pr31482a,
    883,
    "pr31482a",
    [crate::shared::build_pr31482b_a::STEP, crate::shared::build_pr31482c_so::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "-flto",
            "pr31482a.c",
            "-Wl,--no-as-needed,-R,tmpdir",
            "tmpdir/pr31482a.exe",
            "tmpdir/pr31482b.a tmpdir/pr31482c.so",
        );
        if check {
            case.run("tmpdir/pr31482a.exe", "pass.out");
        }
    }
);

case!(
    pr31482b,
    887,
    "pr31482b",
    [crate::shared::build_pr31482c_so::STEP, crate::shared::build_pr31482b_a::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "-flto",
            "pr31482a.c",
            "-Wl,--no-as-needed,-R,tmpdir",
            "tmpdir/pr31482b.exe",
            "tmpdir/pr31482c.so tmpdir/pr31482b.a",
        );
        if check {
            case.run("tmpdir/pr31482b.exe", "pass1.out");
        }
    }
);

case!(
    pr31489a,
    891,
    "pr31489a",
    [crate::shared::build_pr31482b_a::STEP, crate::shared::build_pr31482c_so::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "-flto",
            "pr31482a.c",
            "-Wl,--as-needed,-R,tmpdir",
            "tmpdir/pr31489a.exe",
            "tmpdir/pr31482b.a tmpdir/pr31482c.so",
        );
        if check {
            case.run("tmpdir/pr31489a.exe", "pass.out");
        }
    }
);

case!(
    pr31489b,
    895,
    "pr31489b",
    [crate::shared::build_pr31482c_so::STEP, crate::shared::build_pr31482b_a::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "-flto",
            "pr31482a.c",
            "-Wl,--as-needed,-R,tmpdir",
            "tmpdir/pr31489b.exe",
            "tmpdir/pr31482c.so tmpdir/pr31482b.a",
        );
        if check {
            case.run("tmpdir/pr31489b.exe", "pass1.out");
        }
    }
);

case!(
    pr31615a,
    899,
    "pr31615a",
    [crate::shared::build_pr31615b_so::STEP, crate::shared::build_pr31615d_so::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "-O3 -flto",
            "pr31615a.c",
            "-Wl,-R,tmpdir",
            "tmpdir/pr31615a.exe",
            "-Wl,--as-needed tmpdir/pr31615b.so -Wl,--no-as-needed tmpdir/pr31615d.so",
        );
        if check {
            case.run("tmpdir/pr31615a.exe", "pass.out");
        }
    }
);

case!(
    pr31615b,
    904,
    "pr31615b",
    [crate::shared::build_pr31615c_so::STEP, crate::shared::build_pr31615d_so::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "-O3 -flto",
            "pr31615a.c",
            "-Wl,-R,tmpdir",
            "tmpdir/pr31615b.exe",
            "-Wl,--as-needed tmpdir/pr31615c.so -Wl,--no-as-needed tmpdir/pr31615d.so",
        );
        if check {
            case.run("tmpdir/pr31615b.exe", "pass.out");
        }
    }
);

case!(
    pr31644a,
    909,
    "pr31644a",
    [crate::shared::build_pr31644b_a::STEP, crate::shared::build_pr31644c_so::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "-flto",
            "pr31644a.c",
            "-Wl,-R,tmpdir",
            "tmpdir/pr31644a.exe",
            "-Wl,--no-as-needed tmpdir/pr31644b.a tmpdir/pr31644c.so",
        );
        if check {
            case.run("tmpdir/pr31644a.exe", "pass.out");
        }
    }
);

case!(
    pr31644b,
    913,
    "pr31644b",
    [crate::shared::build_pr31644b_a::STEP, crate::shared::build_pr31644c_so::STEP],
    |case, check| {
        case.link_ok(
            "gcc",
            "-flto",
            "pr31644a.c",
            "-Wl,-R,tmpdir",
            "tmpdir/pr31644b.exe",
            "-Wl,--as-needed tmpdir/pr31644b.a tmpdir/pr31644c.so",
        );
        if check {
            case.run("tmpdir/pr31644b.exe", "pass.out");
        }
    }
);

case!(lto_8, 921, "LTO 8", [crate::basic::compile_8b::STEP, crate::basic::compile_8a::STEP], |case, check| {
    case.link_ok(
        "gcc",
        "",
        "dummy.c",
        "-O2 -flto -fuse-linker-plugin tmpdir/lto-8b.o tmpdir/lto-8a.o",
        "tmpdir/lto-8.exe",
        "",
    );
    if check {
        case.run("tmpdir/lto-8.exe", "lto-8.out");
    }
});

case!(lto_tls_ie, 924, "LTO TLS IE", [], |case, check| {
    case.link_ok("gcc", "", "run-ie.c", "-O2 -flto -fuse-linker-plugin", "tmpdir/run-ie.exe", "");
    if check {
        case.run("tmpdir/run-ie.exe", "run-ie.out");
    }
});
