//! Driver checks with custom setup, relocatable links, resource limits, and archive variants.

use crate::basic::{
    build_common_2a_o, build_libcommon_2_a, build_liblto_3_a, compile_4a, compile_4b, compile_4c, compile_5a,
    compile_5b, compile_10a, compile_10b, compile_pr_ld_12365, compile_pr_ld_12942_1, compile_pr_ld_12942_2,
};
use crate::shared::{build_libpr15146d_a, build_libpr16746a_a, build_libpr16746b_a, build_pr15146c_so};
use crate::support::{Case, Step, low_fd_limit, messages};
use std::process::{Command, Output};

case!(pr_32083, 946, "PR ld/32083", [build_common_2a_o::STEP, build_libcommon_2_a::STEP], |case, _| {
    let mut command = case.linker(
        "gcc",
        "-O2 -fcommon -flto tmpdir/common-2a.o tmpdir/libcommon-2.a tmpdir/libcommon-2.a",
        "tmpdir/common-2",
    );
    let output = case.output(&mut command);
    if !output.status.success() {
        // GCC plugins predating claim-file hook v2 can report this error.
        case.status(&command, &output, false);
        case.pattern("lto1: fatal error: multiple prevailing defs for 'func'", &messages(&output));
    }
});

case!(pr_15146_2, 958, "PR ld/15146 (2)", [build_libpr15146d_a::STEP, build_pr15146c_so::STEP], |case, _| {
    let mut command = case.linker(
        "gcc",
        "-O2 -flto -fuse-linker-plugin -Wl,-rpath-link,.,--no-copy-dt-needed-entries,--no-as-needed tmpdir/pr15146d.o tmpdir/pr15146c.so",
        "tmpdir/pr15146-2.exe",
    );
    let output = case.output(&mut command);
    case.status(&command, &output, false);
    case.pattern(r"(?i)undefined (reference to )?symbol.*\bxxx\b|undefined reference.*\bxxx\b", &messages(&output));
});

fn warning_from_native_object(case: &Case, objects: &str) {
    let flags = format!("-O2 -flto -fuse-linker-plugin {objects}");
    let output = case.ok(&mut case.linker("gcc", &flags, "tmpdir/pr16746.exe"));
    let diagnostics = messages(&output);
    case.pattern(r"warning: .*foobar", &diagnostics);
    assert!(!diagnostics.contains("symbol from plugin"), "{diagnostics}");
}

case!(pr_16746_3, 965, "PR ld/16746 (3)", [build_libpr16746a_a::STEP, build_libpr16746b_a::STEP], |case, _| {
    warning_from_native_object(case, "tmpdir/pr16746b.o tmpdir/pr16746d.o");
});

case!(pr_16746_4, 972, "PR ld/16746 (4)", [build_libpr16746a_a::STEP, build_libpr16746b_a::STEP], |case, _| {
    warning_from_native_object(case, "tmpdir/pr16746d.o tmpdir/pr16746b.o");
});

const PR28138: &str = "tmpdir/pr28138";

fn link_pr28138(case: &Case) {
    let mut command = case.linker("gcc", "tmpdir/pr28138.o tmpdir/pr28138.a", PR28138);
    low_fd_limit(&mut command);
    case.ok(&mut command);
}

// The upstream lines 1006 and 1008 report the pass and fail branches of
// this single runtime assertion. Line 1011 reports the link-only branch.
case!(
    pr_28138_build_and_run,
    1006,
    "PR ld/28138 (build & run)",
    [build_pr28138_a::STEP, build_pr28138_o::STEP],
    |case, _| {
        link_pr28138(case);
        case.run(PR28138, "pass.out");
    }
);

case!(
    pr_28138_build_only,
    1011,
    "PR ld/28138 (build only)",
    [build_pr28138_a::STEP, build_pr28138_o::STEP],
    |case, _| {
        link_pr28138(case);
    }
);

case!(build_liblto_4_a, 1017, "Build liblto-4.a", [compile_4a::STEP, compile_4b::STEP, compile_4c::STEP], |case, _| {
    case.ok(&mut case.command("ar", "rc tmpdir/liblto-4.a tmpdir/lto-4a.o tmpdir/lto-4b.o tmpdir/lto-4c.o"));
});

case!(
    build_liblto_11_a,
    1026,
    "Build liblto-11.a",
    [crate::basic::compile_11a::STEP, crate::basic::compile_11b::STEP, crate::basic::compile_11c::STEP],
    |case, _| {
        case.ok(&mut case
            .command("ar", "rc --plugin=PLUGIN tmpdir/liblto-11.a tmpdir/lto-11a.o tmpdir/lto-11b.o tmpdir/lto-11c.o"));
    }
);

case!(pr_12365, 1046, "PR ld/12365", [compile_pr_ld_12365::STEP], |case, _| {
    let mut command = case.linker(
        "gcc",
        "-O2 -flto -flto-partition=none -fuse-linker-plugin tmpdir/pr12365a.o tmpdir/pr12365b.o tmpdir/pr12365c.o",
        "tmpdir/pr12365",
    );
    let output = case.output(&mut command);
    if output.status.success() {
        let symbols = case.dump("readelf", "-s -W", "tmpdir/pr12365");
        assert!(!symbols.contains("my_bcopy"), "{symbols}");
    } else {
        case.status(&command, &output, false);
        case.pattern(r"undefined (reference to |symbol: ).*\bmy_bcopy\b", &messages(&output));
    }
});

case!(pr_12942_3, 1093, "PR ld/12942 (3)", [compile_pr_ld_12942_1::STEP, compile_pr_ld_12942_2::STEP], |case, _| {
    let mut command =
        case.linker("g++", "-O2 -flto -fuse-linker-plugin tmpdir/pr12942b.o tmpdir/pr12942a.o", "tmpdir/pr12942-3.exe");
    let output = case.output(&mut command);
    case.status(&command, &output, false);
    case.pattern(r"undefined (reference to |symbol: ).*link_error\(\)", &messages(&output));
});

case!(pr_23460, 1122, "PR binutils/23460", [build_pr23460_o::STEP], |case, _| {
    let mut archive = case.command(
        "ar",
        "rc --plugin=PLUGIN tmpdir/libpr23460.a tmpdir/pr23460a.o tmpdir/pr23460b.o tmpdir/pr23460c.o tmpdir/pr23460d.o tmpdir/pr23460e.o tmpdir/pr23460f.o",
    );
    low_fd_limit(&mut archive);
    case.ok(&mut archive);
    case.ok(&mut case.command("ranlib", "--plugin=PLUGIN tmpdir/libpr23460.a"));
});

fn check_relocatable(case: &Case, check: bool, args: &str, target: &str, dump: (&str, &str, &str)) {
    let dummy = case.compile("gcc", "", "dummy.s");
    case.direct_link(args, target, &dummy);
    if check {
        let (tool, flags, expected) = dump;
        case.compare(expected, &case.dump(tool, flags, target));
    }
}

case!(lto_3r, 1136, "lto-3r", [build_liblto_3_a::STEP], |case, check| {
    check_relocatable(
        case,
        check,
        "-r tmpdir/lto-3b.o --no-error-execstack",
        "tmpdir/lto-3.o",
        ("nm", "-p", "lto-3r.d"),
    );
});

case!(lto_4r_a, 1138, "lto-4r-a", [compile_4a::STEP, compile_4b::STEP, compile_4c::STEP], |case, check| {
    check_relocatable(
        case,
        check,
        "-r tmpdir/lto-4a.o tmpdir/lto-4b.o tmpdir/lto-4c.o",
        "tmpdir/lto-4r-a.o",
        ("objdump", "-h", "lto-4r-a.d"),
    );
});

case!(lto_4r_b, 1140, "lto-4r-b", [compile_4a::STEP, compile_4b::STEP], |case, check| {
    check_relocatable(
        case,
        check,
        "-r tmpdir/lto-4a.o tmpdir/lto-4b.o",
        "tmpdir/lto-4r-b.o",
        ("objdump", "-h", "lto-4r-b.d"),
    );
});

case!(lto_4r_c, 1142, "lto-4r-c", [lto_4r_b::STEP, compile_4c::STEP], |case, check| {
    check_relocatable(
        case,
        check,
        "-r tmpdir/lto-4r-b.o tmpdir/lto-4c.o --no-warn-execstack --no-error-execstack",
        "tmpdir/lto-4r-c.o",
        ("objdump", "-h", "lto-4r-c.d"),
    );
});

case!(lto_4r_d, 1144, "lto-4r-d", [build_liblto_4_a::STEP], |case, check| {
    check_relocatable(
        case,
        check,
        "-r --whole-archive tmpdir/liblto-4.a",
        "tmpdir/lto-4r-d.o",
        ("objdump", "-h", "lto-4r-d.d"),
    );
});

case!(lto_5r, 1146, "lto-5r", [compile_5a::STEP, compile_5b::STEP], |case, check| {
    check_relocatable(
        case,
        check,
        "-r tmpdir/lto-5a.o tmpdir/lto-5b.o --no-error-execstack",
        "tmpdir/lto-5.o",
        ("nm", "-p", "lto-5r.d"),
    );
});

case!(lto_10r, 1148, "lto-10r", [compile_10a::STEP, compile_10b::STEP], |case, check| {
    check_relocatable(
        case,
        check,
        "-r tmpdir/lto-10a.o tmpdir/lto-10b.o",
        "tmpdir/lto-10.o",
        ("objdump", "-h", "lto-10r.d"),
    );
});

case!(nm_mixed_object, 1150, "nm mixed object", [lto_10r::STEP], |case, _| {
    let dump = case.dump("nm", "--plugin=PLUGIN", "tmpdir/lto-10.o");
    case.pattern(r"(?m) [DT] main$", &dump);
});
case!(build_pr28138_a, 982, "Build pr28138.a", [], |case, _| {
    let objects =
        case.compile("gcc", "", "pr28138-1.c pr28138-2.c pr28138-3.c pr28138-4.c pr28138-5.c pr28138-6.c pr28138-7.c");
    case.archive("-T", "tmpdir/pr28138.a", &objects);
});

case!(build_pr28138_o, 988, "Build pr28138.o", [], |case, _| {
    case.compile("gcc", "", "pr28138.c");
});

case!(build_pr22721a_so, 1066, "Build pr22721a.so", [], |case, _| {
    case.link_ok(
        "gcc",
        "",
        "pr22721a.s",
        "-shared -nostdlib -nostartfiles -Wl,-version-script,pr22721.t",
        "tmpdir/pr22721a.so",
        "",
    );
});

case!(build_pr22721b_o, 1075, "Build pr22721b.o", [], |case, _| {
    case.compile("gcc", "-O2 -fPIC -flto -fno-fat-lto-objects", "pr22721b.c");
});

case!(
    build_pr_ld_pr22721,
    1081,
    "Build PR ld/pr22721",
    [build_pr22721b_o::STEP, build_pr22721a_so::STEP],
    |case, _| {
        case.link_ok(
            "gcc",
            "",
            "dummy.c",
            "-O2 -flto -fuse-linker-plugin -nostdlib -nostartfiles -Wl,-e,_start tmpdir/pr22721b.o tmpdir/pr22721a.so",
            "tmpdir/pr22721.exe",
            "",
        );
    }
);

case!(build_pr23460_o, 1102, "Build pr23460*.o", [], |case, _| {
    case.compile(
        "gcc",
        "-O2 -fPIC -flto -fno-fat-lto-objects",
        "pr23460a.c pr23460b.c pr23460c.c pr23460d.c pr23460e.c pr23460f.c",
    );
});

case!(pr_19317_2, 1166, "PR ld/19317 (2)", [crate::basic::pr_19317_1::STEP], |case, _| {
    let objects = case.compile("gcc", "", "dummy.s");
    case.direct_link("-r tmpdir/pr19317.o --no-error-execstack", "tmpdir/pr19317-r.o", &objects);
});

case!(build_pr22983, 1189, "Build pr22983", [], |case, check| {
    case.link_ok("gcc", "-flto", "pr22983a.c pr22983b.c", "-Wl,--dynamic-list,pr22983.t", "tmpdir/pr22983", "");
    if check {
        case.compare("pr22983.1.d", &case.dump("readelf", "--dyn-syms --wide", "tmpdir/pr22983"));
    }
    if check {
        case.compare("pr22983.2.d", &case.dump("readelf", "--dyn-syms --wide", "tmpdir/pr22983"));
    }
    if check {
        case.compare("pr22983.3.d", &case.dump("readelf", "--dyn-syms --wide", "tmpdir/pr22983"));
    }
    if check {
        case.compare("pr22983.4.d", &case.dump("readelf", "--dyn-syms --wide", "tmpdir/pr22983"));
    }
});

case!(build_fatpr20103a_a, 1237, "Build fatpr20103a.a", [], |case, _| {
    let objects = case.compile("gcc", "-flto -ffat-lto-objects", "pr20103a.c");
    case.archive("--plugin=PLUGIN", "tmpdir/fatpr20103a.a", &objects);
});

case!(build_fatpr20103b_a, 1242, "Build fatpr20103b.a", [], |case, _| {
    let objects = case.compile("gcc", "-flto -ffat-lto-objects", "pr20103b.c");
    case.archive("--plugin=PLUGIN", "tmpdir/fatpr20103b.a", &objects);
});

case!(build_fatpr20103c_a, 1247, "Build fatpr20103c.a", [], |case, _| {
    let objects = case.compile("gcc", "-flto -ffat-lto-objects", "pr20103c.c");
    case.archive("--plugin=PLUGIN", "tmpdir/fatpr20103c.a", &objects);
});

case!(build_thinpr20103a_a, 1252, "Build thinpr20103a.a", [], |case, _| {
    let objects = case.compile("gcc", "-flto -fno-fat-lto-objects", "pr20103a.c");
    case.archive("--plugin=PLUGIN", "tmpdir/thinpr20103a.a", &objects);
});

case!(build_thinpr20103b_a, 1257, "Build thinpr20103b.a", [], |case, _| {
    let objects = case.compile("gcc", "-flto -fno-fat-lto-objects", "pr20103b.c");
    case.archive("--plugin=PLUGIN", "tmpdir/thinpr20103b.a", &objects);
});

case!(build_thinpr20103c_a, 1262, "Build thinpr20103c.a", [], |case, _| {
    let objects = case.compile("gcc", "-flto -fno-fat-lto-objects", "pr20103c.c");
    case.archive("--plugin=PLUGIN", "tmpdir/thinpr20103c.a", &objects);
});

case!(
    build_pr20103a,
    1267,
    "Build pr20103a",
    [build_thinpr20103a_a::STEP, build_thinpr20103b_a::STEP, build_thinpr20103c_a::STEP],
    |case, _| {
        case.link_ok("gcc", "-O2 -flto", "dummy.c", "-O2 -flto -Wl,--start-group tmpdir/thinpr20103a.a tmpdir/thinpr20103b.a tmpdir/thinpr20103c.a -Wl,--end-group", "tmpdir/pr20103a", "");
    }
);

case!(
    build_pr20103b,
    1273,
    "Build pr20103b",
    [build_fatpr20103a_a::STEP, build_fatpr20103b_a::STEP, build_fatpr20103c_a::STEP],
    |case, _| {
        case.link_ok("gcc", "-O2 -flto", "dummy.c", "-O2 -flto -Wl,--start-group tmpdir/fatpr20103a.a tmpdir/fatpr20103b.a tmpdir/fatpr20103c.a -Wl,--end-group", "tmpdir/pr20103b", "");
    }
);

case!(
    build_pr20103c,
    1279,
    "Build pr20103c",
    [build_fatpr20103a_a::STEP, build_fatpr20103b_a::STEP, build_fatpr20103c_a::STEP],
    |case, _| {
        case.link_ok(
            "gcc",
            "-O2",
            "dummy.c",
            "-O2 -Wl,--start-group tmpdir/fatpr20103a.a tmpdir/fatpr20103b.a tmpdir/fatpr20103c.a -Wl,--end-group",
            "tmpdir/pr20103c",
            "",
        );
    }
);

case!(build_fatpr23935_a, 1285, "Build fatpr23935.a", [], |case, _| {
    let objects = case.compile("gcc", "-flto -fno-builtin -ffat-lto-objects", "pr23935a.c");
    case.archive("--plugin=PLUGIN", "tmpdir/fatpr23935.a", &objects);
});

case!(build_pr23935b_o, 1292, "Build pr23935b.o", [], |case, _| {
    case.compile("gcc", "-flto -fno-fat-lto-objects", "pr23935b.c");
});

case!(build_pr23935, 1297, "Build pr23935", [build_pr23935b_o::STEP, build_fatpr23935_a::STEP], |case, _| {
    case.link_ok(
        "gcc",
        "-flto -fno-fat-lto-objects",
        "dummy.c",
        "-static -flto -Wl,-emain -nostdlib tmpdir/pr23935b.o tmpdir/fatpr23935.a",
        "tmpdir/pr23935",
        "",
    );
});

case!(
    build_pr20103d,
    1313,
    "Build pr20103d",
    [build_thinpr20103a_a::STEP, build_thinpr20103b_a::STEP, build_thinpr20103c_a::STEP],
    |case, _| {
        case.link_ok(
            "gcc",
            "-O2",
            "dummy.c",
            "-O2 -Wl,--start-group tmpdir/thinpr20103a.a tmpdir/thinpr20103b.a tmpdir/thinpr20103c.a -Wl,--end-group",
            "tmpdir/pr20103d",
            "",
        );
    }
);

const PR20103_FAT: &str = "tmpdir/fatpr20103a.a tmpdir/fatpr20103b.a tmpdir/fatpr20103c.a";
const PR20103_SLIM: &str = "tmpdir/thinpr20103a.a tmpdir/thinpr20103b.a tmpdir/thinpr20103c.a";

fn pr20103_link(case: &Case, flags: &str, archives: &str) -> (Command, Output) {
    let args = format!("-O2 {flags} {archives}");
    let mut command = case.linker("gcc", &args, "tmpdir/pr20103.exe");
    let output = case.output(&mut command);
    (command, output)
}

fn pr20103_resolution(case: &Case, flags: &str, archives: &str, fat: bool) {
    let (command, output) = pr20103_link(case, flags, archives);
    case.status(&command, &output, fat);
    if !fat {
        case.pattern(r"undefined (reference to |symbol: ).*\bdead\b", &messages(&output));
    }
}

fn pr20103_claim(case: &Case, flags: &str, archives: &str, fat: bool) {
    let (command, output) = pr20103_link(case, flags, archives);
    case.status(&command, &output, fat);
    let diagnostics = messages(&output);
    assert!(!diagnostics.contains("plugin needed to handle lto object"), "{diagnostics}");
}

case!(
    pr20103_slim_lto_resolution,
    1307,
    "PR ld/20103 slim with -flto (1)",
    [build_thinpr20103a_a::STEP, build_thinpr20103b_a::STEP, build_thinpr20103c_a::STEP],
    |case, _| {
        pr20103_resolution(case, "-flto", PR20103_SLIM, false);
    }
);

case!(
    pr20103_slim_lto_claim,
    1307,
    "PR ld/20103 slim with -flto (2)",
    [build_thinpr20103a_a::STEP, build_thinpr20103b_a::STEP, build_thinpr20103c_a::STEP],
    |case, _| {
        pr20103_claim(case, "-flto", PR20103_SLIM, false);
    }
);

case!(
    pr20103_fat_lto_resolution,
    1308,
    "PR ld/20103 fat with -flto (1)",
    [build_fatpr20103a_a::STEP, build_fatpr20103b_a::STEP, build_fatpr20103c_a::STEP],
    |case, _| {
        pr20103_resolution(case, "-flto", PR20103_FAT, true);
    }
);

case!(
    pr20103_fat_lto_claim,
    1308,
    "PR ld/20103 fat with -flto (2)",
    [build_fatpr20103a_a::STEP, build_fatpr20103b_a::STEP, build_fatpr20103c_a::STEP],
    |case, _| {
        pr20103_claim(case, "-flto", PR20103_FAT, true);
    }
);

case!(
    pr20103_fat_default_resolution,
    1309,
    "PR ld/20103 fat with default options (1)",
    [build_fatpr20103a_a::STEP, build_fatpr20103b_a::STEP, build_fatpr20103c_a::STEP],
    |case, _| {
        pr20103_resolution(case, "", PR20103_FAT, true);
    }
);

case!(
    pr20103_fat_default_claim,
    1309,
    "PR ld/20103 fat with default options (2)",
    [build_fatpr20103a_a::STEP, build_fatpr20103b_a::STEP, build_fatpr20103c_a::STEP],
    |case, _| {
        pr20103_claim(case, "", PR20103_FAT, true);
    }
);

case!(
    pr20103_slim_default_resolution,
    1320,
    "PR ld/20103 slim with default options (1)",
    [build_thinpr20103a_a::STEP, build_thinpr20103b_a::STEP, build_thinpr20103c_a::STEP],
    |case, _| {
        pr20103_resolution(case, "", PR20103_SLIM, false);
    }
);

case!(
    pr20103_slim_default_claim,
    1320,
    "PR ld/20103 slim with default options (2)",
    [build_thinpr20103a_a::STEP, build_thinpr20103b_a::STEP, build_thinpr20103c_a::STEP],
    |case, _| {
        pr20103_claim(case, "", PR20103_SLIM, false);
    }
);
