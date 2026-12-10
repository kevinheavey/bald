gcc_case!(case_20080908, "20080908", Assemble, 1);
gcc_case!(
    case_20080917, "20080917", Assemble, 1,
    variants: &["-O2 -funsigned-char"],
);
gcc_case!(
    case_20080924, "20080924", Assemble, 1,
    variants: &["-O2 -flto -funsigned-char"],
);
gcc_case!(
    case_20081109, "20081109", Assemble, 1,
    variants: &["-fpermissive -w -flto"],
);
gcc_case!(case_20091020_3, "20091020-3", Assemble, 1);
gcc_case!(case_20100104, "20100104", Assemble, 1);
gcc_case!(case_20100108, "20100108", Assemble, 1);
gcc_case!(case_pr45721, "pr45721", Assemble, 2);
gcc_case!(
    case_pr47188, "pr47188", Assemble, 2,
    source_flags: &[(1, "-fno-lto")],
    link_flags: "-fuse-linker-plugin -fwhole-program",
);
gcc_case!(case_pr64373, "pr64373", Assemble, 1);
gcc_case!(
    case_pr83719, "pr83719", Assemble, 1,
    variants: &["-flto -g -gsplit-dwarf"],
);
