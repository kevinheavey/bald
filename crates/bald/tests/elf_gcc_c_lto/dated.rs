use crate::support::{Artifact, Scan};

gcc_case!(case_20081024, "20081024", Run, 1);
gcc_case!(case_20081111, "20081111", Run, 2);
gcc_case!(case_20081112, "20081112", Run, 2);
gcc_case!(
    case_20081115, "20081115", Run, 3,
    variants: &["-O2 -DOPTIMIZE -flto -flto-partition=1to1", "-O0 -flto -flto-partition=1to1"],
);
gcc_case!(
    case_20081118, "20081118", Run, 3,
    variants: &["-O2 -DOPTIMIZE -flto -flto-partition=1to1", "-O0 -flto -flto-partition=1to1"],
);
gcc_case!(
    case_20081120_1, "20081120-1", Link, 2,
    variants: &["-flto -r -nostdlib"],
    link_flags: "-flinker-output=nolto-rel",
);
gcc_case!(
    case_20081120_2, "20081120-2", Link, 2,
    variants: &["-flto -flto-partition=1to1 -r -nostdlib"],
    link_flags: "-flinker-output=nolto-rel",
);
gcc_case!(case_20081125, "20081125", Run, 2);
gcc_case!(
    case_20081126, "20081126", Link, 1,
    variants: &["-flto -r -nostdlib"],
    link_flags: "-flinker-output=nolto-rel",
);
gcc_case!(
    case_20081201_1, "20081201-1", Run, 3,
    variants: &["-O2 -DOPTIMIZE -flto -flto-partition=1to1", "-O0 -flto -flto-partition=1to1"],
);
gcc_case!(
    case_20081201_2, "20081201-2", Run, 2,
    variants: &["-O3 -flto -flto-partition=1to1"],
);
gcc_case!(
    case_20081202_1, "20081202-1", Run, 2,
    variants: &["-flto -flto-partition=1to1 -O3"],
);
gcc_case!(
    case_20081204_2, "20081204-2", Link, 1,
    variants: &["-w -flto -fPIC -r -nostdlib"],
    link_flags: "-flinker-output=nolto-rel",
);
gcc_case!(case_20081210_1, "20081210-1", Run, 1);
gcc_case!(
    case_20081212_1, "20081212-1", Link, 1,
    variants: &["-r -nostdlib"],
    link_flags: "-flinker-output=nolto-rel",
    scans: &[Scan(Artifact::Symbols, r#"(?m)\bexported_var$"#, None)],
);
gcc_case!(case_20081222, "20081222", Run, 2);
gcc_case!(
    case_20081224, "20081224", Link, 2,
    variants: &["-flto -flto-partition=1to1 -r -nostdlib -fPIC"],
    link_flags: "-flinker-output=nolto-rel",
);
gcc_case!(
    case_20090116, "20090116", Link, 1,
    variants: &["-O1 -flto -flto-partition=1to1 -fPIC"],
    link_flags: "-r -nostdlib -O0 -flinker-output=nolto-rel",
);
gcc_case!(
    case_20090120, "20090120", Run, 1,
    variants: &["-flto -funsigned-char"],
);
gcc_case!(
    case_20090126_1, "20090126-1", Link, 1,
    variants: &["-O0 -flto -flto-partition=1to1"],
    link_flags: "-r -nostdlib -O2 -flto -flto-partition=1to1 -flinker-output=nolto-rel",
);
gcc_case!(
    case_20090126_2, "20090126-2", Link, 1,
    variants: &["-fPIC -O2 -flto -flto-partition=1to1"],
    link_flags: "-fno-PIC -r -nostdlib -O2 -flto -flto-partition=1to1 -flinker-output=nolto-rel",
);
gcc_case!(
    case_20090206_1, "20090206-1", Link, 1,
    variants: &["-fPIC -r -nostdlib -flto -flto-partition=1to1 -msse2"],
    link_flags: "-flinker-output=nolto-rel",
    suppress_link_flags: "-fPIC -msse2",
);
gcc_case!(
    case_20090206_2, "20090206-2", Link, 1,
    variants: &["-flto -flto-partition=1to1 -fPIC"],
    suppress_link_flags: "-fPIC",
);
gcc_case!(
    case_20090210, "20090210", Run, 2,
    source_flags: &[(1, "-fPIC")],
    suppress_link_flags: "-fPIC",
);
gcc_case!(case_20090213, "20090213", Run, 2);
gcc_case!(case_20090218, "20090218", Run, 4);
gcc_case!(
    case_20090218_1, "20090218-1", Run, 2,
    source_flags: &[(1, "-fgnu89-inline")],
);
gcc_case!(
    case_20090218_2, "20090218-2", Run, 2,
    source_flags: &[(1, "-fgnu89-inline")],
);
gcc_case!(
    case_20090219, "20090219", Link, 1,
    variants: &["-O3 -flto -flto-partition=1to1 -fPIC -r -nostdlib"],
    link_flags: "-flinker-output=nolto-rel",
);
gcc_case!(case_20090312, "20090312", Link, 2);
gcc_case!(case_20090313, "20090313", Run, 1);
gcc_case!(case_20090706_1, "20090706-1", Run, 1);
gcc_case!(case_20090706_2, "20090706-2", Run, 1);
gcc_case!(case_20090717, "20090717", Run, 2);
gcc_case!(
    case_20090729, "20090729", Run, 2,
    variants: &["-fcommon -w", "-fcommon"],
);
gcc_case!(case_20090812, "20090812", Run, 2);
gcc_case!(
    case_20090914_1, "20090914-1", Link, 1,
    variants: &["-flto -g -fvar-tracking-assignments"],
    suppress_link_flags: "-g -fvar-tracking-assignments",
);
gcc_case!(case_20090914_2, "20090914-2", Run, 1);
gcc_case!(case_20091005_1, "20091005-1", Run, 2);
gcc_case!(
    case_20091005_2, "20091005-2", Link, 1,
    variants: &["-fstrict-aliasing -flto"],
);
gcc_case!(case_20091006_1, "20091006-1", Link, 2);
gcc_case!(
    case_20091006_2, "20091006-2", Link, 3,
    link_flags: "-w",
);
gcc_case!(
    case_20091013_1, "20091013-1", Link, 3,
    variants: &["-fPIC -r -nostdlib -flto", "-fPIC -r -nostdlib -O2 -flto"],
    source_flags: &[(2, "-std=gnu17 -Wno-stringop-overread")],
    link_flags: "-flinker-output=nolto-rel -Wno-stringop-overread",
);
gcc_case!(
    case_20091014_1, "20091014-1", Link, 1,
    variants: &["-fPIC -r -nostdlib -flto"],
    link_flags: "-flinker-output=nolto-rel",
);
gcc_case!(
    case_20091015_1, "20091015-1", Link, 3,
    variants: &["-fPIC -r -nostdlib -O2 -flto", "-fPIC -r -nostdlib -O2 -flto -flto-partition=1to1"],
    source_flags: &[(2, "-std=gnu17")],
    link_flags: "-flinker-output=nolto-rel",
);
gcc_case!(
    case_20091016_1, "20091016-1", Link, 2,
    variants: &["-fPIC -r -nostdlib -O2 -flto"],
    link_flags: "-flinker-output=nolto-rel",
);
gcc_case!(case_20091017_1, "20091017-1", Run, 2);
gcc_case!(
    case_20091020_1, "20091020-1", Link, 2,
    variants: &["-fPIC -r -nostdlib -flto"],
    link_flags: "-flinker-output=nolto-rel",
);
gcc_case!(
    case_20091020_2, "20091020-2", Link, 2,
    variants: &["-fPIC -r -nostdlib -flto"],
    link_flags: "-flinker-output=nolto-rel",
);
gcc_case!(
    case_20091027_1, "20091027-1", Link, 2,
    link_flags: "-r -nostdlib -flinker-output=nolto-rel",
);
gcc_case!(
    case_20091209_1, "20091209-1", Link, 1,
    variants: &["-O3 -fno-early-inlining -flto"],
);
gcc_case!(case_20091216_1, "20091216-1", Run, 1);
gcc_case!(
    case_20100103_1, "20100103-1", Link, 1,
    variants: &["-funsigned-char -flto", "-fsigned-char -flto"],
);
gcc_case!(
    case_20100103_2, "20100103-2", Link, 1,
    variants: &["-O -flto -funsigned-char", "-O -flto -fsigned-char"],
);
gcc_case!(
    case_20100227_1, "20100227-1", Link, 2,
    link_flags: "-w",
);
gcc_case!(case_20100423_1, "20100423-1", Run, 2);
gcc_case!(
    case_20100423_2, "20100423-2", Link, 2,
    variants: &["-O2 -flto -flto-partition=none", "-O2 -flto -flto-partition=1to1", "-O3 -flto -flto-partition=none", "-O3 -flto -flto-partition=1to1"],
);
gcc_case!(
    case_20100426, "20100426", Link, 1,
    variants: &["-r -nostdlib -flto -g"],
    link_flags: "-flinker-output=nolto-rel",
);
gcc_case!(
    case_20100430_1, "20100430-1", Link, 1,
    variants: &["-O2 -fprofile-arcs -flto -r -nostdlib"],
    link_flags: "-flinker-output=nolto-rel",
);
gcc_case!(case_20100518, "20100518", Link, 1);
gcc_case!(
    case_20100603_1, "20100603-1", Link, 1,
    link_flags: "-r -nostdlib -flinker-output=nolto-rel",
);
gcc_case!(
    case_20100603_2, "20100603-2", Link, 1,
    link_flags: "-r -nostdlib -flinker-output=nolto-rel",
);
gcc_case!(
    case_20100603_3, "20100603-3", Link, 1,
    link_flags: "-r -nostdlib -flinker-output=nolto-rel",
);
gcc_case!(case_20100709_1, "20100709-1", Link, 2);
gcc_case!(case_20100720_1, "20100720-1", Run, 2);
gcc_case!(case_20100720_2, "20100720-2", Run, 2);
gcc_case!(case_20100720_3, "20100720-3", Run, 2);
gcc_case!(
    case_20100720_4, "20100720-4", Link, 1,
    variants: &["-flto -fsigned-char", "-flto -funsigned-char"],
);
gcc_case!(
    case_20100722_1, "20100722-1", Run, 1,
    link_flags: "-fuse-linker-plugin",
);
gcc_case!(case_20100724_1, "20100724-1", Link, 2);
gcc_case!(
    case_20100825_1, "20100825-1", Link, 1,
    variants: &["-O3 -flto"],
);
gcc_case!(case_20101009_1, "20101009-1", Link, 1);
gcc_case!(case_20101009_2, "20101009-2", Link, 3);
gcc_case!(case_20101125_1, "20101125-1", Link, 2);
gcc_case!(
    case_20110201_1, "20110201-1", Run, 1,
    variants: &["-O0 -flto -fno-math-errno"],
);
gcc_case!(
    case_20111207_1, "20111207-1", Run, 4,
    variants: &["-flto -fcommon", "-fcommon", "-fcommon", "-fcommon"],
    source_flags: &[(1, "-fno-lto")],
    link_flags: "-fuse-linker-plugin",
);
gcc_case!(
    case_20111207_2, "20111207-2", Run, 1,
    variants: &["-g -O -flto"],
);
gcc_case!(
    case_20111213_1, "20111213-1", Link, 1,
    variants: &["-flto -g"],
    link_flags: "-r -nostdlib -flinker-output=nolto-rel",
);
gcc_case!(
    case_20120723, "20120723", Run, 2,
    variants: &["-O3 -fno-early-inlining -flto -Wno-lto-type-mismatch"],
);
