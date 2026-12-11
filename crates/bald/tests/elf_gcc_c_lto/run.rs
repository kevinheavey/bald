use crate::support::{Artifact, Scan};

gcc_case!(
    case_alias_1, "alias-1", Run, 2,
    variants: &["-O2 -flto"],
    source_flags: &[(1, "-fno-strict-aliasing")],
);
gcc_case!(
    case_alias_access_path_2, "alias-access-path-2", Run, 1,
    variants: &["-O3 -flto -fno-early-inlining"],
);
gcc_case!(
    case_bitint_lto_1, "bitint-lto-1", Run, 1,
    min_gcc: 17,
);
gcc_case!(
    case_c_compatible_types_1, "c-compatible-types-1", Run, 2,
    variants: &["-O3 -fcommon", "-fcommon"],
);
gcc_case!(
    case_const_uniq, "const-uniq", Run, 2,
    variants: &["-Os -flto -flto-partition=none", "-Os -flto -flto-partition=1to1"],
);
gcc_case!(
    case_embed_1, "embed-1", Run, 2,
    variants: &["-std=c23 -flto"],
    min_gcc: 16,
);
gcc_case!(
    case_ipacp, "ipacp", Run, 2,
    variants: &["-O1 -flto -flto-partition=1to1 -fipa-cp -fipa-cp-clone"],
);
gcc_case!(
    case_ipareference, "ipareference", Run, 2,
    variants: &["-O1 -flto -flto-partition=1to1"],
);
gcc_case!(
    case_ipareference2, "ipareference2", Run, 2,
    variants: &["-O1 -flto -flto-partition=1to1 -fwhole-program"],
);
gcc_case!(
    case_materialize_1, "materialize-1", Run, 2,
    variants: &["-O3 -flto -flto-partition=1to1 -fgnu89-inline"],
);
gcc_case!(
    case_modref_1, "modref-1", Run, 2,
    variants: &["-O2 -flto-partition=max -flto"],
);
gcc_case!(
    case_modref_2, "modref-2", Run, 1,
    variants: &["-O2 -flto-partition=max -flto -fno-ipa-sra"],
    link_flags: "-lm",
);
gcc_case!(
    case_modref_3, "modref-3", Run, 2,
    variants: &["-O2 -flto-partition=max -fdump-ipa-modref -fno-ipa-sra -fno-ipa-cp -flto"],
    scans: &[Scan(Artifact::Wpa("modref"), r#"parm 1 flags: no_direct_clobber no_direct_escape"#, None)],
);
gcc_case!(
    case_modref_4, "modref-4", Run, 2,
    variants: &["-O2 -flto-partition=max -fdump-ipa-modref -fno-ipa-sra -flto"],
    scans: &[Scan(Artifact::Wpa("modref"), r#"parm 1 flags: no_direct_clobber no_direct_escape"#, None)],
);
gcc_case!(
    case_pr101868, "pr101868", Run, 4,
    variants: &["-O2 -fno-strict-aliasing -flto"],
);
gcc_case!(
    case_pr101949, "pr101949", Run, 2,
    variants: &["-O2 -fipa-pta -flto -flto-partition=1to1"],
);
gcc_case!(
    case_pr107769, "pr107769", Run, 1,
    variants: &["-flto -O2 -finline-limit=150"],
);
gcc_case!(
    case_pr109778, "pr109778", Run, 2,
    variants: &["-O2 -flto"],
);
gcc_case!(
    case_pr111157, "pr111157", Run, 2,
    variants: &["-O2 -flto=auto"],
    link_flags: "-flto-partition=1to1",
);
gcc_case!(
    case_pr113359_1, "pr113359-1", Run, 2,
    variants: &["-O2 -flto -fno-strict-aliasing -fno-ipa-cp --disable-tree-esra"],
);
gcc_case!(
    case_pr113359_2, "pr113359-2", Run, 2,
    variants: &["-O2 -flto -fno-strict-aliasing -fno-ipa-cp --disable-tree-esra -fdump-ipa-icf-details"],
    scans: &[Scan(Artifact::Wpa("icf"), r#"Semantic equality hit:geta/.*getb/"#, None)],
);
gcc_case!(
    case_pr113359_3, "pr113359-3", Run, 2,
    variants: &["-O2 -flto -fno-strict-aliasing -fno-ipa-cp --disable-tree-esra"],
);
gcc_case!(
    case_pr113359_4, "pr113359-4", Run, 2,
    variants: &["-O2 -flto -fno-strict-aliasing -fno-ipa-cp --disable-tree-esra"],
);
gcc_case!(
    case_pr113359_5, "pr113359-5", Run, 2,
    variants: &["-O2 -flto -fno-strict-aliasing -fno-ipa-cp --disable-tree-esra -fdump-ipa-icf-details"],
    scans: &[Scan(Artifact::Wpa("icf"), r#"Semantic equality hit:geta/.*getb/"#, None)],
);
gcc_case!(
    case_pr113907, "pr113907", Run, 3,
    variants: &["-O3 -flto"],
    source_flags: &[(2, "-O3 -flto -fno-strict-aliasing")],
);
gcc_case!(
    case_pr117201, "pr117201", Run, 1,
    variants: &["-O0 -flto"],
);
gcc_case!(
    case_pr123227, "pr123227", Run, 2,
    variants: &["-Os -flto -fipa-icf -fdump-ipa-icf-details"],
    scans: &[Scan(Artifact::Wpa("icf"), r#"Unified"#, Some(0)), Scan(Artifact::Wpa("icf"), r#"Equal symbols: 0"#, None)],
    min_gcc: 17,
);
gcc_case!(
    case_pr127479, "pr127479", Run, 1,
    variants: &["-O2 -flto"],
    min_gcc: 17,
);
gcc_case!(
    case_pr128825, "pr128825", Run, 2,
    variants: &["-O2 -flto"],
);
gcc_case!(
    case_pr46940, "pr46940", Run, 2,
    link_flags: "-fuse-linker-plugin",
);
gcc_case!(
    case_pr50199, "pr50199", Run, 1,
    variants: &["-O2 -flto -fno-merge-constants --param=lto-min-partition=1"],
);
gcc_case!(case_pr53214, "pr53214", Run, 1);
gcc_case!(
    case_pr55660, "pr55660", Run, 2,
    link_flags: "-funsigned-char",
);
gcc_case!(
    case_pr55703, "pr55703", Run, 1,
    variants: &["-O2 -flto -fno-tree-copy-prop -fno-tree-dce"],
);
gcc_case!(
    case_pr56168, "pr56168", Run, 2,
    variants: &["-flto -O -ffast-math -fno-builtin"],
    source_flags: &[(1, "-fno-lto")],
);
gcc_case!(case_pr59626, "pr59626", Run, 2);
gcc_case!(
    case_pr60404, "pr60404", Run, 3,
    variants: &["-O1 -flto"],
    link_flags: "-O0",
);
gcc_case!(
    case_pr60720, "pr60720", Run, 2,
    link_flags: "-w",
);
gcc_case!(case_pr60911, "pr60911", Run, 1);
gcc_case!(
    case_pr61786, "pr61786", Run, 2,
    variants: &["-flto"],
    link_flags: "-O",
);
gcc_case!(
    case_pr64684, "pr64684", Run, 3,
    variants: &["-O1 -flto"],
    source_flags: &[(1, "-Os"), (2, "-O0")],
);
gcc_case!(
    case_pr64685, "pr64685", Run, 2,
    variants: &["-flto"],
    source_flags: &[(1, "-O1")],
);
gcc_case!(case_pr70955, "pr70955", Run, 2);
gcc_case!(case_pr84212, "pr84212", Run, 2);
gcc_case!(
    case_pr85248, "pr85248", Run, 2,
    variants: &["-flto -O2"],
    source_flags: &[(1, "-fno-lto")],
);
gcc_case!(
    case_pr88297, "pr88297", Run, 2,
    variants: &["-flto -O3 -fipa-cp -fipa-cp-clone"],
);
gcc_case!(
    case_pr91299, "pr91299", Run, 2,
    variants: &["-O2 -flto"],
    source_flags: &[(1, "-fno-lto")],
    min_gcc: 16,
);
gcc_case!(case_pr91393, "pr91393", Run, 1);
gcc_case!(
    case_resolutions, "resolutions", Run, 1,
    link_flags: "-fuse-linker-plugin -O1",
);
