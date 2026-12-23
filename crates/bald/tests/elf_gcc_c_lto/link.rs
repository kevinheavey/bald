use crate::support::Diagnostic;
use crate::support::{Artifact, Scan};
use std::time::Duration;

gcc_case!(
    case_fnptr_from_rec_1, "fnptr-from-rec-1", Link, 2,
    variants: &["-O3 -flto -fdump-ipa-devirt"],
    scans: &[Scan(Artifact::Wpa("devirt"), r#"num speculative call targets: 1"#, None)],
    min_gcc: 16,
);
gcc_case!(
    case_fnptr_from_rec_2, "fnptr-from-rec-2", Link, 2,
    variants: &["-O3 -flto -fdump-ipa-devirt"],
    scans: &[Scan(Artifact::Wpa("devirt"), r#"num speculative call targets: 1"#, None)],
    min_gcc: 16,
);
gcc_case!(
    case_fnptr_from_rec_3, "fnptr-from-rec-3", Link, 2,
    variants: &["-O3 -flto -fdump-ipa-devirt"],
    scans: &[Scan(Artifact::Wpa("devirt"), r#"num speculative call targets: 1"#, None)],
    min_gcc: 16,
);
gcc_case!(
    case_nullptr_1, "nullptr-1", Link, 2,
    additional_flags: "-std=c23",
    diagnostics: &[Diagnostic("nullptr-1_0.c", 8, "note:", "type 'nullptr_t' should match type 'int'"), Diagnostic("nullptr-1_1.c", 1, "warning:", "type of 'x' does not match original declaration")],
    min_gcc: 17,
);
gcc_case!(
    case_pr103171, "pr103171", Link, 2,
    variants: &["-O2 -flto -flto-partition=1to1 -fno-early-inlining -fno-ipa-sra -w"],
);
gcc_case!(
    case_pr105459, "pr105459", Link, 1,
    variants: &["-flto -O1"],
);
gcc_case!(case_pr106823, "pr106823", Link, 1);
gcc_case!(
    case_pr107936, "pr107936", Link, 2,
    additional_flags: "-Wstringop-overflow",
);
gcc_case!(
    case_pr108445, "pr108445", Link, 2,
    variants: &["-g -O2 -flto"],
);
gcc_case!(
    case_pr113197, "pr113197", Link, 2,
    variants: &["-O -flto -fpie"],
    source_flags: &[(1, "-std=gnu17")],
    link_flags: "-r -nostdlib -flinker-output=nolto-rel",
);
gcc_case!(
    case_pr115815, "pr115815", Link, 1,
    variants: &["-O2 -flto"],
    min_gcc: 15, // GCC 14.2 crashes on it.
);
gcc_case!(
    case_pr117199, "pr117199", Link, 1,
    variants: &["-O2 -flto -mtune=znver3"],
);
gcc_case!(
    case_pr117288, "pr117288", Link, 1,
    variants: &["-O0 -flto"],
);
// Keep several LTO members larger than a pipe buffer in the ordinary run.
gcc_case!(
    case_pr122515, "pr122515", ArchiveLink, 10,
    variants: &["-flto=auto -ffat-lto-objects -DBALD_ARCHIVE_ELEMENTS=262144"],
);
gcc_case!(
    #[ignore = "uses several GiB of scratch space"]
    case_pr122515_upstream_size, "pr122515", ArchiveLink, 10,
    variants: &["-flto=auto -ffat-lto-objects"],
    timeout: Duration::from_secs(900),
);
gcc_case!(
    case_pr122603, "pr122603", Link, 1,
    variants: &["-O0 -flto -flto-partition=cache --param=lto-min-partition=1"],
    min_gcc: 16,
);
gcc_case!(
    case_pr125257, "pr125257", Link, 1,
    variants: &["-O0 -flto --param=lto-min-partition=0 --param=lto-max-partition=0"],
);
gcc_case!(
    case_pr126841, "pr126841", Link, 4,
    variants: &["-O2 -flto -fPIC -shared -ffunction-sections -save-temps"],
    scans: &[Scan(Artifact::Assembly, r#"\.section[ \t]+\.text\.same_fn[, \t"]"#, None), Scan(Artifact::Assembly, r#"\.section[ \t]+\.text\.same_fn\.lto_priv\.0[, \t"]"#, None), Scan(Artifact::Assembly, r#"\.section[ \t]+\.text\.same_fn\.lto_priv\.1[, \t"]"#, None), Scan(Artifact::Assembly, r#"\.section[ \t]+\.text\.same_fn\.lto_priv\.2[, \t"]"#, None)],
    min_gcc: 17,
);
gcc_case!(
    case_pr126841_strub, "pr126841-strub", Link, 2,
    variants: &["-O2 -flto -fPIC -shared -ffunction-sections -save-temps -fstrub=all -fno-ipa-icf"],
    scans: &[Scan(Artifact::Assembly, r#"\.section[ \t]+\.text\.same_fn\.lto_priv\.0[, \t"]"#, None), Scan(Artifact::Assembly, r#"\.section[ \t]+\.text\.same_fn\.lto_priv\.1[, \t"]"#, None)],
    min_gcc: 17,
);
gcc_case!(
    case_pr128330, "pr128330", Link, 1,
    variants: &["-O2 -flto -fstack-protector -save-temps"],
    scans: &[Scan(Artifact::Assembly, r#"stack_chk_fail"#, None)],
    min_gcc: 17,
);
gcc_case!(
    case_pr128592, "pr128592", Link, 2,
    variants: &["-O2 -flto -fdump-tree-optimized"],
    source_flags: &[(1, "-fwrapv-pointer")],
    scans: &[Scan(Artifact::Ltrans("optimized"), r#"return 0;"#, Some(0))],
    min_gcc: 17,
);
gcc_case!(case_pr27898, "pr27898", Link, 2);
gcc_case!(case_pr28706, "pr28706", Link, 2);
gcc_case!(case_pr28712, "pr28712", Link, 3);
gcc_case!(case_pr34989_1, "pr34989-1", Link, 2);
gcc_case!(
    case_pr45736, "pr45736", Link, 1,
    variants: &["-flto -r -O"],
    link_flags: "-flinker-output=nolto-rel",
);
gcc_case!(
    case_pr47259, "pr47259", Link, 2,
    variants: &["-O2 -flto -w"],
    source_flags: &[(1, "-fno-lto")],
);
gcc_case!(
    case_pr47924, "pr47924", Link, 1,
    variants: &["-O2 -flto"],
);
gcc_case!(
    case_pr48622, "pr48622", Link, 2,
    variants: &["-O -flto -finline-small-functions -fno-early-inlining"],
    source_flags: &[(1, "-fno-lto")],
);
gcc_case!(
    case_pr51572_1, "pr51572-1", Link, 1,
    variants: &["-flto -g"],
);
gcc_case!(
    case_pr52097, "pr52097", Link, 1,
    variants: &["-O -flto -fexceptions -fnon-call-exceptions -fno-allow-store-data-races"],
);
gcc_case!(
    case_pr52634, "pr52634", Link, 2,
    variants: &["-flto -r -flto-partition=1to1"],
    link_flags: "-flinker-output=nolto-rel",
);
gcc_case!(
    case_pr53470, "pr53470", Link, 1,
    variants: &["-flto", "-flto -g"],
);
gcc_case!(
    case_pr54702, "pr54702", Link, 2,
    variants: &["-O2 -flto -w"],
    source_flags: &[(1, "-std=gnu17 -fpermissive")],
    link_flags: "-r -nostdlib -flinker-output=nolto-rel",
);
gcc_case!(
    case_pr54709, "pr54709", Link, 2,
    variants: &["-fPIC -fvisibility=hidden -flto"],
    link_flags: "-shared",
);
gcc_case!(
    case_pr55525, "pr55525", Link, 2,
    variants: &["-fpermissive -fcommon -flto -w"],
);
gcc_case!(
    case_pr56297, "pr56297", Link, 2,
    variants: &["-flto -fno-common"],
);
gcc_case!(
    case_pr59323, "pr59323", Link, 1,
    variants: &["-O2 -g -flto"],
    link_flags: "-r -nostdlib -flinker-output=nolto-rel",
);
gcc_case!(
    case_pr59323_2, "pr59323-2", Link, 1,
    variants: &["-O2 -g -flto"],
    link_flags: "-r -nostdlib -flinker-output=nolto-rel",
);
gcc_case!(case_pr60449, "pr60449", Link, 2);
gcc_case!(
    case_pr60461, "pr60461", Link, 1,
    variants: &["-Os -flto"],
);
gcc_case!(
    case_pr60779, "pr60779", Link, 2,
    variants: &["-O -flto -fdump-tree-optimized"],
    source_flags: &[(1, "-fcx-limited-range")],
    scans: &[Scan(Artifact::Ltrans("optimized"), r#"divdc3"#, Some(1))],
    min_gcc: 16,
);
gcc_case!(
    case_pr60820, "pr60820", Link, 2,
    variants: &["-flto -r -nostdlib -O2"],
    link_flags: "-flinker-output=nolto-rel",
);
gcc_case!(
    case_pr61278, "pr61278", Link, 2,
    variants: &["-flto -O0"],
    link_flags: "-flto -O1",
);
gcc_case!(
    case_pr61526, "pr61526", Link, 2,
    variants: &["-fPIC -flto -flto-partition=1to1"],
    link_flags: "-shared",
);
gcc_case!(
    case_pr61886, "pr61886", Link, 1,
    variants: &["-flto -O2 -Werror"],
);
gcc_case!(
    case_pr64415, "pr64415", Link, 2,
    variants: &["-O -flto -fpic"],
    source_flags: &[(1, "-g")],
    link_flags: "-shared",
);
gcc_case!(
    case_pr65130, "pr65130", Link, 2,
    variants: &["-flto -O1 -fdevirtualize"],
    source_flags: &[(1, "-O2 -fdevirtualize")],
);
gcc_case!(
    case_pr67452, "pr67452", Link, 1,
    variants: &["-O2 -flto -fopenmp-simd"],
);
gcc_case!(
    case_pr69188, "pr69188", Link, 2,
    variants: &["-flto -O0 -fprofile-generate"],
    source_flags: &[(1, "-flto -O1 -fprofile-generate")],
);
gcc_case!(
    case_pr69866, "pr69866", Link, 2,
    source_flags: &[(1, "-fno-lto")],
);
gcc_case!(case_pr80778, "pr80778", Link, 1);
gcc_case!(
    case_pr80922_1, "pr80922-1", Link, 2,
    additional_flags: "-O2 -Wfree-nonheap-object",
    diagnostics: &[Diagnostic("pr80922-1_0.c", 8, "warning:", "-Wfree-nonheap-object"), Diagnostic("pr80922-1_0.c", 13, "warning:", "-Wfree-nonheap-object"), Diagnostic("pr80922-1_0.c", 28, "warning:", "-Wfree-nonheap-object")],
    min_gcc: 17,
);
gcc_case!(
    case_pr80922_2, "pr80922-2", IncrementalLink, 3,
    additional_flags: "-O2 -Wfree-nonheap-object",
    diagnostics: &[Diagnostic("pr80922-2_0.c", 10, "warning:", "-Wfree-nonheap-object"), Diagnostic("pr80922-2_0.c", 15, "warning:", "-Wfree-nonheap-object"), Diagnostic("pr80922-2_1.c", 5, "warning:", "-Wfree-nonheap-object"), Diagnostic("pr80922-2_1.c", 10, "warning:", "-Wfree-nonheap-object")],
    min_gcc: 17,
);
gcc_case!(
    case_pr81406, "pr81406", Link, 1,
    variants: &["-O2 -g -flto"],
    link_flags: "-g -r -nostdlib -flinker-output=nolto-rel",
);
gcc_case!(case_pr81440, "pr81440", Link, 2);
gcc_case!(
    case_pr83388, "pr83388", Link, 1,
    variants: &["-O2 -flto -fsanitize=null", "-O0 -flto -fsanitize=null"],
    link_flags: "-fno-sanitize=null -r -nostdlib -flinker-output=nolto-rel",
);
gcc_case!(case_pr83954, "pr83954", Link, 2);
gcc_case!(
    case_pr85870, "pr85870", Link, 2,
    variants: &["-flto -O2"],
    link_flags: "-r -nostdlib -flinker-output=nolto-rel",
);
gcc_case!(
    case_pr88077, "pr88077", Link, 2,
    source_flags: &[(1, "-fcommon")],
);
gcc_case!(
    case_pr93015, "pr93015", Link, 1,
    variants: &["-O0 -fipa-vrp -flto"],
);
gcc_case!(
    case_pr93384, "pr93384", Link, 2,
    variants: &["-O2 -flto -ffat-lto-objects -fpic -fno-semantic-interposition"],
    link_flags: "-shared -flto-partition=none",
);
gcc_case!(
    case_pr94157, "pr94157", Link, 1,
    variants: &["-O0 -fipa-vrp -flto -Wa,--noexecstack -Wa,--noexecstack -Wa,--execstack -Wa,--execstack -Wa,--execstack -Wa,--execstack -Wa,--execstack -Wa,--execstack -Wa,--execstack -Wa,--execstack -Wa,--execstack -Wa,--execstack -Wa,--execstack -Wa,--execstack -Wa,--execstack -Wa,--execstack"],
);
gcc_case!(case_pr94271, "pr94271", Link, 2);
gcc_case!(case_pr94822, "pr94822", Link, 2);
gcc_case!(
    case_pr96291, "pr96291", Link, 3,
    source_flags: &[(2, "-O0")],
);
gcc_case!(
    case_pr99849, "pr99849", Link, 1,
    variants: &["-std=gnu17 -flto -flto-partition=1to1 -O2 -Wno-incompatible-pointer-types -Wno-discarded-qualifiers -fPIC"],
    link_flags: "-shared",
);
gcc_case!(
    case_save_temps, "save-temps", Link, 1,
    variants: &["-O -flto -save-temps"],
);
gcc_case!(
    case_semantic_interposition_1, "semantic-interposition-1", Link, 2,
    variants: &["-O2 -flto -fpic -fdump-ipa-inline-details --shared"],
    source_flags: &[(1, "-O2 -flto -fpic -fno-semantic-interposition")],
    link_flags: "-shared",
    scans: &[Scan(Artifact::Wpa("inline"), r#"Inlined 1 calls"#, None)],
);
gcc_case!(
    case_simd_function, "simd-function", Link, 1,
    variants: &["-fopenmp-simd -O3 -ffast-math -mavx2 -flto -flto-partition=max"],
    probe: Some(("-mavx2 -mavx512f", r#"void f(void) { __asm__("vpand %ymm0,%ymm0,%ymm0; vpandd %zmm0,%zmm0,%zmm0"); }"#)),
);
gcc_case!(
    case_strict_cu_base, "strict-cu-base", Link, 1,
    variants: &["-O2 -flto -flto-partition=one -gdwarf-2 -gstrict-dwarf -dA -save-temps -r -nostdlib"],
    link_flags: "-flinker-output=nolto-rel",
    scans: &[Scan(Artifact::Assembly, r#"DW_AT_comp_dir[^\n]*\n[^\n]*DW_AT_stmt_list"#, None)],
);
gcc_case!(
    case_tag_1, "tag-1", Link, 2,
    variants: &["-Wodr -flto"],
    diagnostics: &[Diagnostic("tag-1_1.c", 3, "warning:", "type of 'a' does not match original declaration")],
);
gcc_case!(
    case_toplevel_extended_asm_1, "toplevel-extended-asm-1", Link, 2,
    variants: &["-O2 -flto -flto-partition=1to1 -no-pie -fno-pie"],
    min_gcc: 16,
);
gcc_case!(
    case_toplevel_extended_asm_2, "toplevel-extended-asm-2", Link, 2,
    variants: &["-O2 -flto -flto-partition=1to1", "-O2 -flto -flto-partition=max", "-O2 -flto -flto-partition=cache"],
    min_gcc: 16,
);
gcc_case!(
    case_toplevel_extended_asm_3, "toplevel-extended-asm-3", Link, 2,
    variants: &["-O2 -flto -flto-partition=1to1"],
    min_gcc: 16,
);
gcc_case!(
    case_toplevel_simple_asm_1, "toplevel-simple-asm-1", Link, 2,
    variants: &["-O2 -flto -flto-toplevel-asm-heuristics -flto-partition=1to1 -no-pie", "-O2 -flto -flto-toplevel-asm-heuristics -flto-partition=max -no-pie", "-O2 -flto -flto-toplevel-asm-heuristics -flto-partition=cache -no-pie"],
    min_gcc: 16,
);
gcc_case!(
    case_toplevel_simple_asm_2, "toplevel-simple-asm-2", Link, 2,
    variants: &["-O2 -flto -flto-toplevel-asm-heuristics -flto-partition=1to1", "-O2 -flto -flto-toplevel-asm-heuristics -flto-partition=max", "-O2 -flto -flto-toplevel-asm-heuristics -flto-partition=cache"],
    min_gcc: 16,
);
gcc_case!(
    case_trans_mem_3, "trans-mem-3", Link, 2,
    variants: &["-flto"],
    source_flags: &[(1, "-fgnu-tm")],
);
