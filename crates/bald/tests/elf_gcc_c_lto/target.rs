#[cfg(target_arch = "powerpc64")]
use crate::support::{Artifact, Scan};

#[cfg(target_arch = "powerpc64")]
const POWER10_PROBE: (&str, &str) =
    ("-mcpu=power10", r#"long f(void) { long x; __asm__("pli %0,74565" : "=r"(x)); return x; }"#);

#[cfg(target_arch = "powerpc64")]
gcc_case!(
    case_pr102059_1, "pr102059-1", Link, 3,
    variants: &["-O2 -mdejagnu-cpu=power8 -flto -Wno-attributes -mno-power8-fusion"],
    probe: Some(POWER10_PROBE),
);
#[cfg(target_arch = "powerpc64")]
gcc_case!(
    case_pr102059_2, "pr102059-2", Link, 3,
    variants: &["-O2 -mdejagnu-cpu=power8 -mno-power8-fusion -flto -fdump-ipa-inline"],
    scans: &[Scan(Artifact::Wpa("inline"), r#"target specific option mismatch"#, Some(0))],
    probe: Some(POWER10_PROBE),
);
#[cfg(target_arch = "loongarch64")]
gcc_case!(
    case_pr113233, "pr113233", Link, 1,
    variants: &["-mlsx"],
    suppress_link_flags: "-mlsx",
    probe: Some(("-mlsx", "#include <lsxintrin.h>\n__m128i f(__m128i x) { return __lsx_vand_v(x, x); }")),
);
