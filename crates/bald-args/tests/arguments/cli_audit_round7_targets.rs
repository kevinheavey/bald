//! Target-specific options from a seventh audit against GNU ld 2.44 and
//! LLD 23.

use crate::support::parsed::parsed;
use bald_args_targets::TargetOption;

/// ld.lld compares a report or policy keyword's whole name before `=`: a
/// bare `-z cet-report`, `-z zicfiss` or `-z zicfilp` is an empty value it
/// refuses, and `-z bti-reportx=warning` is an unknown keyword it only warns
/// about. Bald matched these by prefix, as GNU ld does.
#[test]
fn lld_reads_report_keywords_by_whole_name() {
    for keyword in ["cet-report", "zicfiss", "zicfilp"] {
        let Err(error) = parsed("ld.lld", &["a.o", "-z", keyword]) else { panic!("-z {keyword} parsed") };
        assert!(error.contains(&format!("unknown -z {keyword}= value: ")), "{keyword}: {error}");
    }
    for keyword in [
        "bti-reportx=warning",
        "gcs-reportx=error",
        "gcs-report-dynamicx",
        "zicfiss-reportx=error",
        "zicfilp-unlabeled-reportx",
        "zicfilp-func-sig-reportx=error",
    ] {
        if let Err(error) = parsed("ld.lld", &["a.o", "-z", keyword]) {
            panic!("{keyword}: {error}");
        }
    }
    let args = parsed("ld.lld", &["a.o", "-z", "bti-report=error"]).unwrap();
    assert_eq!(args.elf.linking.z_flags.cet.bti_report, Some(bald_args_elf::CetReport::Error));
    // GNU ld matches by prefix and refuses the misspelling.
    assert!(parsed("aarch64-linux-gnu-ld.bfd", &["a.o", "-z", "bti-reportx=warning"]).is_err());
}

/// GNU ld 2.44 has no `-z zicfilp`; it warns `-z zicfilp=unlabeled
/// ignored` on every target. Bald kept it as a RISC-V option, warning
/// `-z zicfilp ignored on Riscv64` (twice for the bare keyword).
#[test]
fn gnu_ld_ignores_zicfilp_as_an_unknown_keyword() {
    for keyword in ["zicfilp", "zicfilp=unlabeled", "zicfilp=bogus"] {
        let args = parsed("riscv64-linux-gnu-ld.bfd", &["a.o", "-z", keyword]).unwrap();
        assert!(!args.elf.linking.target_options.contains(&TargetOption::Zicfilp), "{keyword}");
    }
    let args = parsed("ld.lld", &["a.o", "-z", "zicfilp=unlabeled"]).unwrap();
    assert!(args.elf.linking.target_options.contains(&TargetOption::Zicfilp));
}

/// GNU ld's PowerPC64 `--plt-align=N` takes `strtol (N, .., 0)` in -8..=8
/// and refuses anything else; Bald accepted any value.
#[test]
fn gnu_plt_align_checks_its_value() {
    for value in ["", "0", "5", "8", "-8", "0x8", "010"] {
        let option = format!("--plt-align={value}");
        if let Err(error) = parsed("powerpc64le-linux-gnu-ld.bfd", &["a.o", &option]) {
            panic!("{option}: {error}");
        }
    }
    for value in ["9", "-9", "32", "abc", "0x"] {
        let option = format!("--plt-align={value}");
        let Err(error) = parsed("powerpc64le-linux-gnu-ld.bfd", &["a.o", &option]) else { panic!("{option} parsed") };
        assert!(error.contains(&format!("invalid --plt-align `{value}'")), "{option}: {error}");
    }
}
