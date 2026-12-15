//! ld.lld 23 takes `-z keep-data-section-prefix` and its negation without a
//! warning, so `--fatal-warnings` links with them must not fail.

use bald_args::parse_with_diagnostics_and_program;
use bald_args_diagnostics::Diagnostics;
use std::ffi::OsStr;

#[test]
fn lld_takes_data_section_prefix_keywords_silently() {
    for keyword in ["keep-data-section-prefix", "nokeep-data-section-prefix"] {
        let diagnostics = Diagnostics::default();
        let argv = ["a.o", "-z", keyword];
        let parsed = bald_test_support_par::par(|par| {
            parse_with_diagnostics_and_program(par, &diagnostics, argv.iter().copied(), Some(OsStr::new("ld.lld")))
        });
        assert!(parsed.is_ok(), "-z {keyword}");
        assert_eq!(diagnostics.take_retained_warnings(), Vec::<String>::new(), "-z {keyword}");
    }
}
