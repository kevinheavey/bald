//! Command lines from a sixth audit against LLD 23 that Bald reads
//! differently. These are regression tests for open bugs: each fails until
//! its bug is fixed.

use bald_args::parse_with_diagnostics_and_program;
use bald_args_diagnostics::Diagnostics;
use bald_args_types::Args;
use std::ffi::OsStr;
use std::ops::ControlFlow;

fn parsed<'a>(program: &str, argv: &[&'a str]) -> Args<'a> {
    let diagnostics = Diagnostics::default();
    match bald_test_support_par::par(|par| {
        parse_with_diagnostics_and_program(par, &diagnostics, argv.iter().copied(), Some(OsStr::new(program)))
    }) {
        Ok(ControlFlow::Continue(args)) => args,
        Ok(ControlFlow::Break(text)) => panic!("{program} {argv:?}: unexpected print: {text}"),
        Err(error) => panic!("{program} {argv:?}: {error:#}"),
    }
}

/// An explicit `-platform_version` supersedes the legacy
/// `-<platform>_version_min` and `-sdk_version` wherever they appear, as in
/// ld64.lld (sdk 13.0, minos 12.0 for all of these). A legacy minimum after
/// `-platform_version` replaced both its minimum and its SDK, and let a
/// later `-sdk_version` through.
#[test]
fn ld64_legacy_version_min_after_platform_version_changes_nothing() {
    let base = ["-arch", "arm64", "-platform_version", "macos", "12.0", "13.0"];
    for extra in [
        &["-macos_version_min", "11.0"][..],
        &["-macos_version_min", "11.0", "-sdk_version", "15.0"],
        &["-macos_version_min", "14.0"],
    ] {
        let argv: Vec<&str> = base.iter().chain(extra).chain(&["m.o"]).copied().collect();
        assert_eq!(parsed("ld64.lld", &argv).macho.platform_version, (1, 12 << 16, 13 << 16), "{extra:?}");
    }
}
