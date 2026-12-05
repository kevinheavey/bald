#![cfg(kani)]

use bald_args_diagnostics::{Diagnostics, warnings_block_output};
use bald_args_elf::UndefAction;
use bald_args_parse_a::unresolved_action::apply;
use bald_args_state::{CommonState, ElfLinkState};

#[derive(Clone, Copy, Debug, PartialEq, kani::Arbitrary)]
enum Flag {
    Warn,
    Error,
    KeepOutput,
    Fatal,
    Nonfatal,
    Quiet,
}

impl Flag {
    fn spelling(self) -> &'static str {
        match self {
            Self::Warn => "--warn-unresolved-symbols",
            Self::Error => "--error-unresolved-symbols",
            Self::KeepOutput => "--noinhibit-exec",
            Self::Fatal => "--fatal-warnings",
            Self::Nonfatal => "--no-fatal-warnings",
            Self::Quiet => "-w",
        }
    }
}

#[kani::proof]
fn unresolved_severity_defaults() {
    let link = ElfLinkState::default();
    let common = CommonState::default();
    let diagnostics = Diagnostics::default();
    assert!(link.undef_action == UndefAction::Fail && !link.noinhibit_exec);
    assert!(!common.fatal_warnings && !common.no_warnings);
    assert!(!diagnostics.silenced() && !diagnostics.recovering_errors());
}

#[kani::proof]
#[kani::unwind(32)]
fn unresolved_severity_transition() {
    let (lld, warn, keep, quiet, fatal): (bool, bool, bool, bool, bool) = kani::any();
    kani::assume(lld || !quiet || keep); // GNU -w also forces output.
    let mut common = std::mem::ManuallyDrop::new(CommonState::default());
    let mut link = std::mem::ManuallyDrop::new(ElfLinkState::default());
    let diag = Diagnostics::default();
    common.lld = lld;
    common.no_warnings = quiet;
    common.fatal_warnings = fatal;
    link.noinhibit_exec = keep;
    if quiet {
        diag.silence();
    }
    if keep {
        diag.allow_recovered_errors();
    }
    link.undef_action = if keep && (lld || !warn) {
        UndefAction::ReportOnly
    } else if warn {
        UndefAction::Warn
    } else {
        UndefAction::Fail
    };

    let flag: Flag = kani::any();
    assert!(apply(&mut common, &mut link, &diag, false, flag.spelling()));
    let warn = flag == Flag::Warn || (warn && flag != Flag::Error);
    let keep = keep || flag == Flag::KeepOutput || (!lld && flag == Flag::Quiet);
    let quiet = quiet || flag == Flag::Quiet;
    let fatal = flag == Flag::Fatal || (fatal && flag != Flag::Nonfatal);
    assert_eq!((common.no_warnings, common.fatal_warnings, link.noinhibit_exec), (quiet, fatal, keep));
    assert_eq!((diag.silenced(), diag.recovering_errors()), (quiet, keep));
    assert_eq!(link.undef_action == UndefAction::ReportOnly, keep && (lld || !warn));
    assert_eq!(link.undef_action == UndefAction::Fail, !warn && !keep);

    // At the reporting site, the existing symbol policy decides whether this
    // reference is reported. Counted warnings pass through the publication gate.
    let report: bool = kani::any();
    let diagnostic = link.undef_action.diagnostic(lld);
    assert_eq!(diagnostic == UndefAction::Warn, warn || (lld && keep));
    let counted = report && !diag.silenced() && diagnostic == UndefAction::Warn;
    let rejected = (report && diagnostic == UndefAction::Fail)
        || warnings_block_output(common.fatal_warnings, u64::from(counted), !lld && link.noinhibit_exec);
    let expect_rejected =
        if lld { if warn || keep { fatal && !quiet } else { true } } else { !keep && (!warn || fatal) };
    assert_eq!(rejected, report && expect_rejected);
    kani::cover!(lld && keep && counted && rejected, "LLD forced output rejected after a fatal warning");
    kani::cover!(!lld && keep && counted && fatal && !rejected, "GNU forced output survives a fatal warning");
}
