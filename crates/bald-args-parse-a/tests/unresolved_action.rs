#![cfg(kani)]

use bald_args_diagnostics::{Diagnostics, warnings_block_output};
use bald_args_elf::UndefAction;
use bald_args_parse_a::unresolved_action::apply;
use bald_args_state::{CommonState, ElfLinkState};
use bald_args_unresolved::Severity;

#[derive(Clone, Copy, Debug, PartialEq, kani::Arbitrary)]
enum Flag {
    Warn,
    Error,
    KeepOutput,
    KeepAlias,
    Fatal,
    Nonfatal,
    Quiet,
    QuietLong,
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
            Self::QuietLong => "--no-warnings",
            Self::KeepAlias => "--noinhibit_exec",
        }
    }
}

#[kani::proof]
fn unresolved_severity_defaults() {
    let link = ElfLinkState::default();
    let common = CommonState::default();
    let diagnostics = Diagnostics::default();
    let policy = link.unresolved_diagnostics;
    assert!(policy.severity == Severity::Error && !policy.retains_output());
    assert_eq!(policy.action(kani::any()), UndefAction::Fail);
    assert!(!common.args.fatal_warnings && !common.args.no_warnings);
    assert!(!diagnostics.silenced() && !diagnostics.recovering_errors());
}

#[kani::proof]
#[kani::unwind(32)]
fn unresolved_severity_transition() {
    let (lld, fatal): (bool, bool) = kani::any();
    let mut common = std::mem::ManuallyDrop::new(CommonState::default());
    let mut link = std::mem::ManuallyDrop::new(ElfLinkState::default());
    let diag = Diagnostics::default();
    link.unresolved_diagnostics = kani::any();
    let before = link.unresolved_diagnostics;
    let warn = before.severity == Severity::Warning;
    let keep = before.retains_output();
    let quiet = kani::any::<bool>() && (lld || keep); // GNU -w also forces output.
    common.mode = bald_args_output_mode::OutputMode::new(lld);
    common.args.no_warnings = quiet;
    common.args.fatal_warnings = fatal;
    if quiet {
        diag.silence();
    }
    if keep {
        diag.allow_recovered_errors();
    }
    let flag: Flag = kani::any();
    let accepted = flag != Flag::KeepAlias || !lld;
    assert_eq!(apply(&mut common, &mut link, &diag, false, flag.spelling()), accepted);
    let suppress = matches!(flag, Flag::Quiet | Flag::QuietLong);
    let warn = flag == Flag::Warn || (warn && flag != Flag::Error);
    let keep = keep || flag == Flag::KeepOutput || (flag == Flag::KeepAlias && accepted) || (!lld && suppress);
    let quiet = quiet || suppress;
    let fatal = flag == Flag::Fatal || (fatal && flag != Flag::Nonfatal && (lld || !suppress));
    let policy = link.unresolved_diagnostics;
    assert_eq!(policy.severity == Severity::Warning, warn);
    assert_eq!((common.args.no_warnings, common.args.fatal_warnings, policy.retains_output()), (quiet, fatal, keep));
    assert_eq!((diag.silenced(), diag.recovering_errors()), (quiet, keep));
    assert_eq!(policy.action(lld) == UndefAction::ReportOnly, keep && (lld || !warn));
    assert_eq!(policy.action(lld) == UndefAction::Fail, !warn && !keep);

    // At the reporting site, the existing symbol policy decides whether this
    // reference is reported. Counted warnings pass through the publication gate.
    let report: bool = kani::any();
    let diagnostic = policy.action(lld).diagnostic(lld);
    assert_eq!(diagnostic == UndefAction::Warn, warn || (lld && keep));
    let counted = report && !diag.silenced() && diagnostic == UndefAction::Warn;
    let rejected = (report && diagnostic == UndefAction::Fail)
        || warnings_block_output(common.args.fatal_warnings, u64::from(counted), !lld && policy.retains_output());
    let expect_rejected =
        if lld { if warn || keep { fatal && !quiet } else { true } } else { !keep && (!warn || fatal) };
    assert_eq!(rejected, report && expect_rejected);
    kani::cover!(flag == Flag::KeepAlias && lld && !keep, "LLD rejects the GNU retention alias");
    kani::cover!(lld && keep && counted && rejected, "LLD forced output rejected after a fatal warning");
    kani::cover!(!lld && keep && counted && fatal && !rejected, "GNU forced output survives a fatal warning");
}
