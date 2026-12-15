#![cfg(kani)]

pub mod backtrace;

use bald_args_build_elf::{ElfBuildStates, build_elf_args};
use bald_args_elf::OutputKind;
use bald_args_state::ElfLinkState;
use bald_args_values::handle_z_with_warning;

#[derive(Clone, Copy, kani::Arbitrary)]
enum Switch {
    Exec,
    NoExec,
    OmitHeader,
    IfNeeded,
    Size,
}

#[kani::proof]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, backtrace::unexpected_trace)]
#[kani::unwind(24)]
fn stack_switches_preserve_precedence_through_the_elf_handoff() {
    let mut link = ElfLinkState::default();
    assert_eq!(link.z.execstack, None);
    assert!(!link.z.flags.execstack_if_needed && !link.z.flags.nognustack);
    assert_eq!(link.z.flags.stack_size, None);

    let prior: Option<bool> = kani::any();
    let omitted: bool = kani::any();
    let conditional: bool = kani::any();
    let size: Option<u64> = kani::any();
    link.z.execstack = prior;
    link.z.flags.nognustack = omitted;
    link.z.flags.execstack_if_needed = conditional;
    link.z.flags.stack_size = size;
    let lld: bool = kani::any();
    let switch: Switch = kani::any();

    // Literal calls let Kani specialize the production keyword parser on each branch.
    let mut warning = false;
    let mut apply = |kw| handle_z_with_warning(kw, &mut link.z, lld, |_| warning = true).unwrap();
    match switch {
        Switch::Exec => apply("execstack"),
        Switch::NoExec => apply("noexecstack"),
        Switch::OmitHeader => apply("nognustack"),
        Switch::IfNeeded => apply("execstack-if-needed"),
        Switch::Size => apply("stack-size=4096"),
    }

    let explicit = match switch {
        Switch::Exec => Some(true),
        Switch::NoExec => Some(false),
        _ => prior,
    };
    let omit = matches!(switch, Switch::OmitHeader) || (omitted && !matches!(switch, Switch::Exec | Switch::NoExec));
    let if_needed = conditional || matches!(switch, Switch::IfNeeded);
    let stack_size = if matches!(switch, Switch::Size) { Some(4096) } else { size };
    assert!(!warning);
    assert_eq!(link.z.execstack, explicit);
    assert_eq!(link.z.flags.nognustack, omit);
    assert_eq!(link.z.flags.execstack_if_needed, if_needed);
    assert_eq!(link.z.flags.stack_size, stack_size);

    let states = ElfBuildStates {
        lld,
        elf_link: link,
        build_id: None,
        elf_layout: Default::default(),
        elf_dynamic: Default::default(),
        diagnostics: Default::default(),
        script: Default::default(),
        optimization: Default::default(),
    };
    let args = build_elf_args(states, (OutputKind::Executable, false), None, 0, (false, false), false, false).unwrap();
    let decision = match (explicit, if_needed) {
        (Some(false), true) => None,
        _ => explicit,
    };
    assert_eq!(args.layout.execstack, decision);
    assert_eq!(args.linking.z_flags.nognustack, omit);
    assert_eq!(args.linking.z_flags.execstack_if_needed, if_needed);
    assert_eq!(args.linking.z_flags.stack_size, stack_size);
    kani::cover!(
        explicit == Some(false) && decision.is_none(),
        "conditional stack defers a forced non-executable stack"
    );
    kani::cover!(if_needed && decision == Some(true) && !omit, "explicit executable stack still wins");
    kani::cover!(omit && decision == Some(true), "omission can suppress an earlier executable header");
}
