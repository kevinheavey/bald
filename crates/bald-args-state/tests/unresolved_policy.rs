#![cfg(kani)]

use bald_args_elf::{OutputKind, Unresolved};
use bald_args_state::{CommonState, ElfLinkState};

#[derive(Clone, Copy, Debug, PartialEq, Eq, kani::Arbitrary)]
enum Policy {
    Default,
    Ignore,
    Report,
}

#[derive(Clone, Copy, kani::Arbitrary)]
enum OptionEffect {
    Both { objects: bool, libraries: bool },
    Objects(bool),
    Libraries(bool),
}

fn policy(report: bool) -> Policy {
    if report { Policy::Report } else { Policy::Ignore }
}

// Independent semantics: the last option addressing a source of undefined
// references replaces its policy. The other source retains its own history.
fn expected(effect: OptionEffect, objects: Policy, libraries: Policy) -> (Policy, Policy) {
    match effect {
        OptionEffect::Both { objects, libraries } => (policy(objects), policy(libraries)),
        OptionEffect::Objects(report) => (policy(report), libraries),
        OptionEffect::Libraries(report) => (objects, policy(report)),
    }
}

fn mode(objects: bool, libraries: bool) -> Unresolved {
    match (objects, libraries) {
        (true, true) => Unresolved::ReportAll,
        (false, true) => Unresolved::IgnoreInObjectFiles,
        (true, false) => Unresolved::IgnoreInSharedLibs,
        (false, false) => Unresolved::IgnoreAll,
    }
}

// Relation between the abstract pair and all its concrete encodings.
// Explicit Report and the output-kind-dependent Default must stay distinct.
fn represents(state: &ElfLinkState, objects: Policy, libraries: Policy) -> bool {
    let object_matches = match state.unresolved {
        Unresolved::Default => objects == if state.z.no_undefined { Policy::Report } else { Policy::Default },
        Unresolved::IgnoreAll | Unresolved::IgnoreInObjectFiles => objects == Policy::Ignore && !state.z.no_undefined,
        Unresolved::ReportAll | Unresolved::IgnoreInSharedLibs => objects == Policy::Report,
    };
    let library_matches = match libraries {
        Policy::Default => !state.allow_shlib_undefined && !state.report_shlib_undefined,
        Policy::Ignore => state.allow_shlib_undefined && !state.report_shlib_undefined,
        Policy::Report => !state.allow_shlib_undefined && state.report_shlib_undefined,
    };
    let mode_matches = match state.unresolved {
        Unresolved::Default => true,
        Unresolved::IgnoreAll | Unresolved::IgnoreInSharedLibs => libraries == Policy::Ignore,
        Unresolved::ReportAll | Unresolved::IgnoreInObjectFiles => libraries != Policy::Ignore,
    };
    object_matches && library_matches && mode_matches
}

#[kani::proof]
fn unresolved_policy_base() {
    assert!(represents(&ElfLinkState::default(), Policy::Default, Policy::Default));
}

fn arbitrary_prefix() -> (ElfLinkState, Policy, Policy) {
    let mut state = ElfLinkState::default();
    state.unresolved = if kani::any() { Unresolved::Default } else { mode(kani::any(), kani::any()) };
    state.z.no_undefined = kani::any();
    state.allow_shlib_undefined = kani::any();
    state.report_shlib_undefined = kani::any();
    let (objects, libraries) = kani::any();
    kani::assume(represents(&state, objects, libraries));

    (state, objects, libraries)
}

#[kani::proof]
fn unresolved_policy_step() {
    let (mut state, objects, libraries) = arbitrary_prefix();
    let effect = kani::any();
    match effect {
        OptionEffect::Both { objects, libraries } => state.set_unresolved(mode(objects, libraries)),
        OptionEffect::Objects(true) => state.set_no_undefined(),
        OptionEffect::Objects(false) => state.set_undefs(),
        OptionEffect::Libraries(report) => state.set_allow_shlib_undefined(!report),
    }
    let (objects, libraries) = expected(effect, objects, libraries);
    assert!(represents(&state, objects, libraries));
}

impl Policy {
    fn reports(self, shared_seen: bool) -> bool {
        match self {
            Self::Default => !shared_seen,
            Self::Report => true,
            Self::Ignore => false,
        }
    }
}

#[kani::proof]
fn gnu_unresolved_after_output_mode_changes() {
    let (mut state, objects, libraries) = arbitrary_prefix();
    let mut common = CommonState::default();
    common.shared = kani::any();
    common.shared_seen = common.shared || kani::any();
    let kind = if common.shared {
        OutputKind::Shared
    } else if kani::any() {
        OutputKind::Pie
    } else {
        OutputKind::Executable
    };
    state.keep_shared_unresolved(&common);

    // Interpret the policy for an ordinary, strong reference from a regular object.
    let report_object = match state.unresolved {
        Unresolved::Default => !common.shared || state.z.no_undefined,
        Unresolved::IgnoreAll | Unresolved::IgnoreInObjectFiles => false,
        Unresolved::ReportAll | Unresolved::IgnoreInSharedLibs => true,
    };
    assert_eq!(report_object, objects.reports(common.shared_seen));
    let report_library =
        state.unresolved.checks_shlib_undefined(kind, state.allow_shlib_undefined, state.report_shlib_undefined);
    assert_eq!(report_library, libraries.reports(common.shared_seen));
    kani::cover!(
        common.shared_seen && !common.shared && objects == Policy::Report && libraries == Policy::Default,
        "executable after shared with object-only reporting"
    );
}

// Finalize any reachable policy prefix against any accepted mode, including a
// partial link, where a reference is carried into the output for the next link.
#[kani::proof]
fn elf_unresolved_for_resolved_mode() {
    let (mut state, objects, libraries) = arbitrary_prefix();
    let mut common = CommonState::default();
    common.lld = kani::any();
    common.shared = kani::any();
    common.shared_seen = common.shared || (!common.lld && kani::any());
    let pie = kani::any();
    common.relocatable = kani::any();
    let Ok(kind) = OutputKind::resolve_for_driver(common.shared, pie, common.relocatable, common.lld) else { return };
    kani::assume(!common.shared || !pie); // A GNU prefix selects just one kind.
    state.keep_shared_unresolved(&common);
    let ignore_by_default = if common.lld { common.shared } else { common.shared_seen };
    assert_eq!(
        state.unresolved.checks_object_undefined(kind, state.z.no_undefined),
        !common.relocatable && objects.reports(ignore_by_default)
    );
    assert_eq!(
        state.unresolved.checks_shlib_undefined(kind, state.allow_shlib_undefined, state.report_shlib_undefined),
        !common.relocatable && libraries.reports(ignore_by_default)
    );
}
