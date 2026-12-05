#![cfg(kani)]

use bald_args_elf::Unresolved;
use bald_args_state::ElfLinkState;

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

#[kani::proof]
fn unresolved_policy_step() {
    let mut state = ElfLinkState::default();
    state.unresolved = if kani::any() { Unresolved::Default } else { mode(kani::any(), kani::any()) };
    state.z.no_undefined = kani::any();
    state.allow_shlib_undefined = kani::any();
    state.report_shlib_undefined = kani::any();
    let (objects, libraries) = kani::any();
    kani::assume(represents(&state, objects, libraries));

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
