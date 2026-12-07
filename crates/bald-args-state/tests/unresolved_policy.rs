#![cfg(kani)]

use bald_args_elf::{OutputKind, Unresolved};
use bald_args_unresolved::{Preference, UnresolvedPolicy};

#[derive(Clone, Copy, kani::Arbitrary)]
enum OptionEffect {
    Both(u8),
    Defs,
    Undefs,
    Library(bool),
}

#[kani::proof]
fn unresolved_policy_base() {
    let state = UnresolvedPolicy::default();
    assert_eq!(state.objects(), Preference::Inherit);
    assert_eq!(state.libraries(), Preference::Inherit);
    let out = state.resolve(false);
    assert_eq!(out.mode(), Unresolved::Default);
    assert!(!out.no_undefined());
}

#[kani::proof]
fn unresolved_policy_step() {
    let mut state: UnresolvedPolicy = kani::any();
    let before = state.resolve(false);
    let object = state.objects();
    let library = state.libraries();
    let (object, library, defs, mode) = match kani::any() {
        OptionEffect::Both(value) => {
            let mode = match value {
                0 => Unresolved::Default,
                1 => Unresolved::IgnoreAll,
                2 => Unresolved::IgnoreInObjectFiles,
                3 => Unresolved::IgnoreInSharedLibs,
                _ => Unresolved::ReportAll,
            };
            state.set_mode(mode);
            let object = match mode {
                Unresolved::IgnoreAll | Unresolved::IgnoreInObjectFiles => Preference::Ignore,
                Unresolved::ReportAll | Unresolved::IgnoreInSharedLibs => Preference::Report,
                Unresolved::Default if before.no_undefined() => Preference::Report,
                Unresolved::Default => Preference::Inherit,
            };
            let library = match mode {
                Unresolved::IgnoreAll | Unresolved::IgnoreInSharedLibs => Preference::Ignore,
                _ => Preference::Report,
            };
            (object, library, before.no_undefined() && object != Preference::Ignore, mode)
        }
        OptionEffect::Defs => {
            state.set_defs();
            let mode = match before.mode() {
                Unresolved::IgnoreAll => Unresolved::IgnoreInSharedLibs,
                Unresolved::IgnoreInObjectFiles => Unresolved::ReportAll,
                mode => mode,
            };
            (Preference::Report, library, true, mode)
        }
        OptionEffect::Undefs => {
            state.set_undefs();
            let mode =
                if library == Preference::Ignore { Unresolved::IgnoreAll } else { Unresolved::IgnoreInObjectFiles };
            (Preference::Ignore, library, false, mode)
        }
        OptionEffect::Library(allow) => {
            state.set_allow_shlib_undefined(allow);
            let mode = match before.mode() {
                Unresolved::Default => Unresolved::Default,
                Unresolved::IgnoreAll | Unresolved::IgnoreInObjectFiles if allow => Unresolved::IgnoreAll,
                Unresolved::IgnoreAll | Unresolved::IgnoreInObjectFiles => Unresolved::IgnoreInObjectFiles,
                _ if allow => Unresolved::IgnoreInSharedLibs,
                _ => Unresolved::ReportAll,
            };
            (object, if allow { Preference::Ignore } else { Preference::Report }, before.no_undefined(), mode)
        }
    };
    assert_eq!(state.objects(), object);
    assert_eq!(state.libraries(), library);
    let out = state.resolve(false);
    assert_eq!(out.no_undefined(), defs);
    assert_eq!(out.mode(), mode);
    assert_eq!(out.libraries(), library);
}

fn reports(preference: Preference, shared_default: bool) -> bool {
    match preference {
        Preference::Report => true,
        Preference::Ignore => false,
        Preference::Inherit => !shared_default,
    }
}

fn check_final(state: UnresolvedPolicy, kind: OutputKind, left_shared_mode: bool) {
    let resolved = state.resolve(left_shared_mode);
    let shared_default = left_shared_mode || kind.is_shared();
    assert_eq!(
        resolved.mode().checks_object_undefined(kind, resolved.no_undefined()),
        !kind.is_relocatable() && reports(state.objects(), shared_default)
    );
    assert_eq!(
        resolved.mode().checks_shlib_undefined(
            kind,
            resolved.libraries() == Preference::Ignore,
            resolved.libraries() == Preference::Report
        ),
        !kind.is_relocatable() && reports(state.libraries(), shared_default)
    );
}

#[kani::proof]
fn gnu_unresolved_after_output_mode_changes() {
    let state: UnresolvedPolicy = kani::any();
    let kind = if kani::any() { OutputKind::Executable } else { OutputKind::Pie };
    check_final(state, kind, true);
    kani::cover!(
        state.objects() == Preference::Report && state.libraries() == Preference::Inherit,
        "executable after shared with object-only reporting"
    );
}

#[kani::proof]
fn elf_unresolved_for_resolved_mode() {
    let kind = match kani::any::<u8>() {
        0 => OutputKind::Executable,
        1 => OutputKind::Pie,
        2 => OutputKind::Shared,
        _ => OutputKind::Relocatable,
    };
    check_final(kani::any(), kind, !kind.is_shared() && kani::any());
}
