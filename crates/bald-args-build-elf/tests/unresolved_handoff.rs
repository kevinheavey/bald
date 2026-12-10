#![cfg(kani)]

use bald_args_build_elf::{ElfBuildStates, build_elf_args};
use bald_args_elf::OutputKind;
use bald_args_state::ElfLinkState;
use bald_args_unresolved::{Preference, UnresolvedPolicy};

fn must_report(preference: Preference, inherited: bool) -> bool {
    match preference {
        Preference::Report => true,
        Preference::Ignore => false,
        Preference::Inherit => inherited,
    }
}

#[kani::proof]
#[kani::unwind(10)]
fn output_mode_and_explicit_undefined_rules_reach_the_elf_backend() {
    let lld: bool = kani::any();
    let output: OutputKind = kani::any();
    let left_shared = !lld && !output.is_shared() && kani::any();
    let policy: UnresolvedPolicy = kani::any();
    let inherited = !output.is_shared() && !left_shared;
    let objects = !output.is_relocatable() && must_report(policy.objects(), inherited);
    let libraries = !output.is_relocatable() && must_report(policy.libraries(), inherited);
    let mut link = ElfLinkState::default();
    link.z.unresolved = policy;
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
    let args = build_elf_args(states, (output, left_shared), None, 0, (false, false), false, false).unwrap();
    assert_eq!(args.output_kind, output);
    assert_eq!(args.linking.unresolved.checks_object_undefined(args.output_kind, args.linking.no_undefined), objects);
    assert_eq!(args.checks_shlib_undefined(), libraries);
    kani::cover!(left_shared && objects && !libraries);
    kani::cover!(output.is_shared() && !objects && libraries);
    kani::cover!(output.is_relocatable() && policy.objects() == Preference::Report && !objects);
}
