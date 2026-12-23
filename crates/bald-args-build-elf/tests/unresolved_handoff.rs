//! The undefined-reference options reach the ELF backend with every output
//! kind. The rules themselves are proved in verification/aeneas/UnresolvedPolicy.lean.
use bald_args_build_elf::{ElfBuildStates, build_elf_args};
use bald_args_elf::{OutputKind, Unresolved};
use bald_args_state::ElfLinkState;
use bald_args_unresolved::{Preference, UnresolvedPolicy};

fn reports(preference: Preference, inherited: bool) -> bool {
    match preference {
        Preference::Report => true,
        Preference::Ignore => false,
        Preference::Inherit => inherited,
    }
}

/// Every state that the options can leave.
fn policies() -> Vec<UnresolvedPolicy> {
    let objects: [fn(&mut UnresolvedPolicy); 5] = [
        |_| {},
        UnresolvedPolicy::set_defs,
        |policy| policy.set_mode(Unresolved::ReportAll),
        |policy| {
            policy.set_defs();
            policy.set_mode(Unresolved::ReportAll);
        },
        UnresolvedPolicy::set_undefs,
    ];
    let libraries: [fn(&mut UnresolvedPolicy); 3] =
        [|_| {}, |policy| policy.set_allow_shlib_undefined(true), |policy| policy.set_allow_shlib_undefined(false)];
    let mut all = Vec::new();
    for objects in objects {
        for libraries in libraries {
            let mut policy = UnresolvedPolicy::default();
            objects(&mut policy);
            libraries(&mut policy);
            all.push(policy);
        }
    }
    all
}

#[test]
fn output_mode_and_explicit_undefined_rules_reach_the_elf_backend() {
    let mut seen = [0; 2];
    for output in [OutputKind::Executable, OutputKind::Pie, OutputKind::Shared, OutputKind::Relocatable] {
        for (lld, left_shared) in [(false, false), (false, true), (true, false)] {
            if left_shared && output.is_shared() {
                continue;
            }
            let inherited = !output.is_shared() && !left_shared;
            for policy in policies() {
                let objects = !output.is_relocatable() && reports(policy.objects(), inherited);
                let libraries = !output.is_relocatable() && reports(policy.libraries(), inherited);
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
                let args =
                    build_elf_args(states, (output, left_shared), None, 0, (false, false), false, false).unwrap();
                let linking = &args.linking;
                assert_eq!(args.output_kind, output);
                assert_eq!(linking.unresolved.checks_object_undefined(output, linking.no_undefined), objects);
                assert_eq!(args.checks_shlib_undefined(), libraries);
                seen[usize::from(objects != libraries)] += 1;
            }
        }
    }
    assert!(seen.iter().all(|&count| count > 0));
}
