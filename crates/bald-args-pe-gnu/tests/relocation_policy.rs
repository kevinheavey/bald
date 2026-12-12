#![cfg(kani)]

use bald_args_pe::PeArgs;
use bald_args_pe_gnu::header_switch;
use std::mem::ManuallyDrop;

#[derive(Clone, Copy, kani::Arbitrary)]
enum Feature {
    Relocations,
    DynamicBase,
    HighEntropy,
    Nx,
}

fn apply(pe: &mut PeArgs, feature: Feature, enable: bool, alias: bool) -> bool {
    match (feature, enable, alias) {
        (Feature::Relocations, true, _) => header_switch("--enable-reloc-section", pe),
        (Feature::Relocations, false, _) => header_switch("--disable-reloc-section", pe),
        (Feature::DynamicBase, true, _) => header_switch("--dynamicbase", pe),
        (Feature::DynamicBase, false, false) => header_switch("--disable-dynamicbase", pe),
        (Feature::DynamicBase, false, true) => header_switch("--no-dynamicbase", pe),
        (Feature::HighEntropy, true, _) => header_switch("--high-entropy-va", pe),
        (Feature::HighEntropy, false, false) => header_switch("--disable-high-entropy-va", pe),
        (Feature::HighEntropy, false, true) => header_switch("--no-high-entropy-va", pe),
        (Feature::Nx, true, _) => header_switch("--nxcompat", pe),
        (Feature::Nx, false, false) => header_switch("--disable-nxcompat", pe),
        (Feature::Nx, false, true) => header_switch("--no-nxcompat", pe),
    }
}

#[kani::proof]
fn gnu_pe_relocation_defaults_and_dependency_step() {
    let mut pe = ManuallyDrop::new(PeArgs::default());
    assert!(!pe.fixed && pe.dynamic_base.is_none() && pe.header.high_entropy_va && pe.header.nx_compat);
    let had_relocations: bool = kani::any();
    let had_dynamic: Option<bool> = kani::any();
    let had_entropy = kani::any();
    let had_nx = kani::any();
    pe.fixed = !had_relocations;
    pe.dynamic_base = had_dynamic;
    pe.header.high_entropy_va = had_entropy;
    pe.header.nx_compat = had_nx;
    let feature = kani::any();
    let enable = kani::any();
    assert!(apply(&mut pe, feature, enable, kani::any()));

    // Enabling a feature enables its prerequisites. Disabling a prerequisite
    // disables its dependents. NX is independent of all three.
    let reloc = matches!(feature, Feature::Relocations);
    let dynamic = matches!(feature, Feature::DynamicBase);
    let entropy = matches!(feature, Feature::HighEntropy);
    let nx = matches!(feature, Feature::Nx);
    let sets_relocations = reloc || (enable && (dynamic || entropy));
    let sets_dynamic = dynamic || (enable && entropy) || (!enable && reloc);
    let sets_entropy = entropy || (!enable && (reloc || dynamic));
    assert_eq!(!pe.fixed, if sets_relocations { enable } else { had_relocations });
    assert_eq!(pe.dynamic_base, if sets_dynamic { Some(enable) } else { had_dynamic });
    assert_eq!(pe.header.high_entropy_va, if sets_entropy { enable } else { had_entropy });
    assert_eq!(pe.header.nx_compat, if nx { enable } else { had_nx });
    kani::cover!(entropy && enable && !had_relocations && had_dynamic == Some(false));
    kani::cover!(reloc && !enable && had_entropy && had_dynamic == Some(true));
}

#[kani::proof]
fn one_gnu_pe_header_request_preserves_the_other_five_choices() {
    let mut pe = ManuallyDrop::new(PeArgs::default());
    let mut expected: [bool; 5] = kani::any();
    let mut terminal: Option<bool> = kani::any();
    [pe.header.integrity_check, pe.no_seh, pe.header.allow_bind, pe.header.allow_isolation, pe.driver_wdm] = expected;
    pe.terminal_server_aware = terminal;

    let on = kani::any();
    let index = kani::any::<usize>();
    kani::assume(index < 6);
    let claimed = match (index, on) {
        (0, true) => header_switch("--forceinteg", &mut pe),
        (0, false) => header_switch("--disable-forceinteg", &mut pe),
        (1, true) => header_switch("--no-seh", &mut pe),
        (1, false) => header_switch("--disable-no-seh", &mut pe),
        (2, true) => header_switch("--no-bind", &mut pe),
        (2, false) => header_switch("--disable-no-bind", &mut pe),
        (3, true) => header_switch("--no-isolation", &mut pe),
        (3, false) => header_switch("--disable-no-isolation", &mut pe),
        (4, true) => header_switch("--wdmdriver", &mut pe),
        (4, false) => header_switch("--disable-wdmdriver", &mut pe),
        (_, true) => header_switch("--tsaware", &mut pe),
        (_, false) => header_switch("--disable-tsaware", &mut pe),
    };
    assert!(claimed);
    if index == 5 {
        terminal = Some(on);
    } else {
        expected[index] = if matches!(index, 2 | 3) { !on } else { on };
    }
    assert_eq!(
        [pe.header.integrity_check, pe.no_seh, pe.header.allow_bind, pe.header.allow_isolation, pe.driver_wdm],
        expected
    );
    assert_eq!(pe.terminal_server_aware, terminal);
    kani::cover!(terminal.is_none() && expected.iter().all(|x| *x));
    kani::cover!(index == 5 && terminal == Some(false));
}
