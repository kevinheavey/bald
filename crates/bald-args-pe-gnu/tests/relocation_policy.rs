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
    assert!(!pe.fixed && pe.dynamic_base.is_none() && pe.high_entropy_va && pe.nx_compat);
    let had_relocations: bool = kani::any();
    let had_dynamic: Option<bool> = kani::any();
    let had_entropy = kani::any();
    let had_nx = kani::any();
    pe.fixed = !had_relocations;
    pe.dynamic_base = had_dynamic;
    pe.high_entropy_va = had_entropy;
    pe.nx_compat = had_nx;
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
    assert_eq!(pe.high_entropy_va, if sets_entropy { enable } else { had_entropy });
    assert_eq!(pe.nx_compat, if nx { enable } else { had_nx });
    kani::cover!(entropy && enable && !had_relocations && had_dynamic == Some(false));
    kani::cover!(reloc && !enable && had_entropy && had_dynamic == Some(true));
}
