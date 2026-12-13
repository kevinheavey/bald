//! Original archive ownership must survive the IR resolution boundary.
mod support;

use bald_input_types::LazySym;
use bald_lto_abi::{
    LDPK_COMMON, LDPK_WEAKDEF, LDPR_PREEMPTED_IR, LDPR_PREEMPTED_REG, LDPR_PREVAILING_DEF, LDPR_PREVAILING_DEF_IRONLY,
};
use bald_lto_comdat::Place;
use bald_lto_resolution::{ClaimedFile, NativeSymbols, ResolutionOptions, build_resolutions};
use support::{claimed_file, options, symbol};

#[test]
fn equal_archive_definitions_go_to_the_first_extracted_member() {
    let member = |index, extracted| Place { index, extracted };
    let claimed = [
        claimed_file(0, "lib.a(f0.o)", member(1, 2), vec![symbol("x", LDPK_WEAKDEF)]),
        claimed_file(1, "lib.a(f1.o)", member(2, 1), vec![symbol("x", LDPK_WEAKDEF)]),
    ];
    let resolutions = build_resolutions(&claimed, &NativeSymbols::default(), options());
    let values = resolutions.unwrap();
    assert_eq!(values.rows()[0].1, [LDPR_PREEMPTED_IR]);
    assert_eq!(values.rows()[1].1, [LDPR_PREVAILING_DEF_IRONLY]);

    let mut native = NativeSymbols::default();
    native.record(LazySym::Def(b"x"), "lib.a(n.o)", member(0, 3), true);
    let values = build_resolutions(&claimed[..1], &native, options()).unwrap();
    assert_eq!(values.rows()[0].1, [LDPR_PREVAILING_DEF]);
    native.record(LazySym::Def(b"x"), "lib.a(m.o)", member(3, 1), true);
    let values = build_resolutions(&claimed[..1], &native, options()).unwrap();
    assert_eq!(values.rows()[0].1, [LDPR_PREEMPTED_REG]);
}

#[test]
fn original_common_owner_controls_exportability_before_codegen() {
    let mut claimed = [ClaimedFile {
        excluded: true,
        ..claimed_file(0, "lib.a(large.bc)", Place::at(3), vec![symbol("x", LDPK_COMMON)])
    }];
    let mut native = NativeSymbols::default();
    native.dynamic.insert(b"x");
    let opts = ResolutionOptions { lld: true, ..options() };
    assert_eq!(build_resolutions(&claimed, &native, opts).unwrap().rows()[0].1, [LDPR_PREVAILING_DEF_IRONLY]);
    native.common_exclusions = Some(Box::new([(b"x".to_vec(), false)].into_iter().collect()));
    assert_eq!(build_resolutions(&claimed, &native, opts).unwrap().rows()[0].1, [LDPR_PREVAILING_DEF]);
    native.common_exclusions.as_deref_mut().unwrap().insert(b"x".to_vec(), true);
    claimed[0].excluded = false;
    assert_eq!(build_resolutions(&claimed, &native, opts).unwrap().rows()[0].1, [LDPR_PREVAILING_DEF_IRONLY]);
}
