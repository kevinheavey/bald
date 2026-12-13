mod support;

use bald_lto_abi::{
    LDPK_DEF, LDPK_WEAKDEF, LDPR_PREVAILING_DEF, LDPR_PREVAILING_DEF_IRONLY, LDPR_PREVAILING_DEF_IRONLY_EXP,
};
use bald_lto_comdat::Place;
use bald_lto_resolution::{ClaimedFile, NativeSymbols, ResolutionOptions, build_resolutions};
use support::{claimed_file, options, symbol};

#[test]
fn lld_explicit_exports_require_regular_visibility_but_default_exports_do_not() {
    let mut claimed = [claimed_file(0, "ir.o", Place::at(0), vec![symbol("x", LDPK_WEAKDEF)])];
    let native = NativeSymbols::default();
    let mut list = bald_version_script::DynamicList::default();
    list.add_str("x");
    for lld in [false, true] {
        let opts = ResolutionOptions { lld, exports_all: true, ..options() };
        let default = build_resolutions(&claimed, &native, opts).unwrap();
        assert_eq!(default.rows()[0].1, [LDPR_PREVAILING_DEF_IRONLY_EXP]);
        let explicit =
            build_resolutions(&claimed, &native, ResolutionOptions { dynamic_list: Some(&list), ..opts }).unwrap();
        assert_eq!(explicit.rows()[0].1, [if lld { LDPR_PREVAILING_DEF } else { LDPR_PREVAILING_DEF_IRONLY_EXP }]);
    }
    claimed[0].excluded = true;
    let opts = ResolutionOptions { lld: true, dynamic_list: Some(&list), ..options() };
    assert_eq!(build_resolutions(&claimed, &native, opts).unwrap().rows()[0].1, [LDPR_PREVAILING_DEF_IRONLY]);
    claimed[0].excluded = false;
    claimed[0].symbols[0].visibility = 2;
    assert_eq!(build_resolutions(&claimed, &native, opts).unwrap().rows()[0].1, [LDPR_PREVAILING_DEF_IRONLY]);
}

#[test]
fn excluded_archive_definitions_are_not_exported() {
    let mut claimed =
        [ClaimedFile { excluded: true, ..claimed_file(0, "lib.a(x.o)", Place::at(0), vec![symbol("x", LDPK_DEF)]) }];
    let exports_all = ResolutionOptions { exports_all: true, ..options() };
    let mut native = NativeSymbols::default();
    native.dynamic.insert(b"x");
    let values = build_resolutions(&claimed, &native, exports_all).unwrap();
    assert_eq!(values.rows()[0].1, [LDPR_PREVAILING_DEF_IRONLY]);
    native.references.insert(b"x");
    let values = build_resolutions(&claimed, &native, exports_all).unwrap();
    assert_eq!(values.rows()[0].1, [LDPR_PREVAILING_DEF]);
    native.references.clear();
    claimed[0].excluded = false;
    let values = build_resolutions(&claimed, &native, exports_all).unwrap();
    assert_eq!(values.rows()[0].1, [LDPR_PREVAILING_DEF_IRONLY_EXP]);
}

#[test]
fn matching_version_globals_keep_excluded_ir_internal_for_each_export_request() {
    for lld in [false, true] {
        for text in ["V1 { global: x; local: *; };", "{ global: x; local: *; };"] {
            let script = bald_version_script::VersionScript::parse_with(text, lld).unwrap();
            for kind in [LDPK_DEF, bald_lto_abi::LDPK_COMMON] {
                let claimed = [ClaimedFile {
                    excluded: true,
                    ..claimed_file(0, "lib.a(x.o)", Place::at(0), vec![symbol("x", kind)])
                }];
                let native = NativeSymbols::default();
                let mut list = bald_version_script::DynamicList::default();
                list.add_str("x");
                for exports_all in [false, true] {
                    for dynamic_list in [None, Some(&list)] {
                        let opts = ResolutionOptions {
                            lld,
                            exports_all,
                            dynamic_list,
                            version_script: Some(&script),
                            ..options()
                        };
                        // --exclude-libs wins over the version script, as
                        // without LTO (LLD #91460 released the member).
                        let values = build_resolutions(&claimed, &native, opts).unwrap();
                        assert_eq!(values.rows()[0].1, [LDPR_PREVAILING_DEF_IRONLY]);
                    }
                }
            }
        }
    }
}
