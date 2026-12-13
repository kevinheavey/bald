mod support;
use support::{claimed_file, symbol};

use bald_input_types::LazySym;
use bald_lto_abi::{
    LDPK_COMMON, LDPK_DEF, LDPK_UNDEF, LDPR_PREEMPTED_REG, LDPR_PREVAILING_DEF, LDPR_PREVAILING_DEF_IRONLY,
    LDPR_PREVAILING_DEF_IRONLY_EXP, LDPR_RESOLVED_DYN, LDPR_RESOLVED_EXEC, LDPR_RESOLVED_IR, PluginSym,
};
use bald_lto_comdat::Place;
use bald_lto_resolution::{ClaimedFile, NativeSymbols, ResolutionOptions, build_resolutions};

fn options(lld: bool) -> ResolutionOptions<'static> {
    ResolutionOptions { lld, ..support::options() }
}
fn claim(kind: u8, visibility: u8) -> [ClaimedFile<'static>; 1] {
    [claimed_file(
        0,
        "common.o",
        Place::at(1),
        [kind, LDPK_UNDEF].into_iter().map(|kind| PluginSym { visibility, size: 64, ..symbol("cm", kind) }).collect(),
    )]
}

#[test]
fn initialized_shared_data_preempts_gnu_ir_common_and_its_references() {
    let mut native = NativeSymbols::default();
    native.dynamic.insert(b"cm");
    native.dynamic_commons.insert(b"cm");
    let inputs = claim(LDPK_COMMON, 0);
    let result = build_resolutions(&inputs, &native, options(false)).unwrap();
    assert_eq!(result.rows()[0].1, [LDPR_RESOLVED_DYN, LDPR_RESOLVED_DYN]);
    assert!(result.plugin_definitions.is_empty(), "codegen must not publish an IR storage definition");
    // An initialized regular definition outranks both COMMON and shared data.
    native.record(LazySym::StrongDef(b"cm"), "native.o", Place::at(0), true);
    let inputs = claim(LDPK_COMMON, 0);
    let result = build_resolutions(&inputs, &native, options(false)).unwrap();
    assert_eq!(result.rows()[0].1, [LDPR_PREEMPTED_REG, LDPR_RESOLVED_EXEC]);
}

#[test]
fn shared_bss_strong_ir_and_hidden_common_preserve_their_regular_winners() {
    let mut native = NativeSymbols::default();
    // BSS/weak/function/TLS library definitions do not publish dynamic_commons.
    native.dynamic.insert(b"cm");
    let inputs = claim(LDPK_COMMON, 0);
    let result = build_resolutions(&inputs, &native, options(false)).unwrap();
    assert_eq!(result.rows()[0].1, [LDPR_PREVAILING_DEF_IRONLY_EXP, LDPR_RESOLVED_IR]);
    native.dynamic_commons.insert(b"cm");
    let inputs = claim(LDPK_DEF, 0);
    let strong = build_resolutions(&inputs, &native, options(false)).unwrap();
    assert_eq!(strong.rows()[0].1, [LDPR_PREVAILING_DEF_IRONLY_EXP, LDPR_RESOLVED_IR]);
    let inputs = claim(LDPK_COMMON, 2);
    let hidden = build_resolutions(&inputs, &native, options(false)).unwrap();
    assert_eq!(hidden.rows()[0].1, [LDPR_PREVAILING_DEF_IRONLY, LDPR_RESOLVED_IR]);
    let inputs = claim(LDPK_COMMON, 0);
    let lld = build_resolutions(&inputs, &native, options(true)).unwrap();
    assert_eq!(lld.rows()[0].1, [LDPR_PREVAILING_DEF, LDPR_RESOLVED_IR]);
}
