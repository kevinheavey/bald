mod support;

use bald_input_types::LazySym;
use bald_lto_abi::{LDPK_DEF, LDPK_WEAKDEF, LDPR_PREEMPTED_IR, LDPR_PREEMPTED_REG, LDPR_PREVAILING_DEF_IRONLY};
use bald_lto_comdat::Place;
use bald_lto_resolution::{ClaimedFile, NativeSymbols, build_resolutions, strong_references};
use support::{claimed_file, options, symbol};

fn file(handle: usize, name: &str, kind: u8) -> ClaimedFile<'_> {
    claimed_file(handle, "IR", Place::at(handle), vec![symbol(name, kind)])
}

#[test]
fn default_version_and_plain_ir_names_share_strength_in_both_orders() {
    for reverse in [false, true] {
        let mut files = [file(0, "f", LDPK_WEAKDEF), file(1, "f@@V2", LDPK_DEF)];
        if reverse {
            files.swap(0, 1);
        }
        let answers = build_resolutions(&files, &NativeSymbols::default(), options()).unwrap();
        assert_eq!(answers.plugin_definitions, [b"f@@V2".to_vec()], "preserve the winning original spelling");
        for (file, answers) in answers.rows() {
            assert_eq!(
                answers.as_slice(),
                [if file.symbols[0].kind == LDPK_DEF { LDPR_PREVAILING_DEF_IRONLY } else { LDPR_PREEMPTED_IR }]
            );
        }
    }
}

#[test]
fn nondefault_versions_stay_independent_and_native_plain_definitions_preempt_default_ir() {
    let files = [file(0, "f@V1", LDPK_DEF), file(1, "f@@V2", LDPK_WEAKDEF)];
    let mut native = NativeSymbols::default();
    native.record(LazySym::StrongDef(b"f"), "native.o", Place::at(2), true);
    let answers = build_resolutions(&files, &native, options()).unwrap();
    assert_eq!(answers.rows()[0].1, [LDPR_PREVAILING_DEF_IRONLY]);
    assert_eq!(answers.rows()[1].1, [LDPR_PREEMPTED_REG]);
    assert_eq!(answers.plugin_definitions, [b"f@V1".to_vec()], "native default-version winners leave no IR provenance");
}

#[test]
fn default_ir_definition_satisfies_a_plain_ir_reference() {
    let files = [file(0, "f@@V2", LDPK_DEF), file(1, "f", bald_lto_abi::LDPK_UNDEF)];
    assert!(strong_references(&files, false).1.is_empty());
}

#[test]
fn gnu_common_references_the_same_plugin_default_version_definition() {
    for reverse in [false, true] {
        for visibility in [0, 2] {
            let mut common = file(0, "f", bald_lto_abi::LDPK_COMMON);
            common.symbols[0].visibility = visibility;
            let mut files = [common, file(1, "f@@V2", LDPK_DEF)];
            if reverse {
                files.swap(0, 1);
            }
            let resolutions = build_resolutions(&files, &NativeSymbols::default(), options()).unwrap();
            let common = files.iter().position(|file| file.symbols[0].kind == bald_lto_abi::LDPK_COMMON).unwrap();
            assert_eq!(resolutions.rows()[common].1, [bald_lto_abi::LDPR_RESOLVED_IR]);
        }
    }
}

#[test]
fn common_default_alias_resolution_preserves_plugin_and_personality_boundaries() {
    for (name, lld, other_plugin, expected) in [
        ("f", false, false, LDPR_PREEMPTED_IR),
        ("f@@V2", true, false, LDPR_PREEMPTED_IR),
        ("f@@V2", false, true, LDPR_PREEMPTED_REG),
    ] {
        let mut files = [file(0, "f", bald_lto_abi::LDPK_COMMON), file(1, name, LDPK_DEF)];
        files[1].id.owner = bald_lto_abi::PluginId(usize::from(other_plugin));
        let mut settings = options();
        settings.lld = lld;
        let resolutions = build_resolutions(&files, &NativeSymbols::default(), settings).unwrap();
        assert_eq!(resolutions.rows()[0].1, [expected]);
    }
}

#[test]
fn dispatch_preserves_owner_sparse_handle_and_empty_rows() {
    use bald_lto_abi::{LocalHandle, PluginId};
    let first = PluginId(0);
    let second = PluginId(1);
    // Both hosts return zero. The first host declines handle 1, then
    // accepts a symbol-free input at 2.
    let mut weak = file(0, "same", LDPK_WEAKDEF);
    weak.id = first.claim(LocalHandle(0));
    let mut strong = file(0, "same", LDPK_DEF);
    strong.id = second.claim(LocalHandle(0));
    let empty = claimed_file(2, "empty", Place::at(2), vec![]);
    let files = [weak, empty, strong];
    let answers = build_resolutions(&files, &NativeSymbols::default(), options()).unwrap();
    for (file, (claim, row)) in files.iter().zip(answers.rows()) {
        assert!(std::ptr::eq(file, *claim));
        assert_eq!(row.len(), file.symbols.len());
    }
    let (_, dispatch) = answers.into_dispatch();
    assert_eq!(
        dispatch.collect::<Vec<_>>(),
        [
            (first.claim(LocalHandle(0)), vec![LDPR_PREEMPTED_REG]),
            (first.claim(LocalHandle(2)), vec![]),
            (second.claim(LocalHandle(0)), vec![LDPR_PREVAILING_DEF_IRONLY]),
        ]
    );
}
