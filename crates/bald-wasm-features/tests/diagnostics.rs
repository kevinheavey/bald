use bald_wasm_features::features::collect;
use bald_wasm_object::object::{FeaturePolicy, Object};
use bald_wasm_options::Options;
use bald_wasm_output_kind::Threading;
use std::collections::BTreeSet;

fn input(name: &str, features: &[(FeaturePolicy, &str)]) -> Object<'static> {
    Object {
        name: name.into(),
        features: features.iter().map(|&(policy, feature)| (policy, feature.to_owned())).collect(),
        ..Object::default()
    }
}

#[test]
fn feature_diagnostics_follow_active_inputs_and_the_error_limit() {
    use FeaturePolicy::{Disallowed, Used};
    let objects = [
        input("unused.o", &[(Disallowed, "atomics"), (Disallowed, "shared-mem")]),
        input("first.o", &[(Used, "atomics")]),
        input("lib.a(at 92:deny.o)", &[(Disallowed, "atomics"), (Disallowed, "shared-mem")]),
        input("second.o", &[(Used, "atomics")]),
    ];
    let active = [false, true, true, true];
    let mut opts =
        Options { features: Some(BTreeSet::new()), threading: Threading::SharedMemory, ..Options::default() };
    let all = [
        "--shared-memory is disallowed by lib.a(deny.o) because it was not compiled with 'atomics' or 'bulk-memory' features.",
        "'atomics' feature must be used in order to use shared memory",
        "'bulk-memory' feature must be used in order to use shared memory",
        "Target feature 'atomics' used by first.o is not allowed.",
        "Target feature 'atomics' used in first.o is disallowed by lib.a(deny.o). Use --no-check-features to suppress.",
        "Target feature 'atomics' used in second.o is disallowed by lib.a(deny.o). Use --no-check-features to suppress.",
    ];
    for limit in 0..=all.len() + 1 {
        opts.diagnostics.error_limit = limit;
        let mut expected = all.to_vec();
        if limit > 0 && limit < all.len() {
            expected.truncate(limit);
            expected.push("too many errors emitted, stopping now (use -error-limit=0 to see all errors)");
        }
        assert_eq!(collect(&opts, &objects, &active).unwrap_err().to_string(), expected.join("\n\n"));
    }
    opts.diagnostics.check_features = false;
    assert!(collect(&opts, &objects, &active).unwrap().is_empty());
    opts.extra_features.insert("atomics".into());
    assert_eq!(collect(&opts, &objects, &active).unwrap(), BTreeSet::from(["atomics".into()]));
}
