//! Finite, exhaustive comparison of the production collector and a filename-based oracle.
use bald_wasm_features::features::collect_after;
use bald_wasm_object::object::{FeaturePolicy, Object};
use bald_wasm_options::Options;
use bald_wasm_output_kind::Threading;
use std::collections::BTreeSet;

use FeaturePolicy::{Disallowed, Used};

const FEATURES: [&str; 2] = ["atomics", "bulk-memory"];
const A: &str = FEATURES[0];
const B: &str = FEATURES[1];
type Row = (FeaturePolicy, &'static str);
const INPUTS: [&[Row]; 6] = [
    &[],
    &[(Used, B), (Used, A)],
    &[(Used, A)],
    &[(Used, B), (Disallowed, A)],
    &[(Disallowed, B), (Used, A)],
    &[(Disallowed, A), (Disallowed, B), (Disallowed, "shared-mem")],
];
const FILES: [&str; 3] = ["z.o", "lib.a(at 128:b.o)", "a.o"];
const DISPLAY: [&str; 3] = ["z.o", "lib.a(b.o)", "a.o"];
const LIMIT: &str = "too many errors emitted, stopping now (use -error-limit=0 to see all errors)";

fn set(mask: usize) -> BTreeSet<String> {
    FEATURES.iter().enumerate().filter(|(i, _)| mask & (1 << i) != 0).map(|(_, &s)| s.to_owned()).collect()
}

fn input(name: &str, rows: &[Row]) -> Object<'static> {
    Object {
        name: name.into(),
        features: rows.iter().map(|&(policy, feature)| (policy, feature.to_owned())).collect(),
        ..Object::default()
    }
}

// Scan the declarations afresh for each question. This oracle has no collection of
// first users/deniers and never uses the production sorting or error-budget code.
fn expected(files: &[Option<&[Row]>; 3], base: Option<usize>, extra: usize, shared: bool) -> (usize, Vec<String>) {
    let first = |policy, name| {
        files.iter().position(|rows| rows.is_some_and(|rows| rows.contains(&(policy, name)))).map(|i| DISPLAY[i])
    };
    let used =
        FEATURES.iter().enumerate().fold(0, |bits, (i, &name)| bits | (usize::from(first(Used, name).is_some()) << i));
    let allowed = base.unwrap_or(used) | extra;
    let mut errors = Vec::new();
    if shared {
        if let Some(file) = first(Disallowed, "shared-mem") {
            errors.push(format!("--shared-memory is disallowed by {file} because it was not compiled with 'atomics' or 'bulk-memory' features."));
        }
        for (i, name) in FEATURES.iter().enumerate() {
            if allowed & (1 << i) == 0 {
                errors.push(format!("'{name}' feature must be used in order to use shared memory"));
            }
        }
    }
    for (i, &name) in FEATURES.iter().enumerate() {
        if allowed & (1 << i) == 0
            && let Some(file) = first(Used, name)
        {
            errors.push(format!("Target feature '{name}' used by {file} is not allowed."));
        }
    }
    for (i, rows) in files.iter().enumerate() {
        for &(policy, name) in rows.unwrap_or_default() {
            if policy == Used
                && let Some(other) = first(Disallowed, name)
            {
                errors.push(format!(
                    "Target feature '{name}' used in {} is disallowed by {other}. Use --no-check-features to suppress.",
                    DISPLAY[i]
                ));
            }
        }
    }
    (allowed, errors)
}

fn check(objects: &[Object<'_>], rows: [&[Row]; 3], active: [bool; 3]) -> usize {
    let files = std::array::from_fn(|i| active[i].then_some(rows[i]));
    let mut count = 0;
    let mut opts = Options::default();
    for base in [None, Some(0), Some(1), Some(2), Some(3)] {
        opts.features = base.map(set);
        for extra in 0..4 {
            opts.extra_features = set(extra);
            for shared in [false, true] {
                opts.threading = if shared { Threading::SharedMemory } else { Threading::Single };
                let (allowed, errors) = expected(&files, base, extra, shared);
                for earlier in [&[][..], &["export z"][..], &["export z", "export a"][..]] {
                    for checking in [false, true] {
                        opts.diagnostics.check_features = checking;
                        let mut expected: Vec<_> = earlier.iter().map(|s| (*s).to_owned()).collect();
                        if checking {
                            expected.extend_from_slice(&errors);
                        }
                        for limit in (0..=expected.len() + 1).chain([usize::MAX]) {
                            opts.diagnostics.error_limit = limit;
                            let prefix = earlier.iter().map(|s| (*s).to_owned()).collect();
                            let result = collect_after(&opts, objects, &active, prefix);
                            if expected.is_empty() {
                                assert_eq!(result.unwrap(), set(allowed));
                            } else {
                                let message = if limit == 0 || limit >= expected.len() {
                                    expected.join("\n\n")
                                } else {
                                    format!("{}\n\n{LIMIT}", expected[..limit].join("\n\n"))
                                };
                                assert_eq!(
                                    result.unwrap_err().to_string(),
                                    message,
                                    "{files:?} {base:?} {extra} {shared} {checking} {earlier:?} {limit}"
                                );
                            }
                            count += 1;
                        }
                    }
                }
            }
        }
    }
    count
}

#[test]
fn three_ordered_inputs_produce_the_expected_features_and_every_diagnostic_prefix() {
    let mut count = 0;
    for a in INPUTS {
        for b in INPUTS {
            for c in INPUTS {
                let rows = [a, b, c];
                let objects = std::array::from_fn::<_, 3, _>(|i| input(FILES[i], rows[i]));
                for mask in 0..8 {
                    count += check(&objects, rows, std::array::from_fn(|i| mask & (1 << i) != 0));
                }
            }
        }
    }
    eprintln!("{count} feature collector calls");
}
