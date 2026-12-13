use bald_lto_request::{Config, NATIVE, NATIVE_PREVAILING, decode::decode, encode};

#[test]
fn native_prevailing_policy_round_trips_with_the_native_winner_set() {
    let winners = ["__ZTH11trace_depth".to_owned()];
    let wire =
        encode(&Config { flags: NATIVE_PREVAILING, partitions: 1, native: Some(&winners), ..Default::default() }, &[])
            .unwrap();
    let decoded = decode(&wire).unwrap();
    assert_eq!(decoded.settings.flags(), NATIVE | NATIVE_PREVAILING);
    assert_eq!(decoded.lists.native, [b"__ZTH11trace_depth".as_slice()]);
}

#[test]
fn probe_clears_only_the_skipped_inputs() {
    let wire = encode(
        &Config {
            partitions: 1,
            native: Some(&["native".into()]),
            skipped: &["skipped".into()],
            visible: &["visible".into()],
            interposable: &["interposable".into()],
            ..Default::default()
        },
        &[],
    )
    .unwrap();
    let request = decode(&wire).unwrap();
    let lists = request.lists;
    assert_eq!(lists.skipped, [b"skipped".as_slice()]);
    assert_eq!(lists.native, [b"native".as_slice()]);
    assert_eq!(lists.visible, [b"visible".as_slice()]);
    assert_eq!(lists.interposable, [b"interposable".as_slice()]);
    let probe = lists.for_probe();
    assert!(probe.skipped.is_empty());
    assert_eq!(probe.symbols(), lists.symbols());
    let mut suffix = Vec::new();
    for name in ["skipped", "native", "visible", "interposable"] {
        suffix.extend(1u32.to_le_bytes());
        suffix.extend((name.len() as u32).to_le_bytes());
        suffix.extend(name.as_bytes());
    }
    suffix.extend(0u32.to_le_bytes());
    assert!(wire.ends_with(&suffix));
}
