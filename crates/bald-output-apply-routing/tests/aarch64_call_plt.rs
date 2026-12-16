use bald_input_types::SymbolId;
use bald_output_apply_routing::aarch64_call_plt;

#[test]
fn cache_distinguishes_an_unseen_symbol_from_a_cached_miss() {
    let mut cache = None;
    let mut lookups = Vec::new();
    for (index, address) in [(u32::MAX, None), (0, Some(0)), (1, Some(u64::MAX)), (u32::MAX, None)] {
        let symbol = SymbolId::from_u32(index);
        let expected = address.map(|value| value as i64);
        let actual = aarch64_call_plt(symbol, &mut cache, |key| {
            lookups.push(key);
            address
        });
        assert_eq!(actual, expected);
        assert_eq!(aarch64_call_plt(symbol, &mut cache, |_| panic!("repeated lookup")), expected);
    }
    assert_eq!(lookups, [u32::MAX, 0, 1, u32::MAX].map(SymbolId::from_u32));
}
