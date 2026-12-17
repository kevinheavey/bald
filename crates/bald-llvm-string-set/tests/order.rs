use bald_llvm_string_set::string_set_order;

#[test]
fn string_set_order_is_deterministic_and_deduplicated() {
    let keys: Vec<String> = (0..100).map(|i| format!("symbol{i}")).collect();
    let order = string_set_order(keys.iter().map(String::as_str).chain(["symbol3"]));
    assert_eq!(order.len(), 100);
    let mut sorted = order.clone();
    sorted.sort_unstable();
    sorted.dedup();
    assert_eq!(sorted.len(), 100);
    assert_eq!(string_set_order(["only"]), ["only"]);
}
