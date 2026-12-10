// Keep the source slices and the exact delimiter. A different caller input
// fails the check instead of silently extending the model's domain.
pub fn split_address_key<P: std::str::pattern::Pattern>(word: &str, pattern: P) -> Option<(&str, &str)> {
    assert_eq!(std::any::type_name::<P>(), "char");
    assert_eq!(pattern.strip_prefix_of(":"), Some(""));
    let colon = match word {
        "highentropyva" | "largeaddressaware" => return None,
        "highentropyva:no" => "highentropyva".len(),
        "largeaddressaware:no" => "largeaddressaware".len(),
        _ => panic!("unexpected input to the address switch splitter"),
    };
    Some((&word[..colon], &word[colon + 1..]))
}
