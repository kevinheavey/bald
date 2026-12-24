use bald_pe_resource_values::strings::merge_strings;

fn block(slot: usize, text: &str) -> Vec<u8> {
    let mut bytes = Vec::new();
    let text: Vec<_> = text.encode_utf16().collect();
    for i in 0..16 {
        let length = if i == slot { text.len() } else { 0 };
        bytes.extend_from_slice(&(length as u16).to_le_bytes());
        if i == slot {
            for ch in &text {
                bytes.extend_from_slice(&ch.to_le_bytes());
            }
        }
    }
    bytes
}

#[test]
fn disjoint_and_identical_unicode_slots_merge_but_conflicts_fail() {
    let (a, b) = (block(1, "first"), block(15, "Ω🐧"));
    let merged = merge_strings(&a, &b).unwrap();
    assert_eq!(merged, merge_strings(&b, &a).unwrap());
    assert_eq!(merge_strings(&merged, &block(3, "third")).unwrap().len(), 58);
    assert_eq!(merge_strings(&a, &a), Some(a.clone()));
    assert!(merge_strings(&a, &block(1, "other")).is_none());
    assert!(merge_strings(&a[..a.len() - 1], &b).is_none());
    assert!(merge_strings(&a, &[0; 34]).is_none());
    assert!(merge_strings(&a, &[255; 32]).is_none());
}

#[test]
fn gnu_names_merge_with_the_first_spelling_in_another_case() {
    use bald_pe_resource_values::names::{GnuNames, Name};
    let string = |text: &str| Name::String(text.encode_utf16().collect());
    let mut names = GnuNames::default();
    for (name, merged) in [
        ("Icon", "Icon"),
        ("ICON", "Icon"),
        ("icons", "icons"),
        ("Ärger", "Ärger"),
        ("ärger", "Ärger"),
        ("icon", "Icon"),
    ] {
        assert!(names.merged(string(name)) == string(merged), "{name}");
    }
    assert!(names.merged(Name::Id(7)) == Name::Id(7));
    // An unpaired surrogate is no character, and stays as it is.
    assert!(names.merged(Name::String(vec![0xd800])) == Name::String(vec![0xd800]));
}
