#[test]
fn the_same() {
    let line = String::from("ignore-all");
    let other = line.clone();
    assert!(!std::ptr::eq(line.as_str(), other.as_str()));
    let bytes = line.as_bytes();
    assert!(std::ptr::eq(&bytes[2..4], &line.as_bytes()[2..4]));
    assert!(!std::ptr::eq(&bytes[2..4], &bytes[2..5]) && !std::ptr::eq(&bytes[2..4], &bytes[3..5]));
    let pair = (line.as_str(), other.as_str());
    let picked = [pair.0, pair.1].into_iter().max_by_key(|text| text.len()).unwrap();
    assert!(std::ptr::eq(picked, other.as_str()));
    let empty = &line[4..4];
    assert!(std::ptr::eq(empty, &line[4..4]));
}
