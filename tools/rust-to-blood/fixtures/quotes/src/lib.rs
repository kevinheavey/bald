//! Text around a formatted value can start and end with quotes.
fn quoted(name: &str) -> String {
    format!("\"{name}\"nt = \"{name}\"\"\\")
}

#[test]
fn keeps_quotes() {
    assert_eq!(quoted("a"), "\"a\"nt = \"a\"\"\\");
    assert_eq!(format!("\"{}", 1), "\"1");
    assert_eq!(format!("{}\"", 1), "1\"");
}
