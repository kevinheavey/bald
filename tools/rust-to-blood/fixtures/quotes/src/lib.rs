//! Text and values that start and end with quotes or parentheses, and copies of views.
fn quoted(name: &str) -> String {
    format!("\"{name}\"nt = \"{name}\"\"\\")
}

#[test]
fn keeps_quotes() {
    assert_eq!(quoted("a"), "\"a\"nt = \"a\"\"\\");
    assert_eq!(format!("\"{}", 1), "\"1");
    assert_eq!(format!("{}\"", 1), "1\"");
}

/// Parentheses at both ends of a value need not belong together.
#[test]
fn parentheses() {
    let xs: [Result<Vec<u8>, String>; 2] = [Ok(vec![1, 2]), Ok(vec![3])];
    let mut sum = 1u32;
    for x in xs {
        sum += (x.unwrap().len() as u32 + 1) * (sum + 1);
    }
    assert_eq!(sum, 23);
}

#[derive(Clone, Copy)]
struct Named<'a> {
    name: &'a str,
    size: usize,
}

fn size(x: Named<'_>) -> usize {
    x.name.len() + x.size
}

#[test]
fn copies_of_views() {
    let list = [Named { name: "a", size: 2 }, Named { name: "bc", size: 5 }];
    let mut at = 0;
    let mut sum = 0;
    while at < list.len() {
        let &x = &list[at];
        at += 1;
        sum += size(x);
    }
    assert_eq!(sum, 10);
}
