//! A parser that calls functions it holds, as the C++ demangler does.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Style {
    New,
    Old,
}

#[derive(Debug, PartialEq)]
enum Failure {
    Deep,
    Wrong(Style),
}

#[derive(Debug, PartialEq)]
struct Tree<'a> {
    input: &'a [u8],
    nodes: Vec<(u32, &'a str)>,
}

struct Hooks {
    item: fn(&mut Parser<'_>, Option<u32>) -> Option<u32>,
    word: fn(&mut Parser<'_>, &str, (u8, bool)) -> usize,
}

struct Parser<'a> {
    tree: Tree<'a>,
    hooks: Hooks,
    pos: usize,
    style: Style,
    label: &'static str,
}

fn item(p: &mut Parser<'_>, more: Option<u32>) -> Option<u32> {
    let c = *p.tree.input.get(p.pos)?;
    p.pos += 1;
    match c {
        b'(' => {
            let run = p.hooks.item;
            let inner = run(p, more.map(|x| x + 1))?;
            (*p.tree.input.get(p.pos)? == b')').then_some(())?;
            p.pos += 1;
            Some(inner + 1)
        }
        b'0'..=b'9' => {
            p.tree.nodes.push((c as u32, "digit"));
            Some(u32::from(c - b'0') + more.unwrap_or(0))
        }
        _ => {
            p.style = Style::Old;
            None
        }
    }
}

fn word(p: &mut Parser<'_>, text: &str, how: (u8, bool)) -> usize {
    if how.1 {
        p.pos += usize::from(how.0);
    }
    text.len() + p.tree.nodes.len()
}

fn root(p: &mut Parser<'_>) -> Option<u32> {
    let input = p.tree.input;
    if input.starts_with(b"!") {
        return None;
    }
    let found = (p.hooks.item)(p, Some(0))?;
    let text = format!("{found}{}", p.label);
    let size = (p.hooks.word)(p, &text, (0, true));
    p.label = "seen";
    Some(found * 10 + size as u32 + input.len() as u32)
}

fn parse(input: &[u8], style: Style) -> Result<(Tree<'_>, u32), Failure> {
    let hooks = Hooks { item, word };
    let mut p = Parser { tree: Tree { input, nodes: Vec::new() }, hooks, pos: 0, style, label: "" };
    if let Some(found) = root(&mut p)
        && p.pos == input.len()
    {
        Ok((p.tree, found))
    } else {
        Err(if p.pos > 4 { Failure::Deep } else { Failure::Wrong(p.style) })
    }
}

fn twice(input: &[u8]) -> Option<(Tree<'_>, u32)> {
    match parse(input, Style::New) {
        Ok(parsed) => Some(parsed),
        Err(Failure::Deep) => parse(&input[2..], Style::Old).ok(),
        Err(Failure::Wrong(_)) => None,
    }
}

#[test]
fn hooks_change_what_they_are_lent() {
    assert_eq!(parse(b"((7))", Style::New), Ok((Tree { input: b"((7))", nodes: vec![(55, "digit")] }, 118)));
    assert_eq!(parse(b"(x)", Style::New), Err(Failure::Wrong(Style::Old)));
    assert_eq!(parse(b"!", Style::New), Err(Failure::Wrong(Style::New)));
}

#[test]
fn a_tuple_bound_beside_a_variant_in_a_variant() {
    assert_eq!(twice(b"5").map(|p| p.1), Some(53));
    assert_eq!(twice(b"(((((").map(|p| p.1), None);
    assert_eq!(twice(b"((((((8))").map(|(t, n)| (t.input.len(), n)), None);
    assert_eq!(twice(b"x"), None);
}

/// Reads a tree, and changes which bytes it looks at.
fn moved_on<'a>(tree: &mut Tree<'a>, to: &'a [u8]) -> usize {
    let before = tree.input;
    tree.input = to;
    before.len() * 10 + tree.input.len()
}

#[test]
fn another_input() {
    let mut tree = Tree { input: b"abc", nodes: vec![] };
    let other = b"de".to_vec();
    assert_eq!(moved_on(&mut tree, &other), 32);
    assert_eq!(tree.input[1], b'e');
}

#[test]
fn wide_digits() {
    let wide = |s: &str, radix| u128::from_str_radix(s, radix).map_err(|e| e.to_string());
    assert_eq!(wide("ffffffffffffffffffffffffffffffff", 16), Ok(u128::MAX));
    assert_eq!(wide("+18446744073709551616", 10), Ok(1 << 64));
    for bad in ["", "-", "-1", "1g", "ffffffffffffffffffffffffffffffff0", "_1"] {
        assert!(wide(bad, 16).is_err());
    }
    assert_eq!(wide("", 16), Err("cannot parse integer from empty string".into()));
    assert_eq!(wide("zz", 10), Err("invalid digit found in string".into()));
    assert_eq!(wide(&"9".repeat(40), 10), Err("number too large to fit in target type".into()));
}

#[test]
#[should_panic(expected = "radix must lie in the range `[2, 36]` - found 37")]
fn no_such_radix() {
    let _ = u128::from_str_radix("1", 37);
}

#[test]
#[should_panic(expected = "radix must lie in the range `[2, 36]` - found 1")]
fn no_such_radix_in_64_bits() {
    let _ = u64::from_str_radix("", 1);
}

fn signed(s: &str) -> Option<i128> {
    i128::from_str_radix(s, 16).ok()
}

#[test]
fn refused_signed() {
    assert_eq!(signed("-f"), Some(-15));
}

/// Values that come after their `let`.
fn later(big: bool, n: u32) -> (u32, u32) {
    let (a, b);
    if big {
        a = n * 2;
        b = 1;
    } else {
        a = n;
        b = a + 3;
    }
    (a, b)
}

#[test]
fn a_let_without_a_value() {
    assert_eq!((later(true, 4), later(false, 4)), ((8, 1), (4, 7)));
}

fn turned<T>(f: impl FnOnce() -> T) -> T {
    f()
}

fn nested(n: u32) -> u32 {
    turned(|| if n == 0 { 1 } else { turned(|| n + turned(|| n * 2)) })
}

fn each(items: impl Iterator<Item = u32>, depth: u32) -> u32 {
    let sum = items.sum::<u32>();
    if depth == 0 { sum } else { each([sum, 1].into_iter(), depth - 1) }
}

#[test]
fn a_function_in_its_own_closure() {
    assert_eq!((nested(0), nested(5)), (1, 15));
}

#[test]
fn refused_recursion_over_an_iterator() {
    assert_eq!(each([1, 2].into_iter(), 2), 5);
}
