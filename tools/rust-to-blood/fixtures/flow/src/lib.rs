//! `ControlFlow` as a value.
use std::ops::ControlFlow;

#[derive(Debug, Default)]
pub struct Args<'a> {
    names: Vec<&'a str>,
    size: Option<u32>,
}

fn parse<'a>(argv: &[&'a str]) -> Result<ControlFlow<String, Args<'a>>, String> {
    let mut args = Args::default();
    for &arg in argv {
        match arg.strip_prefix("--") {
            Some("version") => return Ok(ControlFlow::Break(format!("version of {}", argv.len()))),
            Some(size) => args.size = Some(size.parse().map_err(|e| format!("{size}: {e}"))?),
            None => args.names.push(arg),
        }
    }
    Ok(ControlFlow::Continue(args))
}

fn number(n: i32, seen: &mut Vec<i32>) -> ControlFlow<(), i32> {
    if n < 0 {
        return ControlFlow::Break(());
    }
    seen.push(n);
    ControlFlow::Continue(n * 2)
}

fn all(list: &[i32], seen: &mut Vec<i32>) -> ControlFlow<()> {
    for &n in list {
        let twice = number(n, seen)?;
        seen.push(twice);
    }
    ControlFlow::Continue(())
}

fn text(n: u8) -> ControlFlow<String, u8> {
    if n > 1 { ControlFlow::Break("big".repeat(n.into())) } else { ControlFlow::Continue(n) }
}

fn both(a: u8, b: u8) -> ControlFlow<String> {
    let sum = text(a)? + text(b)?;
    text(sum)?;
    ControlFlow::Continue(())
}

#[test]
fn values() {
    let ControlFlow::Continue(args) = parse(&["a", "--12", "b"]).unwrap() else { panic!("nothing to print") };
    assert_eq!((args.names, args.size), (vec!["a", "b"], Some(12)));
    match parse(&["--version", "b"]) {
        Ok(ControlFlow::Break(text)) => assert_eq!(text, "version of 2"),
        other => panic!("{:?}", other.is_ok()),
    }
    assert_eq!(parse(&["--x"]).err().as_deref(), Some("x: invalid digit found in string"));
}

#[test]
fn asked() {
    let mut seen = Vec::new();
    assert!(all(&[1, 2], &mut seen) == ControlFlow::Continue(()));
    assert!(matches!(all(&[3, -1, 4], &mut seen), ControlFlow::Break(())));
    assert_eq!(seen, [1, 2, 2, 4, 3, 6]);
    assert!(both(0, 1).is_continue() && both(0, 2).is_break());
    assert_eq!(
        (text(1).continue_value(), text(2).continue_value(), text(2).break_value()),
        (Some(1), None, Some("bigbig".into()))
    );
    assert_eq!(parse(&["c"]).unwrap().continue_value().unwrap().names, ["c"]);
    let ControlFlow::Break(found) = both(1, 1) else { return };
    assert_eq!(found, "bigbig");
}

/// The second part of the condition needs statements before it.
fn read_until<'a>(files: &[&'a str], seen: &mut Vec<&'a str>, name: &str) -> Option<usize> {
    let mut read = 0;
    while !seen.contains(&name)
        && let Some(mut file) = files.get(read).copied()
    {
        while let Some((first, rest)) = file.split_once(' ') {
            seen.push(first);
            file = rest;
        }
        seen.push(file);
        read += 1;
    }
    seen.iter().position(|own| *own == name)
}

#[test]
fn a_changing_part_of_a_condition() {
    let files = ["a b", "c", "d e"];
    let mut seen = Vec::new();
    assert_eq!(read_until(&files, &mut seen, "c"), Some(2));
    assert_eq!(seen, ["a", "b", "c"]);
    assert_eq!(read_until(&files, &mut seen, "x"), None);
    assert_eq!(seen.len(), 8);
}
