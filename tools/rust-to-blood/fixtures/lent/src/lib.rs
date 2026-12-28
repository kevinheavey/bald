//! A `&mut` that `let else` takes out of an enum, or that a `match` or `if`
//! chooses. Every write must reach the original, on every way out.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Flags {
    a: u32,
    b: u32,
    c: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    Train(Flags),
    Off,
}

#[derive(Debug, PartialEq, Eq)]
enum Owned {
    List(Vec<u32>),
    Text(String),
}

struct Options {
    mode: Mode,
    seen: [bool; 2],
}

/// The loop is left with `continue`, `break`, `return` and at its end.
fn parse(options: &mut Options, words: &[&str]) -> Result<u32, &'static str> {
    let mut turns = 0;
    for &word in words {
        turns += 1;
        if word == "off" {
            options.mode = Mode::Off;
            continue;
        }
        let Mode::Train(ref mut flags) = options.mode else { return Err("off") };
        let (index, field, value) = match word {
            "a" => (0, &mut flags.a, 1),
            "a2" => (0, &mut flags.a, 2),
            "b" => (1, &mut flags.b, 3),
            "stop" => break,
            _ => return Err("word"),
        };
        if options.seen[index] && *field != value {
            *field = 99;
            return Err("conflict");
        }
        options.seen[index] = true;
        *field = value;
        if value == 3 {
            continue;
        }
        *field += 10;
    }
    Ok(turns)
}

fn start() -> Options {
    Options { mode: Mode::Train(Flags { a: 7, b: 8, c: 9 }), seen: [false; 2] }
}

#[test]
fn writes_reach_the_enum() {
    let mut options = start();
    assert_eq!(parse(&mut options, &["a", "b"]), Ok(2));
    assert_eq!(options.mode, Mode::Train(Flags { a: 11, b: 3, c: 9 }));
    assert_eq!(options.seen, [true, true]);
}

#[test]
fn an_early_return_keeps_the_last_write() {
    let mut options = start();
    assert_eq!(parse(&mut options, &["a", "a2", "b"]), Err("conflict"));
    assert_eq!(options.mode, Mode::Train(Flags { a: 99, b: 8, c: 9 }));
}

#[test]
fn other_ways_out_change_nothing() {
    let mut options = start();
    assert_eq!(parse(&mut options, &["stop", "a"]), Ok(1));
    assert_eq!(parse(&mut options, &["x"]), Err("word"));
    assert_eq!(options.mode, Mode::Train(Flags { a: 7, b: 8, c: 9 }));
    assert_eq!(parse(&mut options, &["off", "a"]), Err("off"));
    assert_eq!(options.mode, Mode::Off);
}

/// The value is moved out, and comes back whichever arm runs.
fn append(value: &mut Owned, n: u32) -> usize {
    let Owned::List(list) = value else { return 1000 };
    list.push(n);
    if n == 0 {
        return list.len();
    }
    list.push(n + 1);
    list.len()
}

#[test]
fn an_owned_value_comes_back() {
    let mut value = Owned::List(vec![5]);
    assert_eq!((append(&mut value, 1), append(&mut value, 0)), (3, 4));
    assert_eq!(value, Owned::List(vec![5, 1, 2, 0]));
    let mut value = Owned::Text("t".into());
    assert_eq!(append(&mut value, 1), 1000);
    assert_eq!(value, Owned::Text("t".into()));
}

fn bump(slot: &mut Option<u32>) -> bool {
    let Some(n) = slot else { return false };
    *n += 1;
    *n *= 2;
    true
}

#[test]
fn an_option_is_changed_in_place() {
    let (mut some, mut none) = (Some(4), None);
    assert!(bump(&mut some) && !bump(&mut none));
    assert_eq!((some, none), (Some(10), None));
}

/// The original can be read again once the chosen `&mut` is out of scope.
fn choose(flags: &mut Flags, first: bool) -> u32 {
    {
        let field = if first { &mut flags.a } else { &mut flags.b };
        *field += 1;
        *field *= 3;
    }
    flags.a * 100 + flags.b
}

#[test]
fn a_chosen_place_is_written() {
    let mut flags = Flags { a: 1, b: 2, c: 3 };
    assert_eq!(choose(&mut flags, true), 602);
    assert_eq!(choose(&mut flags, false), 609);
    assert_eq!(flags, Flags { a: 6, b: 9, c: 3 });
}
