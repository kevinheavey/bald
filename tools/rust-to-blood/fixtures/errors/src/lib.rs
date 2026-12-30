//! What `anyhow::Error` shows and finds, for each way to make one.
use anyhow::{Context, Result, anyhow, bail, ensure};
use std::error::Error as StdError;
use std::fmt;

#[derive(Debug, PartialEq)]
struct Mine(u8);

impl fmt::Display for Mine {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "mine {}\nline2", self.0)
    }
}

impl StdError for Mine {}

/// It holds an error, and leaves that one out of its sources.
struct Marked {
    kind: u8,
    inner: anyhow::Error,
}

impl fmt::Display for Marked {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if f.alternate() { write!(f, "{:#}", self.inner) } else { fmt::Display::fmt(&self.inner, f) }
    }
}

impl fmt::Debug for Marked {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.inner, f)
    }
}

impl StdError for Marked {
    fn source(&self) -> Option<&(dyn StdError + 'static)> {
        let inner: &(dyn StdError + 'static) = self.inner.as_ref();
        inner.source()
    }
}

fn kind_of(cause: &(dyn StdError + 'static)) -> Option<u8> {
    cause.downcast_ref::<Marked>().map(|m| m.kind)
}

fn mark(kind: u8, inner: anyhow::Error) -> anyhow::Error {
    if inner.chain().find_map(kind_of).is_some() {
        return inner;
    }
    anyhow::Error::new(Marked { kind, inner })
}

fn check(x: u8) -> Result<u8> {
    ensure!(x > 2, "small {x}");
    if x > 5 {
        bail!("big");
    }
    Ok(x)
}

fn all(e: &anyhow::Error) -> String {
    format!("{e}|{e:#}|{e:?}|{e:>40}|{}", e.chain().count())
}

/// Whether it finds a `&str`, a `String` and a `Mine`.
fn finds(e: &anyhow::Error) -> (bool, bool, bool) {
    (e.downcast_ref::<&str>().is_some(), e.downcast_ref::<String>().is_some(), e.is::<Mine>())
}

#[test]
fn messages() {
    let x = 7;
    assert_eq!(check(4).unwrap(), 4);
    assert_eq!(all(&check(1).unwrap_err()), "small 1|small 1|small 1|small 1|1");
    assert_eq!(finds(&check(1).unwrap_err()), (false, true, false));
    assert_eq!(finds(&check(9).unwrap_err()), (true, false, false));
    assert_eq!(finds(&anyhow!("brace {{}}")), (true, false, false));
    assert_eq!(anyhow!("brace {{}}").to_string(), "brace {}");
    assert_eq!(finds(&anyhow!("{}", "lit")), (false, true, false));
    assert_eq!(finds(&anyhow!(format!("a{x}"))), (false, true, false));
    assert_eq!(finds(&anyhow!(Mine(3))), (false, false, true));
    assert_eq!(finds(&anyhow::Error::msg("m")), (true, false, false));
}

#[test]
fn contexts() {
    let x = 7;
    let e = anyhow::Error::new(Mine(4)).context("c1").context(format!("c2 {x}"));
    assert_eq!(
        all(&e),
        "c2 7|c2 7: c1: mine 4\nline2|c2 7\n\nCaused by:\n    0: c1\n    1: mine 4\n       line2|c2 7|3"
    );
    assert_eq!(finds(&e), (true, true, true));
    assert_eq!(e.root_cause().to_string(), "mine 4\nline2");
    assert_eq!(e.downcast_ref::<Mine>(), Some(&Mine(4)));
    let e = check(1).context("again\nline").unwrap_err();
    assert_eq!(all(&e), "again\nline|again\nline: small 1|again\nline\n\nCaused by:\n    small 1|again\nline|2");
    assert_eq!("q".parse::<u8>().context("ctx").unwrap_err().root_cause().to_string(), "invalid digit found in string");
    assert_eq!(None::<u8>.context("none").unwrap_err().to_string(), "none");
    assert_eq!(None::<u8>.with_context(|| format!("w{x}")).unwrap_err().to_string(), "w7");
}

#[test]
fn a_context_runs_only_for_an_error() {
    let mut runs = 0;
    let good = check(3).with_context(|| {
        runs += 1;
        "never"
    });
    assert_eq!((good.unwrap(), runs), (3, 0));
}

#[test]
fn links() {
    let e = anyhow::Error::new(Mine(2)).context(Mine(8));
    // A context is no error by itself.
    let found: Vec<bool> = e.chain().map(|c| c.downcast_ref::<Mine>().is_some()).collect();
    assert_eq!(found, [false, true]);
    assert_eq!(e.downcast_ref::<Mine>(), Some(&Mine(8)));
}

#[test]
fn markers() {
    let inner = mark(3, anyhow!("a").context("b"));
    assert_eq!(all(&inner), "b|b: a|b\n\nCaused by:\n    a|b|2");
    let outer = mark(5, inner.context("c"));
    assert_eq!(format!("{outer:#}"), "c: b: a");
    assert_eq!(outer.chain().find_map(kind_of), Some(3));
    // A source is not what the error is.
    let e = mark(1, anyhow::Error::new(Mine(1)).context("top"));
    assert!(!e.is::<Mine>());
    assert_eq!(e.chain().filter(|c| c.is::<Mine>()).count(), 1);
}

fn converts(text: &str) -> Result<u8> {
    let n: u8 = text.parse()?;
    if n == 1 {
        Err(Mine(n))?;
    }
    check(n)
}

#[test]
fn question_marks() {
    assert_eq!(converts("x").unwrap_err().to_string(), "invalid digit found in string");
    assert!(converts("1").unwrap_err().is::<Mine>());
    assert_eq!(converts("9").unwrap_err().to_string(), "big");
    assert_eq!(converts("4").unwrap(), 4);
}

fn fits(x: u8) -> std::result::Result<u8, &'static str> {
    if x > 9 { Err("too big") } else { Ok(x) }
}

#[test]
fn messages_from_a_function() {
    let e = fits(10).map_err(anyhow::Error::msg).unwrap_err();
    assert_eq!((e.to_string(), e.is::<&str>(), e.is::<String>()), ("too big".to_owned(), true, false));
    let e = fits(12).map_err(|e| format!("{e}!")).map_err(anyhow::Error::msg).unwrap_err();
    assert_eq!((e.to_string(), e.is::<&str>(), e.is::<String>()), ("too big!".to_owned(), false, true));
    assert_eq!(fits(9).map_err(anyhow::Error::msg).unwrap(), 9);
}

#[test]
#[should_panic(expected = "called `Result::unwrap()` on an `Err` value: top\n\nCaused by:\n    small 0")]
fn unwraps() {
    check(0).context("top").unwrap();
}

/// An error that names what is wrong with a text of the program.
#[derive(Debug)]
struct Named {
    field: &'static str,
}

impl fmt::Display for Named {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} is too big", self.field)
    }
}

impl StdError for Named {}

fn halved(x: u64, field: &'static str) -> std::result::Result<u8, Named> {
    u8::try_from(x / 2).map_err(|_| Named { field })
}

fn sum(x: u64, y: u64) -> Result<u64> {
    let first = halved(x, "x")?;
    Ok(u64::from(first) + u64::from(halved(y, "y").context("second")?))
}

#[test]
fn errors_with_references() {
    assert_eq!(sum(2, 4).unwrap(), 3);
    let e = sum(1000, 1).unwrap_err();
    assert_eq!((e.to_string(), e.is::<Named>(), e.is::<Mine>()), ("x is too big".to_owned(), true, false));
    let e = sum(1, 1000).unwrap_err();
    assert_eq!((format!("{e:#}"), e.is::<Named>()), ("second: y is too big".to_owned(), true));
    let e: Result<()> = Err(anyhow::Error::new(Named { field: "z" }));
    assert_eq!(e.unwrap_err().chain().count(), 1);
}
