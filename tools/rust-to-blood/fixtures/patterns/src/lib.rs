//! `aho_corasick`, and what stands around it in a crate of name patterns.
#![allow(clippy::or_fun_call)]
use aho_corasick::AhoCorasick;
use bstr::{BStr, BString, ByteSlice};
use std::borrow::Cow;
use std::fmt;

fn ends(runs: &[&[u8]], text: &[u8]) -> Vec<(usize, usize)> {
    let search = AhoCorasick::new(runs).ok().unwrap();
    search.find_overlapping_iter(text).map(|found| (found.pattern().as_usize(), found.end())).collect()
}

/// Every match, by the definition: where it ends, then the longest, then the first given.
fn by_hand(runs: &[&[u8]], text: &[u8]) -> Vec<(usize, usize)> {
    let mut all = Vec::new();
    for end in 0..=text.len() {
        let mut here: Vec<_> = (0..runs.len()).filter(|&i| text[..end].ends_with(runs[i])).collect();
        here.sort_by_key(|&i| (usize::MAX - runs[i].len(), i));
        all.extend(here.into_iter().map(|i| (i, end)));
    }
    all
}

#[test]
fn overlapping() {
    let runs: [&[u8]; 7] = [b"he", b"she", b"his", b"hers", b"e", b"he", b"\xff\x00"];
    for text in [&b"ushers"[..], b"", b"hhhe", b"she\xff\x00his\xff", b"xyz"] {
        assert_eq!(ends(&runs, text), by_hand(&runs, text));
    }
    assert_eq!(ends(&runs, b"ushers"), [(1, 4), (0, 4), (5, 4), (4, 4), (3, 6)]);
    assert_eq!(ends(&[], b"abc"), []);
    assert_eq!(ends(&[b"a", b""], b"ba"), [(1, 0), (1, 1), (0, 2), (1, 2)]);
}

#[test]
fn many_runs() {
    let mut x = 7u32;
    let mut next = || {
        x = x.wrapping_mul(1_103_515_245).wrapping_add(12_345);
        b'a' + (x >> 16) as u8 % 3
    };
    let runs: Vec<Vec<u8>> = (0..150).map(|i| (0..1 + i % 7).map(|_| next()).collect()).collect();
    let text: Vec<u8> = (0..400).map(|_| next()).collect();
    let runs: Vec<&[u8]> = runs.iter().map(|r| r.as_slice()).collect();
    assert_eq!(ends(&runs, &text), by_hand(&runs, &text));
}

struct Index<'a> {
    runs: AhoCorasick,
    names: Vec<Vec<&'a Name>>,
}

impl<'a> Index<'a> {
    fn take(names: &mut Vec<&'a Name>) -> Option<Self> {
        let mut runs = Vec::new();
        let mut found: Vec<Vec<&Name>> = Vec::new();
        for name in names.iter().copied() {
            let run = longest(&name.0);
            if run.len() > 1 {
                runs.push(run);
                found.push(vec![name]);
            }
        }
        let runs = AhoCorasick::new(runs).ok()?;
        names.retain(|name| longest(&name.0).len() < 2);
        Some(Self { runs, names: found })
    }

    fn matches(&self, text: &[u8]) -> bool {
        let mut tried = Vec::new();
        self.runs.find_overlapping_iter(text).any(|found| {
            let run = found.pattern().as_usize();
            if tried.contains(&run) {
                return false;
            }
            tried.push(run);
            self.names[run].iter().any(|name| name.0.len() < text.len())
        })
    }
}

fn longest(name: &[u8]) -> &[u8] {
    let end = name.iter().position(|b| matches!(b, b'[')).unwrap_or(name.len());
    name[..end].split(|b| matches!(b, b'*' | b'?')).max_by_key(|run| run.len()).unwrap_or_default()
}

#[test]
fn indexed() {
    let names = [Name(b"*abc?d".to_vec()), Name(b"a*".to_vec()), Name(b"xy*z[qqqq]".to_vec())];
    looks_in(&names);
    assert_eq!(longest(b""), b"");
}

fn looks_in(names: &[Name]) {
    let mut left: Vec<_> = names.iter().collect();
    let index = Index::take(&mut left).unwrap();
    assert_eq!(left.len(), 1);
    assert!(index.matches(b"--abc--") && !index.matches(b"abc") && !index.matches(b"xqqqq-------------"));
}

#[derive(Clone, PartialEq, Debug)]
struct Name(Vec<u8>);

impl std::ops::Deref for Name {
    type Target = str;
    fn deref(&self) -> &str {
        std::str::from_utf8(&self.0).expect("a name is a text")
    }
}

#[derive(Clone, PartialEq, Debug)]
struct Raw {
    bytes: Vec<u8>,
    exact: bool,
    shown: String,
}

#[derive(Clone, PartialEq, Debug)]
enum Pattern {
    Raw(Box<Raw>),
    Exact(Name),
    Prefix(String),
    Any,
}

impl Pattern {
    fn into_exact(self) -> Result<Vec<u8>, Self> {
        match self {
            Pattern::Exact(name) => Ok(name.0),
            Pattern::Raw(raw) if raw.exact => Ok(raw.bytes),
            Pattern::Raw(_) | Pattern::Prefix(_) | Pattern::Any => Err(self),
        }
    }
    fn exact(&self) -> Option<&[u8]> {
        match self {
            Self::Exact(name) => Some(&name.0),
            Self::Raw(raw) if raw.exact => Some(&raw.bytes),
            Self::Raw(_) | Self::Prefix(_) | Self::Any => None,
        }
    }
    fn is_wildcard(&self) -> bool {
        self.exact().is_none()
    }
    fn text(&self) -> &str {
        match self {
            Pattern::Exact(name) => name,
            Pattern::Prefix(text) => text,
            Pattern::Raw(raw) => &raw.shown,
            Pattern::Any => "*",
        }
    }
    fn expression(&self) -> Cow<'_, str> {
        match self {
            Pattern::Prefix(text) => format!("{text}*").into(),
            Pattern::Raw(_) | Pattern::Exact(_) | Pattern::Any => self.text().into(),
        }
    }
}

#[test]
fn kinds() {
    let raw = |exact| Pattern::Raw(Box::new(Raw { bytes: b"a\xff".to_vec(), exact, shown: "a?".into() }));
    let all = [raw(true), raw(false), Pattern::Exact(Name(b"main".to_vec())), Pattern::Prefix("_Z".into()), Pattern::Any];
    let texts: Vec<_> = all.iter().map(|p| format!("{} {} {}", p.text(), p.expression(), p.is_wildcard())).collect();
    assert_eq!(texts, ["a? a? false", "a? a? true", "main main false", "_Z _Z* true", "* * true"]);
    assert_eq!(all[0].clone().into_exact(), Ok(b"a\xff".to_vec()));
    assert_eq!(all[1].clone().into_exact(), Err(raw(false)));
    assert_eq!(all[2].clone().into_exact(), Ok(b"main".to_vec()));
    assert_eq!(all[4].clone().into_exact(), Err(Pattern::Any));
}

fn doubled(bytes: &[u8]) -> Result<Option<Vec<u8>>, &'static str> {
    if bytes.last() == Some(&b'\\') {
        return Err("a stray backslash");
    }
    if !bytes.contains(&b'\\') {
        return Ok(None);
    }
    let literal = |out: &mut Vec<u8>, part: &[u8]| {
        for &byte in part {
            out.extend_from_slice(if byte == b'\\' { b"\\\\" } else { std::slice::from_ref(&byte) });
        }
    };
    let mut out = Vec::with_capacity(bytes.len() * 2);
    literal(&mut out, &bytes[..1]);
    literal(&mut out, &bytes[1..]);
    Ok(Some(out))
}

fn parse(bytes: Vec<u8>) -> Result<Name, &'static str> {
    Ok(Name(doubled(&bytes)?.unwrap_or(bytes)))
}

fn parse_twice(mut bytes: Vec<u8>, twice: bool) -> Result<Name, &'static str> {
    if twice {
        bytes = doubled(&bytes)?.unwrap_or(bytes);
    }
    parse(bytes)
}

#[test]
fn errors() {
    assert_eq!(parse(b"a\\b".to_vec()), Ok(Name(b"a\\\\b".to_vec())));
    assert_eq!(parse(b"ab".to_vec()), Ok(Name(b"ab".to_vec())));
    assert_eq!(parse(b"ab\\".to_vec()), Err("a stray backslash"));
    assert_eq!(parse_twice(b"a\\b".to_vec(), true), Ok(Name(b"a\\\\\\\\b".to_vec())));
    assert_eq!(parse_twice(b"a\\b".to_vec(), false), Ok(Name(b"a\\\\b".to_vec())));
    assert_eq!(parse_twice(b"\\".to_vec(), true), Err("a stray backslash"));
}

struct Shown<'a>(&'a [u8]);

impl fmt::Display for Shown<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&String::from_utf8_lossy(self.0), f)
    }
}

impl fmt::Debug for Shown<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(BStr::new(self.0), f)
    }
}

#[test]
fn formats() {
    assert_eq!(format!("[{}] [{:>4}] [{:.1}]", Shown(b"a\xff"), Shown(b"ab"), Shown(b"ab")), "[a\u{fffd}] [  ab] [a]");
    assert_eq!(format!("{:?} {:9?}", Shown(b"a\xff\""), Shown(b"b")), "\"a\\xff\\\"\" \"b\"");
}

#[test]
fn both_ends() {
    let pieces = |text: &[u8]| {
        let mut pieces = text.split(|&b| b == b'*');
        let first = pieces.next().unwrap_or_default().len();
        let last = pieces.next_back().unwrap_or_default().len();
        (first, last, pieces.filter(|p| !p.is_empty()).map(|p| p.len()).collect::<Vec<_>>())
    };
    assert_eq!(pieces(b"ab*c**def*g"), (2, 1, vec![1, 3]));
    assert_eq!(pieces(b"ab*"), (2, 0, vec![]));
    assert_eq!(pieces(b"ab"), (2, 0, vec![]));
    assert_eq!(pieces(b""), (0, 0, vec![]));
    let mut back = b"a,b,,c".rsplit(|&b| b == b',');
    assert_eq!((back.next_back(), back.next(), back.next()), (Some(&b"a"[..]), Some(&b"c"[..]), Some(&b""[..])));
    assert_eq!((back.next(), back.next(), back.next_back()), (Some(&b"b"[..]), None, None));
}

fn noted(log: &mut Vec<u8>, note: u8, x: Option<u8>) -> Option<u8> {
    log.push(note);
    x
}

#[test]
fn order_of_defaults() {
    let mut log = Vec::new();
    let mut other = Vec::new();
    let x = noted(&mut log, 1, None).unwrap_or(noted(&mut other, 2, Some(5)).unwrap_or(0));
    assert_eq!((x, log, other), (5, vec![1], vec![2]));
    let mut numbers = [3u8, 4].iter();
    let mut take = || numbers.next().copied();
    // The value is asked for before the default.
    let a = take().unwrap_or(take().unwrap_or(9));
    let b = take().or(take());
    assert_eq!((a, b), (3, None));
}

#[derive(Clone, PartialEq, Debug)]
enum Token {
    Open,
    Word(BString),
    Pair(u32, u32),
}

/// Each word without its dots, in its place. Stops at an empty one.
fn undotted(tokens: &mut [Token]) -> usize {
    let mut seen = 0;
    for token in tokens {
        let Token::Word(word) = token else { continue };
        if word.is_empty() {
            return seen;
        }
        seen += 1;
        if word.find(b".").is_none() && word.find(b",").is_none() {
            continue;
        }
        let mut output = Vec::new();
        for &byte in word.as_slice() {
            if byte != b'.' && byte != b',' {
                output.push(byte);
            }
        }
        *word = output.into();
    }
    seen
}

#[test]
fn words_in_a_list() {
    let word = |text: &str| Token::Word(text.into());
    let mut tokens = [word("a.b"), Token::Open, word("ab"), Token::Pair(1, 2), word("..c,."), word(""), word("d.")];
    assert_eq!(undotted(&mut tokens), 3);
    let wanted = [word("ab"), Token::Open, word("ab"), Token::Pair(1, 2), word("c"), word(""), word("d.")];
    assert_eq!(tokens, wanted);
}

/// `1.2` as one number.
fn version(text: &str) -> Option<u32> {
    let mut parts = text.split('.');
    let major = parts.next()?.parse::<u32>().ok().filter(|&n| n < 10)?;
    let minor = parts.next().unwrap_or("7").parse::<u32>().ok().filter(|&n| n < 10)?;
    parts.next().is_none().then_some(major * 10 + minor)
}

#[test]
fn versions() {
    let all = ["1.2", "3", "1.x", "", "1.2.3", "11.1", "4."].map(version);
    assert_eq!(all, [Some(12), Some(37), None, None, None, None, None]);
}

impl Token {
    fn word(&self) -> Option<&BString> {
        if let Token::Word(word) = self { Some(word) } else { None }
    }
}

fn long_word(token: &Token) -> (BString, usize) {
    if let Some(word) = token.word()
        && word.len() > 2
    {
        return (word.clone(), word.len());
    }
    (BString::default(), 0)
}

#[test]
fn copied_out() {
    assert_eq!(long_word(&Token::Word("abc".into())), ("abc".into(), 3));
    assert_eq!(long_word(&Token::Word("ab".into())), ("".into(), 0));
    assert_eq!(long_word(&Token::Open).1, 0);
}

#[test]
fn searches() {
    let (text, part) = (BString::from("a==b==c"), String::from("=="));
    assert_eq!((text.find(b"=="), text.rfind(b"=="), text.find(b"=c="), text.rfind(b"d")), (Some(1), Some(4), None, None));
    assert_eq!((text.find(&part), text[2..].find(&part[..]), text.as_slice().rfind(&part)), (Some(1), Some(2), Some(4)));
    assert_eq!((text.find(b""), text.rfind(b""), b"".find(b""), b"".rfind(b"a")), (Some(0), Some(7), Some(0), None));
    assert_eq!((text.find_byte(b'='), text.rfind_byte(b'='), text.find_byte(b'x')), (Some(1), Some(5), None));
    assert!(text.contains_str("b=") && !text.contains_str("c=") && text.contains_str(""));
}
