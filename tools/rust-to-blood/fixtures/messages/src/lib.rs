//! `fmt::Arguments` that is given away: a text that is already written.
use std::fmt::{Arguments, Write};

#[derive(Default)]
pub struct Log {
    lines: Vec<String>,
}

impl Log {
    fn warn(&mut self, what: Arguments<'_>) {
        self.emit(true, what);
    }

    fn emit(&mut self, warning: bool, what: Arguments<'_>) {
        let kind = if warning { "warning" } else { "note" };
        self.lines.push(format!("{kind}: {what}"));
    }
}

fn entry(name: &[u8], warn: impl FnOnce(Arguments<'_>)) -> u64 {
    if name.is_empty() {
        return 0;
    }
    if let Ok(n) = std::str::from_utf8(name).unwrap().parse() {
        return n;
    }
    warn(format_args!("no entry `{}`", String::from_utf8_lossy(name)));
    1
}

fn all(names: &[&str], mut out: impl FnMut(Arguments<'_>)) {
    for (i, name) in names.iter().enumerate() {
        if name.starts_with('-') {
            out(format_args!("option"));
        } else {
            out(format_args!("{i}: {name:>4} {:?}", name));
        }
    }
}

fn append(out: &mut String, what: Arguments<'_>) {
    out.write_fmt(what).unwrap();
    write!(out, "[{what:?}]").unwrap();
}

#[test]
fn logs() {
    let mut log = Log::default();
    let n = 3;
    log.warn(format_args!("{n} of {}", n + 1));
    log.emit(false, format_args!("plain"));
    let kept = format!("a {}", "b");
    log.warn(format_args!("{kept}"));
    assert_eq!(log.lines, ["warning: 3 of 4", "note: plain", "warning: a b"]);
}

#[test]
fn closures() {
    let mut seen = Vec::new();
    assert_eq!(entry(b"start", |what| seen.push(what.to_string())), 1);
    assert_eq!(entry(b"12", |what| panic!("{what}")), 12);
    assert_eq!(entry(b"", |_| panic!("nothing to say")), 0);
    all(&["ab", "-x"], |line| seen.push(format!("<{line}>")));
    assert_eq!(seen, ["no entry `start`", "<0:   ab \"ab\">", "<option>"]);
}

#[test]
fn written() {
    let mut out = String::new();
    append(&mut out, format_args!("{:03}", 7));
    append(&mut out, format_args!("{}", "\"q\""));
    assert_eq!(out, "007[007]\"q\"[\"q\"]");
}

pub fn padded(what: Arguments<'_>) -> String {
    format!("{what:>20}")
}
