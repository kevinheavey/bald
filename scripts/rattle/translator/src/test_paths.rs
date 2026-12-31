//! In edition 2015, absolute paths start at the crate root. Rattle's
//! test theorem pass instead tries to resolve them as external crates.
pub(crate) mod aliases;
use crate::{graph::Package, resolve::Resolver};
use anyhow::{Context, Result, ensure};
use proc_macro2::{Delimiter, Spacing, TokenStream, TokenTree as T};
use serde_json::{Value, json};
use std::{collections::BTreeSet, fs, path::Path};
use syn::Item;

fn colon(t: &T) -> bool {
    matches!(t,T::Punct(p) if p.as_char()==':')
}

// Include macro transcribers and arguments. Token positions are only
// candidates. Reject observable macro effects in the compiled graph.
fn calls(
    tokens: TokenStream,
    roots: &BTreeSet<String>,
    ranges: &[std::ops::Range<usize>],
    sites: &mut BTreeSet<usize>,
) {
    let ts: Vec<_> = tokens.into_iter().collect();
    for (i, t) in ts.iter().enumerate() {
        if let T::Group(g) = t {
            calls(g.stream(), roots, ranges, sites);
            continue;
        }
        if !matches!(t,T::Punct(p) if p.as_char()==':' && p.spacing()==Spacing::Joint) {
            continue;
        }
        let at = t.span().byte_range().start;
        if !ranges.iter().any(|r| r.contains(&at)) {
            continue;
        }
        let [_, b, T::Ident(name), tail @ ..] = &ts[i..] else { continue };
        if !colon(b) || !roots.contains(&name.to_string()) {
            continue;
        }
        let start = i == 0
            || matches!(&ts[i-1],T::Ident(w) if w=="match"||w=="return")
            || matches!(&ts[i-1],T::Punct(p) if matches!(p.as_char(),','|';'|'='))
            || (i >= 2
                && matches!(&ts[i-2],T::Punct(p) if p.as_char()=='=')
                && matches!(&ts[i-1],T::Punct(p) if p.as_char()=='>'));
        if !start {
            continue;
        }
        let mut rest = tail;
        while let [a, b, T::Ident(_), more @ ..] = rest {
            if !colon(a) || !colon(b) {
                break;
            }
            rest = more;
        }
        if matches!(rest.first(),Some(T::Group(g)) if g.delimiter()==Delimiter::Parenthesis) {
            sites.insert(at);
        }
    }
}

fn positions(text: &str, roots: &BTreeSet<String>) -> Result<BTreeSet<usize>> {
    let mut ranges = vec![];
    for item in syn::parse_file(text)?.items {
        if let Item::Mod(m) = item
            && let Some((brace, _)) = m.content
            && m.attrs
                .iter()
                .any(|a| a.path().is_ident("cfg") && a.parse_args::<syn::Ident>().is_ok_and(|i| i == "test"))
        {
            ranges.push(brace.span.open().byte_range().end..brace.span.close().byte_range().start);
        }
    }
    let mut sites = BTreeSet::new();
    if !ranges.is_empty() {
        calls(text.parse().map_err(|_| anyhow::anyhow!("cannot tokenize test module"))?, roots, &ranges, &mut sites);
    }
    Ok(sites)
}

// rustc also prints the backing allocation of an assertion string.
// Accept a changed allocation only when both byte dumps correspond to
// the precise old/new panic literals already seen at the call site.
fn allocation(header: &str, lines: &mut std::str::Lines<'_>, expected: &str) -> Result<String> {
    let suffix = format!(" (size: {}, align: 1) {{", expected.len());
    let id = header
        .strip_suffix(&suffix)
        .and_then(|s| s.strip_prefix("alloc"))
        .filter(|s| s.parse::<usize>().is_ok())
        .context("unexpected test MIR allocation")?;
    let mut bytes = vec![];
    for line in lines {
        if line == "}" {
            ensure!(bytes == expected.as_bytes(), "test MIR constant differs from panic text");
            return Ok(id.into());
        }
        let data = line.split('│').nth(1).context("missing test MIR byte dump")?;
        for byte in data.split_whitespace() {
            bytes.push(u8::from_str_radix(byte, 16)?)
        }
    }
    anyhow::bail!("unterminated test MIR allocation")
}

fn check(before: &str, after: &str) -> Result<usize> {
    let mut diagnostics = 0;
    let mut pending = std::collections::VecDeque::new();
    let mut left = before.lines();
    let mut right = after.lines();
    while let Some(old) = left.next() {
        let new = right.next().context("missing test MIR")?;
        if old == new {
            continue;
        }
        if old.starts_with("alloc") {
            let (a, b): (String, String) = pending.pop_front().context("unexpected test MIR data change")?;
            ensure!(allocation(old, &mut left, &a)? == allocation(new, &mut right, &b)?, "test MIR allocation moved");
            continue;
        }
        let prefix = " = core::panicking::panic(const ";
        let message = old
            .split_once(prefix)
            .and_then(|(_, s)| s.rsplit_once(") -> "))
            .map(|(s, _)| s)
            .context("test MIR changed outside panic text")?;
        let literal = syn::parse_str::<syn::LitStr>(message)?.value();
        let start = "assertion failed: ::";
        let replacement = "assertion failed: crate::";
        ensure!(
            literal.starts_with(start) && old.replacen(start, replacement, 1) == new,
            "test MIR changed outside root spelling"
        );
        let revised = literal.replacen(start, replacement, 1);
        pending.push_back((literal, revised));
        diagnostics += 1;
    }
    ensure!(right.next().is_none() && pending.is_empty(), "unmatched test MIR data");
    Ok(diagnostics)
}

pub fn apply(src: &Path, id: &str, p: &Package, resolver: &Resolver<'_>) -> Result<Option<Value>> {
    ensure!(p.edition == "2015", "root calls require Rust 2015");
    let roots = syn::parse_file(&fs::read_to_string(src.join("lib.rs"))?)?
        .items
        .into_iter()
        .filter_map(|item| match item {
            Item::Fn(f) => Some(f.sig.ident.to_string()),
            Item::Mod(m) => Some(m.ident.to_string()),
            _ => None,
        })
        .collect();
    let mut paths = vec![];
    crate::specialize::files(src, &mut paths)?;
    paths.sort();
    let mut edits = vec![];
    let mut planned = vec![];
    for path in paths {
        let text = fs::read_to_string(&path)?;
        let sites = positions(&text, &roots)?;
        if !sites.is_empty() {
            planned.push((path, text, sites));
        }
    }
    if planned.is_empty() {
        return Ok(None);
    }
    let library = resolver.mir_mode(id, p, src, false)?;
    let tests = resolver.mir_mode(id, p, src, true)?;
    for (path, mut text, sites) in planned {
        edits.push(json!({"file":path.strip_prefix(src)?,"bytes":sites}));
        for at in sites.into_iter().rev() {
            ensure!(text.get(at..).is_some_and(|t| t.starts_with("::")), "unexpected root path location");
            text.insert_str(at, "crate");
        }
        fs::write(path, text)?;
    }
    ensure!(!edits.is_empty(), "no Rust 2015 test root calls");
    ensure!(library == resolver.mir_mode(id, p, src, false)?, "library MIR changed");
    let diagnostics = check(&tests, &resolver.mir_mode(id, p, src, true)?)?;
    Ok(Some(
        json!({"limit":"Assertion failure messages can include the crate:: qualifier.","rule":"Rust 2015 test root calls","classification":"experimental","edits":edits,
 "assertion_diagnostics_changed":diagnostics,"verification":"Identical rustc library MIR and test MIR except assertion panic spelling."}),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::Graph;

    #[test]
    fn local_targets_survive_shadowing_and_only_truly_empty_globs_are_removed() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let src = temp.path().join("src");
        fs::create_dir(&src)?;
        let input = r#"#![no_std]
#![deny(warnings)]
pub type Base=i8;
pub struct Number(pub u16);
pub use empty::*;
mod empty {}
pub use exported::*;
mod exported { pub type Active=usize; }
pub mod nested {
    pub type Base=u32;
    pub type A=::Base; pub type B=::Number;
    pub type External=::core::ffi::c_void;
    pub fn check(_:A,_:B) -> i8 { -128 }
}
pub fn go()->i8 { nested::check(-3,Number(5)) }
"#;
        fs::write(src.join("lib.rs"), input)?;
        let p = Package { src, edition: "2015".into(), ..Default::default() };
        let g = Graph::new();
        let r = Resolver::new(&g)?;
        let (label, changes) = crate::emit::generate(temp.path(), "names", &p, &std::collections::BTreeMap::new(), &r)?;
        let file = temp.path().join(label.trim_start_matches("//")).join("src/lib.rs");
        let result = fs::read_to_string(file)?;
        assert!(result.contains("A=crate::Base; pub type B=crate::Number;"));
        assert!(result.contains("External=::core::ffi::c_void"));
        assert!(result.contains("pub use exported::*;") && !result.contains("pub use empty::*;"));
        let aliases = changes.iter().find(|e| e["rule"] == "Rust 2015 local type paths").unwrap();
        assert_eq!(aliases["edits"].as_array().unwrap().len(), 3);
        assert_eq!(aliases["rust_mir_sha256"].as_array().unwrap().len(), 2);
        assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, input);
        Ok(())
    }

    #[test]
    fn test_calls_and_observable_macro_input() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let src = dir.path();
        let p = Package { edition: "2015".into(), src: src.into(), ..Default::default() };
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let input = r#"
pub fn f()->u8 { 1 }
pub fn other()->u8 { ::f() }
#[cfg(test)]
mod checks {
    macro_rules! read { () => { ::f() } }
    #[test] fn check() {
        let _ = "::f()";
        let _ = super::f();
        assert_eq!(read!(),::f());
        assert!(::f() > 0);
    }
}
"#;
        let path = src.join("lib.rs");
        fs::write(&path, input)?;
        let report = apply(src, "example", &p, &resolver)?.unwrap();
        assert_eq!(report["edits"][0]["bytes"].as_array().unwrap().len(), 3);
        assert_eq!(report["assertion_diagnostics_changed"], 1);
        let output = fs::read_to_string(&path)?;
        assert!(output.contains("other()->u8 { ::f() }"));
        assert!(output.contains("\"::f()\""));
        fs::write(&path, input.replace("assert!(::f() > 0);", r#"assert_eq!(stringify!(::f()),"::f()");"#))?;
        let err = apply(src, "example", &p, &resolver).unwrap_err();
        assert!(err.to_string().contains("test MIR"), "{err}");
        Ok(())
    }
}
