//! Target predicates in macro_rules transcribers. A literal parameter may
//! occupy one whole predicate. It cannot select the key or value to rewrite.
use super::{Edits, Keys, attribute, mentions, replace, scan};
use anyhow::{Context, Result, bail, ensure};
use proc_macro2::{Group, TokenStream, TokenTree as T};
use std::collections::{BTreeMap, BTreeSet};
use syn::{Expr, Token, parse::Parser, visit::Visit};

pub(super) struct Definitions<'a> {
    pub(super) source: &'a str,
    pub(super) changed: &'a mut Vec<Change>,
}

pub(super) struct Change {
    name: String,
    before: String,
    after: String,
}

// A single empty matcher and an item transcriber. A captured token or a
// second arm needs a separate analysis of all possible invocations.
pub(super) fn fixed_items(item: &syn::ItemMacro) -> Option<(Group, Group, syn::File)> {
    if !item.mac.path.is_ident("macro_rules")
        || !item.attrs.is_empty()
        || item.ident.is_none()
        || !matches!(item.mac.delimiter, syn::MacroDelimiter::Brace(_))
    {
        return None;
    }
    let mut arm = item.mac.tokens.clone().into_iter().collect::<Vec<_>>();
    if matches!(arm.last(), Some(T::Punct(p)) if p.as_char() == ';') {
        arm.pop();
    }
    let [T::Group(args), T::Punct(a), T::Punct(b), T::Group(body)] = arm.as_slice() else {
        return None;
    };
    if !args.stream().is_empty()
        || a.as_char() != '='
        || b.as_char() != '>'
        || body.delimiter() != proc_macro2::Delimiter::Brace
    {
        return None;
    }
    let syntax = syn::parse2::<syn::File>(body.stream()).ok()?;
    if !syntax.attrs.is_empty() {
        return None;
    }
    let mut group = Group::new(proc_macro2::Delimiter::Brace, item.mac.tokens.clone());
    group.set_span(item.mac.delimiter.span().join());
    Some((group, args.clone(), syntax))
}

struct Binding {
    fragment: String,
    list: bool,
}

fn arguments(pattern: &Group) -> Result<BTreeMap<String, Binding>> {
    let mut bindings = BTreeMap::new();
    let pattern = pattern.stream().into_iter().collect::<Vec<_>>();
    let mut rest = pattern.as_slice();
    while let Some((first, tail)) = rest.split_first() {
        if matches!(first, T::Punct(p) if p.as_char() == '$') {
            // A nonempty comma-separated list of identifiers. In particular
            // no captured token tree can contribute part of an attribute.
            let (name, fragment, list, next) = match tail {
                [T::Ident(name), T::Punct(colon), T::Ident(fragment), next @ ..] if colon.as_char() == ':' => {
                    (name.clone(), fragment.clone(), false, next)
                }
                [T::Group(group), T::Punct(comma), T::Punct(count), next @ ..]
                    if comma.as_char() == ',' && count.as_char() == '+' =>
                {
                    let fields = group.stream().into_iter().collect::<Vec<_>>();
                    let [T::Punct(d), T::Ident(name), T::Punct(colon), T::Ident(fragment)] = fields.as_slice() else {
                        bail!("repeated or unknown cfg macro matcher");
                    };
                    ensure!(
                        d.as_char() == '$' && colon.as_char() == ':' && fragment == "ident",
                        "repeated or unknown cfg macro matcher"
                    );
                    (name.clone(), fragment.clone(), true, next)
                }
                _ => bail!("repeated or unknown cfg macro matcher"),
            };
            let binding = Binding { fragment: fragment.to_string(), list };
            ensure!(bindings.insert(name.to_string(), binding).is_none(), "duplicate cfg macro binding");
            rest = next;
        } else {
            rest = tail;
        }
    }
    Ok(bindings)
}

// A temporary syntax tree for classifying attributes. Never emit substituted
// tokens. Enclosing expressions stand in for captured Rust fragments. In a
// predicate only a :literal metavariable can stand in for a Boolean literal.
fn syntax(input: TokenStream, bindings: &BTreeMap<String, Binding>, in_attr: bool) -> Result<TokenStream> {
    let mut result = TokenStream::new();
    let mut iter = input.into_iter();
    while let Some(token) = iter.next() {
        let t = match token {
            T::Punct(p) if p.as_char() == '$' => {
                let id = match iter.next() {
                    Some(T::Ident(id)) => id,
                    Some(T::Group(body)) if !in_attr => {
                        // For syntax classification only, one element stands
                        // for the list. Accept `$($a),+` and `$($a: Type),+`.
                        let parse = |input: syn::parse::ParseStream<'_>| {
                            input.parse::<Token![$]>()?;
                            let name = input.parse::<syn::Ident>()?;
                            let ty = if input.parse::<Option<Token![:]>>()?.is_some() {
                                Some(input.parse::<syn::Ident>()?)
                            } else {
                                None
                            };
                            Ok((name, ty))
                        };
                        let (name, ty) = parse.parse2(body.stream()).context("unsupported cfg macro list")?;
                        ensure!(
                            bindings.get(&name.to_string()).is_some_and(|b| b.list)
                                && matches!(iter.next(), Some(T::Punct(p)) if p.as_char() == ',')
                                && matches!(iter.next(), Some(T::Punct(p)) if p.as_char() == '+'),
                            "unmatched cfg macro list"
                        );
                        result.extend([T::Ident(proc_macro2::Ident::new("__bald_macro_element", name.span()))]);
                        if let Some(ty) = ty {
                            result.extend([
                                T::Punct(proc_macro2::Punct::new(':', proc_macro2::Spacing::Alone)),
                                T::Ident(ty),
                            ]);
                        }
                        continue;
                    }
                    _ => bail!("repetition or computed cfg in macro transcriber"),
                };
                if id == "crate" && !in_attr {
                    T::Ident(id)
                } else {
                    let b = bindings.get(&id.to_string()).context("unresolved macro binding")?;
                    ensure!(!b.list, "unexpanded cfg macro list");
                    let fragment = b.fragment.as_str();
                    ensure!(
                        fragment == "literal" || !in_attr && matches!(fragment, "expr" | "pat" | "ident" | "ty"),
                        "unsupported cfg macro fragment ${id}:{fragment}"
                    );
                    T::Ident(proc_macro2::Ident::new("__bald_macro_fragment", id.span()))
                }
            }
            T::Group(group) => {
                let attr = in_attr || group.delimiter() == proc_macro2::Delimiter::Bracket;
                let mut rebuilt = Group::new(group.delimiter(), syntax(group.stream(), bindings, attr)?);
                rebuilt.set_span(group.span());
                T::Group(rebuilt)
            }
            other => other,
        };
        result.extend([t]);
    }
    Ok(result)
}

#[derive(Default)]
struct Attributes(Vec<syn::Attribute>);
impl<'a> Visit<'a> for Attributes {
    fn visit_attribute(&mut self, attr: &'a syn::Attribute) {
        if super::named(attr.path(), "cfg") {
            self.0.push(attr.clone());
        }
    }
}

// $( $name:item )* => $( #[cfg(...)] $name )*. The varying input is an
// entire item. No part of it can become a key, value, or repetition count
// inside the predicate. Keep both repetitions and every item unchanged.
fn repeated_items(pattern: &Group, body: &Group) -> Result<Option<Vec<syn::Attribute>>> {
    fn repeated(group: &Group) -> Option<(char, Group)> {
        let ts = group.stream().into_iter().collect::<Vec<_>>();
        let [T::Punct(d), T::Group(g), T::Punct(k)] = ts.as_slice() else { return None };
        (d.as_char() == '$' && matches!(k.as_char(), '*' | '+')).then(|| (k.as_char(), g.clone()))
    }
    let (Some((count, matcher)), Some((times, expansion))) = (repeated(pattern), repeated(body)) else {
        return Ok(None);
    };
    let matcher = matcher.stream().into_iter().collect::<Vec<_>>();
    let [T::Punct(d), T::Ident(binding), T::Punct(c), T::Ident(fragment)] = matcher.as_slice() else {
        return Ok(None);
    };
    if count != times || d.as_char() != '$' || c.as_char() != ':' || fragment != "item" {
        return Ok(None);
    }
    let parse = |input: syn::parse::ParseStream<'_>| {
        let attrs = input.call(syn::Attribute::parse_outer)?;
        input.parse::<Token![$]>()?;
        let name = input.parse::<syn::Ident>()?;
        Ok((name, attrs))
    };
    let (name, attrs) = parse.parse2(expansion.stream())?;
    ensure!(name == *binding && attrs.iter().all(|a| super::named(a.path(), "cfg")), "unsupported repeated cfg items");
    Ok(Some(attrs))
}

fn transcriber(pattern: &Group, body: &Group, keys: &Keys, edits: &mut Edits) -> Result<()> {
    // A fixed negative predicate or unrelated attribute needs no edit.
    // Only interpret captures in a transcriber that may change.
    let mut fixed = vec![];
    if !mentions(body.stream(), keys)
        || scan(body.stream(), keys, &mut fixed, &mut vec![], None).is_ok() && fixed.is_empty()
    {
        return Ok(());
    }
    let target = keys.iter().filter(|(k, _)| k == "target_feature" || k == "target_env").cloned().collect::<Keys>();
    if let Some(attributes) = repeated_items(pattern, body)? {
        let mut all = vec![];
        let mut verified = vec![];
        for attr in attributes {
            attribute(&attr.meta, keys, &mut all)?;
            attribute(&attr.meta, &target, &mut verified)?;
        }
        ensure!(all == verified, "caller-dependent cfg in macro expansion");
        edits.extend(verified);
        return Ok(());
    }
    let tokens = syntax(TokenStream::from(T::Group(body.clone())), &arguments(pattern)?, false)?;
    let mut candidates = Vec::new();
    let mut calls = Vec::new();
    scan(tokens.clone(), keys, &mut candidates, &mut calls, None)?;
    ensure!(calls.is_empty(), "cfg! in a macro transcriber may be shadowed");
    if candidates.is_empty() {
        return Ok(());
    }
    // Only accept syntax that actually attaches the cfg to a Rust node.
    // An attribute in stringify!, a second macro's arguments, or another
    // macro definition is not visited here.
    let mut attrs = Attributes::default();
    attrs.visit_expr(&syn::parse2::<Expr>(tokens).context("unsupported cfg macro expansion shape")?);
    let mut verified = Vec::new();
    for attr in attrs.0 {
        attribute(&attr.meta, &target, &mut verified)?;
    }
    ensure!(verified == candidates, "opaque or caller-dependent cfg in macro expansion");
    edits.extend(verified);
    Ok(())
}

pub(super) fn plan(
    name: &str,
    rules: &Group,
    keys: &Keys,
    edits: &mut Edits,
    defs: &mut Definitions<'_>,
) -> Result<()> {
    let before = edits.len();
    let parse = |input: syn::parse::ParseStream<'_>| {
        let mut arms = Vec::new();
        while !input.is_empty() {
            let pattern: Group = input.parse()?;
            input.parse::<Token![=>]>()?;
            let body: Group = input.parse()?;
            arms.push((pattern, body));
            if !input.is_empty() {
                input.parse::<Token![;]>()?;
            }
        }
        Ok(arms)
    };
    for (pattern, body) in parse.parse2(rules.stream())? {
        // A matcher observes tokens. Never edit it.
        transcriber(&pattern, &body, keys, edits)?;
    }
    if edits.len() == before {
        return Ok(());
    }
    defs.record(name, rules, &edits[before..])
}

impl Definitions<'_> {
    pub(super) fn record(
        &mut self,
        name: &str,
        rules: &Group,
        edits: &[(std::ops::Range<usize>, String)],
    ) -> Result<()> {
        let span = rules.span().byte_range();
        let mut text = self.source[span.clone()].to_owned();
        let mut local = vec![];
        for (range, value) in edits {
            ensure!(range.start >= span.start && range.end <= span.end, "macro edit outside definition");
            local.push((range.start - span.start..range.end - span.start, value.clone()));
        }
        replace(&mut text, local);
        let after = syn::parse_str::<Group>(&text)?.stream().to_string();
        self.changed.push(Change { name: name.to_owned(), before: rules.stream().to_string(), after });
        Ok(())
    }
}

// rustc prints retained macro definitions in -Zunpretty=expanded. Check
// their complete token trees against the two expected versions. Everything
// outside the matched braces still has to agree byte for byte.
pub(super) fn normalized(mut text: String, changes: &[Change], after: bool) -> Result<String> {
    if changes.is_empty() {
        return Ok(text);
    }
    let mut names = BTreeMap::new();
    for c in changes {
        let expected = if after { &c.after } else { &c.before };
        ensure!(names.insert(c.name.clone(), expected).is_none(), "ambiguous macro name {}", c.name);
    }
    let mut found = BTreeSet::new();
    let mut pending = vec![text.parse::<TokenStream>().map_err(|_| anyhow::anyhow!("unrecognized expanded Rust"))?];
    let mut edits = Vec::new();
    while let Some(stream) = pending.pop() {
        let ts: Vec<_> = stream.into_iter().collect();
        for (i, token) in ts.iter().enumerate() {
            let T::Group(g) = token else { continue };
            if let [.., T::Ident(mac), T::Punct(bang), T::Ident(id)] = &ts[..i]
                && mac == "macro_rules"
                && bang.as_char() == '!'
                && let Some(expected) = names.get(&id.to_string())
            {
                ensure!(found.insert(id.to_string()), "ambiguous expanded macro {id}");
                ensure!(g.stream().to_string() == **expected, "unexpected expanded macro {id}");
                edits.push((g.span().byte_range(), "{}".into()));
            } else {
                pending.push(g.stream());
            }
        }
    }
    ensure!(found.len() == names.len(), "cannot identify every changed macro in expanded Rust");
    replace(&mut text, edits);
    Ok(text)
}

#[cfg(test)]
mod tests {
    use super::super::stage;
    use crate::{graph::Package, resolve::Resolver};
    use anyhow::Result;
    use std::{collections::BTreeMap, fs};

    const CASE: &str = r#"macro_rules! enabled_items {
    ($($i:item)*) => {$(#[cfg(all(target_feature="sse2",target_feature="fxsr"))] $i)*};
}
enabled_items! {
    pub const A:u32=4;
    pub const B:u32=9;
}
#[macro_export]
macro_rules! choose {
    ($other:literal, $value:expr, $x:pat) => {{
        match $value {
            #[cfg(all($other, all(target_feature="sse2",target_feature="fxsr")))]
            $x => 7,
            _ => 11,
        }
    }};
}
pub fn enabled(x:u32)->u32 { choose!(false, x, 1) }
#[macro_export]
macro_rules! dispatch {
    ($output:ty, $($item:ident),+) => {{
        #[cfg(all(target_feature="sse2",target_feature="fxsr"))]
        fn pass($($item: u32),+) -> $output { ($($item),+) }
        pass($($item),+)
    }};
}
pub fn both(first:u32, second:u32)->(u32,u32) { dispatch!((u32,u32), first, second) }
#[test]
fn original(){
    assert_eq!(A+B,13);
    assert_eq!(enabled(1),11);
    assert_eq!(enabled(5),11);
    assert_eq!(choose!(true, 2, 2),7);
    assert_eq!(both(5,8),(5,8));
}
"#;

    fn package() -> Package {
        Package {
            edition: "2024".to_owned(),
            target_features: vec!["target_feature=\"sse2\"".into(), "target_feature=\"fxsr\"".into()],
            ..Default::default()
        }
    }

    #[test]
    fn exported_template_preserves_variables_and_addresses_only_fixed_features() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let root = temp.path();
        let file = root.join("lib.rs");
        fs::write(&file, CASE)?;
        let g = BTreeMap::new();
        let resolver = Resolver::new(&g)?;
        let edits = stage(root, &package(), "features", &resolver)?;
        assert_eq!(edits.len(), 1);
        assert_eq!(
            fs::read_to_string(&file)?,
            CASE.replace("target_feature=\"sse2\",target_feature=\"fxsr\"", "all(),all()")
        );
        Ok(())
    }

    #[test]
    fn opaque_and_computed_cfg_are_blocked_even_in_unused_transcribers() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let g = BTreeMap::new();
        let resolver = Resolver::new(&g)?;
        let file = temp.path().join("lib.rs");
        for (template, why) in [
            (r#"($p:meta)=>{{ #[cfg(any($p,target_feature="sse2"))] {1} }}"#, "unsupported cfg macro fragment"),
            (r#"($x:literal)=>{{ #[cfg(target_feature=$x)] {1} }}"#, "unsupported cfg value"),
            (r#"()=>{{ stringify!(#[cfg(target_feature="sse2")]) }}"#, "opaque"),
            (r#"()=>{{ call!(#[cfg(target_feature="sse2")]) }}"#, "opaque"),
            (r#"()=>{{ cfg!(target_feature="sse2") }}"#, "shadowed"),
            (r#"($($x:tt),*)=>{{ #[cfg(all($(target_feature=$x,)*))] {1} }}"#, "repeated or unknown"),
            (r#"($($x:ident),+)=>{{ #[cfg(all(target_feature="sse2",$($x),+))] {1} }}"#, "computed cfg"),
            (r#"($($x:ident),+)=>{{ $(#[cfg(target_feature="sse2")] $x),+ }}"#, "unsupported cfg macro list"),
            (r#"($($x:ident),+)=>{{ #[cfg(target_feature="sse2")] foo($($x),*) }}"#, "unmatched cfg macro list"),
        ] {
            let source = format!("#[macro_export] macro_rules! check {{ {template} }}");
            fs::write(&file, &source)?;
            let err = stage(temp.path(), &package(), "features", &resolver).unwrap_err();
            assert!(format!("{err:#}").contains(why), "{source}: {err:#}");
            assert_eq!(fs::read_to_string(&file)?, source);
        }
        Ok(())
    }

    #[test]
    fn normalized_definitions_must_match_complete_token_trees_once() -> Result<()> {
        let text = "macro_rules! f { () => { 1 } }";
        let change = super::Change { name: "f".into(), before: "() => { 1 }".into(), after: "() => { 2 }".into() };
        let changes = &[change];
        let apply = |input: &str| super::normalized(input.to_owned(), changes, false);
        assert_eq!(apply(text)?, "macro_rules! f {}");
        assert!(apply("").is_err());
        assert!(apply(&text.repeat(2)).is_err());
        assert!(apply(&text.replace('1', "2")).is_err());
        assert_ne!(apply(text)?, apply(&format!("{text} const V:u8=1;"))?);
        Ok(())
    }

    #[test]
    #[ignore = "requires staged Rattle and Bazel"]
    fn template_build_and_test() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let mut p = package();
        p.src = tmp.path().to_owned();
        p.test = true;
        fs::write(p.src.join("lib.rs"), CASE)?;
        let g = BTreeMap::new();
        let (root, _) = crate::staging::workspace()?;
        let resolver = Resolver::new(&g)?;
        let (label, _) = crate::emit::generate(&root, "features", &p, &BTreeMap::new(), &resolver)?;
        assert!(
            std::process::Command::new("bazel")
                .current_dir(&root)
                .args(["test", "--jobs=2", &format!("{label}:check")])
                .status()?
                .success()
        );
        let out = tempfile::tempdir()?;
        let driver = out.path().join("calls.rs");
        fs::write(
            &driver,
            r#"fn main() {
    let left = features::choose!(true, 1u32, 1);
    let right = features::choose!(false, 1u32, 1);
    assert_eq!(left, 7);
    assert_eq!(right, 11);
    let (a,b,c) = (3u32,5u32,7u32);
    assert_eq!(features::dispatch!(u32, a), 3);
    assert_eq!(features::dispatch!((u32,u32,u32), a,b,c), (3,5,7));
    println!("{} {} {}", left, right, features::A + features::B);
}
"#,
        )?;
        crate::compare::run_units(
            &root,
            &[("features".into(), &p, &label)],
            &driver,
            Default::default(),
            out.path(),
            &resolver,
        )
    }
}
