//! Type spelling at return and discard sites. Rust checks the capture
//! set, callee, payload and default destructor path. Retain the call,
//! the value and its lifetime, including destruction on the losing path.
use crate::{graph::Package, resolve::Resolver, test_scope::TestScope};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{GenericArgument, PathArguments, ReturnType, Type, spanned::Spanned, visit::Visit};

#[derive(PartialEq, Eq, Debug)]
struct Change {
    rule: String,
    range: Range<usize>,
    text: String,
}
type Edits = BTreeMap<PathBuf, Vec<Change>>;
struct Sites<'a> {
    input: &'a str,
    candidates: BTreeMap<usize, &'a str>,
    changes: Vec<Change>,
}

impl Sites<'_> {
    fn change(&mut self, rule: &str, range: Range<usize>, text: String) {
        self.changes.push(Change { rule: rule.into(), range, text });
    }
}
impl<'ast> Visit<'ast> for Sites<'_> {
    fn visit_impl_item_fn(&mut self, item: &'ast syn::ImplItemFn) {
        let s = &item.sig;
        if let ReturnType::Type(_, t) = &s.output
            && let Type::Reference(r) = &**t
            && r.mutability.is_some()
            && matches!(*r.elem, Type::Slice(_))
            && s.receiver().is_some_and(|r| r.reference.is_some() && r.mutability.is_some())
            && let Some(syn::Stmt::Expr(syn::Expr::MethodCall(call), None)) = item.block.stmts.last()
            && call.attrs.is_empty()
            && call.method == "deref_mut"
            && call.turbofish.is_none()
            && call.args.is_empty()
            && matches!(&*call.receiver, syn::Expr::Path(p)
                if p.attrs.is_empty() && p.qself.is_none() && p.path.is_ident("self"))
            && self.candidates.get(&call.span().byte_range().start) == Some(&"deref_slice_return")
        {
            // Keep the receiver and its position. The explicit slice
            // return type selects DerefMut at this coercion site.
            let range = call.receiver.span().byte_range().end..call.span().byte_range().end;
            if &self.input[range.clone()] == ".deref_mut()" {
                self.change("deref_slice_return", range.clone(), " ".repeat(range.len()));
            }
        }
        syn::visit::visit_impl_item_fn(self, item);
    }
    fn visit_signature(&mut self, s: &'ast syn::Signature) {
        let ReturnType::Type(_, t) = &s.output else { return };
        let range = t.span().byte_range();
        let Some(&rule) = self.candidates.get(&range.start) else { return };
        match (rule, t.as_ref()) {
            ("caught_payload", Type::Path(path)) if path.qself.is_none() => {
                let Some(last) = path.path.segments.last() else { return };
                let PathArguments::AngleBracketed(args) = &last.arguments else { return };
                let Some(GenericArgument::Type(arg)) = args.args.first() else { return };
                if args.args.len() != 1 {
                    return;
                }
                let arg = &self.input[arg.span().byte_range()];
                self.change(rule,range,format!("::core::result::Result<{arg}, ::std::boxed::Box<dyn ::core::any::Any + ::core::marker::Send + 'static>>"));
            }
            ("empty_capture", Type::ImplTrait(opaque))
                if s.generics.params.is_empty()
                    && s.asyncness.is_none()
                    && s.receiver().is_some_and(|r| r.reference.is_some())
                    && !opaque.bounds.trailing_punct()
                    && opaque.bounds.iter().all(|b| matches!(b, syn::TypeParamBound::Trait(_))) =>
            {
                self.change(rule, range.end..range.end, " + use<>".into());
            }
            _ => (),
        }
    }
    fn visit_local(&mut self, l: &'ast syn::Local) {
        if let syn::Pat::Type(p) = &l.pat
            && matches!(p.pat.as_ref(), syn::Pat::Wild(_))
            && self.candidates.get(&p.ty.span().byte_range().start) == Some(&"discarded_owner")
            && let Some(Type::Infer(_)) = single_type(&p.ty).and_then(single_type)
        {
            let range = p.colon_token.span.byte_range().start..p.ty.span().byte_range().end;
            let spaces = self.input[range.clone()].chars().map(|c| if c == '\n' { c } else { ' ' }).collect();
            self.change("discarded_owner", range, spaces);
        }
        syn::visit::visit_local(self, l);
    }
}
fn single_type(t: &Type) -> Option<&Type> {
    let Type::Path(p) = t else { return None };
    let PathArguments::AngleBracketed(a) = &p.path.segments.last()?.arguments else { return None };
    let GenericArgument::Type(t) = a.args.first()? else { return None };
    (a.args.len() == 1).then_some(t)
}
fn plan(src: &Path, p: &Package, records: &str) -> Result<Edits> {
    let mut files = BTreeMap::<PathBuf, BTreeMap<usize, &str>>::new();
    for line in records.lines() {
        let Some((kind, site)) = line.split_once('\t') else { continue };
        if !matches!(kind, "caught_payload" | "empty_capture" | "discarded_owner" | "deref_slice_return")
            || (kind == "empty_capture" && p.edition == "2024")
        {
            continue;
        }
        let (file, start) = crate::storage::at(src, site)?;
        ensure!(files.entry(file).or_default().insert(start, kind).is_none(), "ambiguous return site {site}");
    }
    let mut edits = Edits::new();
    for (file, candidates) in files {
        let input = fs::read_to_string(&file)?;
        let mut sites = Sites { input: &input, candidates, changes: Vec::new() };
        sites.visit_file(&syn::parse_file(&input)?);
        if !sites.changes.is_empty() {
            sites.changes.sort_by_key(|c| c.range.start);
            edits.insert(file, sites.changes);
        }
    }
    Ok(edits)
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, records: &str) -> Result<Option<Value>> {
    let edits = plan(src, p, records)?;
    if edits.is_empty() {
        return Ok(None);
    }
    let (other, scope) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    if edits.values().flatten().any(|c| c.rule == "deref_slice_return") {
        ensure!(other.is_some(), "mutable slice returns require test inputs");
    }
    if let Some(other) = other {
        let second = plan(src, p, &other)?;
        for (file, changes) in &edits {
            ensure!(
                changes.iter().all(|c| second.get(file).is_some_and(|s| s.contains(c))),
                "return site changes under cfg(test)"
            );
        }
    }
    let mir = || -> Result<_> {
        let mut records = Vec::new();
        for test in [false, true] {
            if test && !scope.missing.is_empty() {
                continue;
            }
            records.push(r.qualified_mir(id, p, src, test)?);
        }
        Ok(records)
    };
    let before = mir()?;
    let aliases = edits
        .iter()
        .filter(|(_, sites)| sites.iter().any(|c| matches!(c.rule.as_str(), "caught_payload" | "deref_slice_return")))
        .map(|(file, _)| file.clone())
        .collect::<BTreeSet<_>>();

    let imports = crate::import_cleanup::Inventory::capture(
        if scope.missing.is_empty() { aliases } else { BTreeSet::new() },
        id,
        p,
        src,
        r,
    )?;
    let mut details = vec![];
    let mut panic = false;
    for (path, changes) in edits {
        let file = path.strip_prefix(src)?;
        let mut text = fs::read_to_string(&path)?;
        let mut previous = text.len();
        for c in changes.into_iter().rev() {
            ensure!(c.range.end <= previous, "overlapping type adjustments");
            previous = c.range.start;
            let old = text.get(c.range.clone()).context("invalid return span")?;
            details.push(json!({"file":file,"offset":c.range.start,"before":old,"after":c.text,"rule":c.rule}));
            panic |= c.rule == "caught_payload";
            text.replace_range(c.range, &c.text);
        }
        fs::write(path, text)?;
    }

    let removed = imports.clean(id, p, src, r)?;
    let mut hashes = Vec::new();
    for (mode, (old, new)) in before.into_iter().zip(mir()?).enumerate() {
        if old != new {
            let line = old.lines().zip(new.lines()).take_while(|(a, b)| a == b).count();
            bail!(
                "adjusting return types changed Rust MIR (test={}, line {}): {:?} -> {:?}",
                mode == 1,
                line + 1,
                old.lines().nth(line),
                new.lines().nth(line)
            );
        }
        hashes.push(r.mir_digest(id, p, src, mode == 1, &new)?);
    }
    r.check_lints(id, p, src, false)?;
    scope.recheck(p, r.check_lints(id, p, src, true))?;
    Ok(Some(json!({
        "rule":"resolved return types","classification":if panic||!scope.missing.is_empty(){"experimental"}else{"compatibility"},
        "sites":details,"removed_imports":removed,"rust_mir_sha256":hashes,"missing_test_dependencies":scope.missing,
        "limit":if panic{"The catch_unwind result carries the original boxed payload. Rattle still aborts on a panic."}
        else{"Check the selected Rattle callers and their destructor behavior."}
    })))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::Graph;

    const SAMPLE: &str = r#"
use std::panic::catch_unwind as attempt;
use std::mem::ManuallyDrop as Manual;
use std::thread::Result as Outcome;
pub fn run<T, F:FnOnce()->T + std::panic::UnwindSafe>(f:F)->Outcome<T> { attempt(f) }
pub fn join(t:std::thread::JoinHandle<u16>)->Outcome<u16> { t.join() }
pub fn dispose(v:Manual<Box<Box<dyn std::any::Any+Send>>>) { let _:Box<Box<_>>=Manual::into_inner(v); }
pub fn other(v:Box<Box<u32>>){let _:Box<Box<_>>=v;}
pub struct Handle(*const (),usize);
impl Handle {
    fn identity(&self)->impl Eq {(self.0,self.1)}
    pub fn duplicate(a:Self,b:Self)->bool { a.identity()==b.identity() }
    fn borrow(&self)->impl Eq+'_ {&self.1}
    pub fn exposed(&self)->impl Eq {self.1}
}
mod different {
    type Outcome<T>=std::thread::Result<T>;
    fn run()->Outcome<i32>{std::panic::catch_unwind(||42)}
    fn catch_unwind(f:impl FnOnce()->i32)->std::thread::Result<i32>{Ok(f())}
    fn fake()->std::thread::Result<i32>{catch_unwind(||42)}
}
"#;

    fn run(source: &str, edition: &str) -> Result<(String, Option<Value>)> {
        let scratch = tempfile::tempdir()?;
        let src = scratch.path();
        let path = src.join("lib.rs");
        fs::write(&path, source)?;
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let p = Package { src: src.into(), edition: edition.to_owned(), ..Default::default() };
        let records = resolver.discover("specimen", &p, src)?;
        let change = apply(src, "specimen", &p, &resolver, &records)?;
        Ok((fs::read_to_string(path)?, change))
    }

    #[test]
    fn comparable_impl_paths_preserve_observable_file_names() -> Result<()> {
        let d = tempfile::tempdir()?;
        let g = Graph::new();
        let r = Resolver::new(&g)?;
        let demo = |name: &str, value: &str| -> Result<_> {
            let src = d.path().join(name);
            fs::create_dir_all(&src)?;
            let p = Package { src: src.clone(), edition: "2024".into(), ..Default::default() };
            let code = format!("pub struct X; impl X {{pub fn f(&self)-> &'static str {{ {value} }} }}");
            fs::write(src.join("lib.rs"), code)?;
            r.qualified_mir("example", &p, &src, false)
        };
        let first = demo("a", "\"same\"")?;
        assert!(first.contains("/bald-source/lib.rs:"));
        assert_eq!(first, demo("b", "\"same\"")?);
        assert_ne!(demo("a", "file!()")?, demo("b", "file!()")?);
        assert_ne!(first, demo("b", "\"changed\"")?);
        Ok(())
    }

    #[test]
    fn test_harness_digest_is_stable_after_exact_comparison() -> Result<()> {
        let d = tempfile::tempdir()?;
        let g = Graph::new();
        let r = Resolver::new(&g)?;
        let capture = |name: &str, value: usize| -> Result<_> {
            let src = d.path().join(name);
            fs::create_dir_all(&src)?;
            let p = Package { src: src.clone(), edition: "2024".into(), ..Default::default() };
            fs::write(src.join("lib.rs"), format!("#[test] fn verify() {{ assert_eq!({value}, 7); }}"))?;
            let raw = r.qualified_mir("example", &p, &src, true)?;
            let published = r.mir_digest("example", &p, &src, true, &raw)?;
            Ok((raw, published))
        };
        let (left, a) = capture("a", 7)?;
        let (right, b) = capture("longer", 7)?;
        assert_ne!(left, right);
        assert_eq!(a, b);
        assert_ne!(a, capture("longer", 8)?.1);
        Ok(())
    }

    #[test]
    fn exact_alias_object_and_private_empty_capture() -> Result<()> {
        let (text, out) = run(SAMPLE, "2021")?;
        let report = out.context("missing edits")?;
        assert_eq!(report["sites"].as_array().unwrap().len(), 3);
        assert!(report["limit"].as_str().unwrap().contains("aborts"));
        assert_eq!(report["rust_mir_sha256"].as_array().unwrap().len(), 2);
        assert!(text.contains("::core::result::Result<T,"));
        assert!(text.contains("identity(&self)->impl Eq + use<>"));
        assert_eq!(text.matches("use<>").count(), 1);
        assert_eq!(text.matches("let _:Box<Box<_>>").count(), 1);
        assert!(text.contains("->Outcome<u16> { t.join() }"));
        assert!(text.contains("run()->Outcome<i32>"));
        assert!(text.contains("fake()->std::thread::Result<i32>"));
        Ok(())
    }

    #[test]
    fn remove_only_imports_unused_after_the_rewrite_in_both_modes() -> Result<()> {
        let source = "#![deny(unused_imports)]\nuse std::thread;\npub fn work()->thread::Result<u32>{std::panic::catch_unwind(||1)}\n";
        let (result, report) = run(source, "2021")?;
        assert!(!result.contains("use std::thread;"));
        assert_eq!(report.unwrap()["removed_imports"][0]["before"], "use std::thread;");
        let source = source.replace("#![deny(unused_imports)]", "use std::marker::PhantomData;")
            + "#[test] fn identity(){let _=thread::current();}";
        let (result, report) = run(&source, "2021")?;
        assert!(result.contains("use std::marker::PhantomData;") && result.contains("use std::thread;"));
        assert_eq!(report.unwrap()["removed_imports"], json!([]));
        Ok(())
    }

    #[test]
    fn a_mutable_slice_return_keeps_the_same_deref_call() -> Result<()> {
        let source = r#"
use std::ops::{Deref, DerefMut};
pub struct Frame { n:usize, data:[u16;4] }
impl Deref for Frame {
    type Target=[u16];
    fn deref(&self)->&[u16]{ &self.data[1..] }
}
impl DerefMut for Frame {
    fn deref_mut(&mut self)->&mut [u16]{ self.n+=1; &mut self.data[1..] }
}
impl AsMut<[u16]> for Frame {
    fn as_mut(&mut self)->&mut [u16]{ self.deref_mut() }
}
pub struct Different([u16;4]);
impl Different {
    fn deref_mut(&mut self)->&mut [u16]{ &mut self.0[..] }
    fn view(&mut self)->&mut [u16]{ self.deref_mut() }
}
#[test] fn check(){
    let mut f=Frame {n:0,data:[0;4]};
    f.as_mut()[0]=9;
    assert_eq!(f.n,1);
    assert_eq!(f.data,[0,9,0,0]);
}
"#;
        let (after, report) = run(source, "2024")?;
        let report = report.context("missing coercion")?;
        assert_eq!(report["sites"][0]["rule"], "deref_slice_return");
        assert_eq!(report["rust_mir_sha256"].as_array().unwrap().len(), 2);
        assert!(after.contains("fn view(&mut self)->&mut [u16]{ self.deref_mut() }"));
        assert_eq!(after, source.replacen(".deref_mut()", "            ", 1));
        Ok(())
    }

    #[test]
    fn modern_captures_and_explicit_use_are_preserved() -> Result<()> {
        let sample =
            "struct Name(u64); impl Name { fn id(&self)->impl Eq {self.0} fn fixed(&self)->impl Eq + use<> {self.0} }";
        assert_eq!(run(sample, "2024")?, (sample.to_owned(), None));
        let (text, _) = run(sample, "2021")?;
        assert_eq!(text.matches("use<>").count(), 2);
        Ok(())
    }

    #[test]
    fn a_test_alias_cannot_receive_the_library_rewrite() -> Result<()> {
        let source = r#"
#[cfg(not(test))] use std::thread::Result as Outcome;
#[cfg(test)] type Outcome<T> = std::thread::Result<T>;
pub fn run()->Outcome<bool>{std::panic::catch_unwind(||true)}
"#;
        assert!(run(source, "2021").unwrap_err().to_string().contains("under cfg(test)"));
        Ok(())
    }
}
