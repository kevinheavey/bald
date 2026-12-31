//! Compiler-resolved call rewrites. Keep assertion messages and macro boundaries intact.
use crate::{graph::Package, resolve::Resolver, slice_start};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};
use syn::{spanned::Spanned, visit::Visit};

// An argument substituted by a macro can have a normal source span and
// still be stringified or matched as tokens. Only descend into assertions
// resolved by rustc to the standard macro and preserve the original panic text.
// Otherwise the panic payload itself contains the rewritten condition.
#[derive(Default)]
struct Calls {
    assertions: BTreeSet<usize>,
    messages: BTreeMap<usize, String>,
    implicit: Vec<(std::ops::Range<usize>, usize)>,
    sites: BTreeSet<(usize, usize, &'static str)>,
}
impl<'a> Visit<'a> for Calls {
    fn visit_macro(&mut self, m: &'a syn::Macro) {
        if self.assertions.contains(&m.path.span().byte_range().start)
            && let Ok(args) =
                m.parse_body_with(syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated)
            && let Some(condition) = args.first()
        {
            if args.len() == 1 {
                self.implicit.push((condition.span().byte_range(), m.path.span().byte_range().start));
            }
            self.visit_expr(condition);
        }
    }
    fn visit_expr_method_call(&mut self, e: &'a syn::ExprMethodCall) {
        if e.method == "cast"
            && e.args.is_empty()
            && e.attrs.is_empty()
            && let syn::Expr::Call(from) = e.receiver.as_ref()
            && from.attrs.is_empty()
            && from.args.len() == 1
            && matches!(&from.args[0],syn::Expr::Path(p) if p.attrs.is_empty() && p.path.get_ident().is_some())
            && let syn::Expr::Path(func) = from.func.as_ref()
            && func.qself.is_none()
            && func.attrs.is_empty()
            && func.path.segments.iter().all(|s| s.arguments.is_empty())
            && func.path.segments.last().is_some_and(|s| s.ident == "from")
        {
            let r = func.span().byte_range();
            self.sites.insert((r.start, r.end, "slice_start"));
        }
        if e.method == "is_ascii"
            && e.args.is_empty()
            && e.turbofish.is_none()
            && e.attrs.is_empty()
            && matches!(e.receiver.as_ref(),syn::Expr::Path(p) if p.attrs.is_empty() && p.qself.is_none() && p.path.get_ident().is_some())
        {
            let r = e.span().byte_range();
            self.sites.insert((r.start, r.end, "const_ascii"));
        }
        syn::visit::visit_expr_method_call(self, e);
    }
    fn visit_expr_call(&mut self, e: &'a syn::ExprCall) {
        let r = e.func.span().byte_range();
        self.sites.insert((r.start, r.end, "slice_eq"));
        for arg in &e.args {
            let r = arg.span().byte_range();
            self.sites.insert((r.start, r.end, "raw"));
        }
        syn::visit::visit_expr_call(self, e);
    }
}
fn slice_callee(before: &str) -> Result<String> {
    let path = syn::parse_str::<syn::ExprPath>(before)?;
    let mut after = format!("crate::{SLICE_HELPER}");
    match &path.path.segments.last().unwrap().arguments {
        syn::PathArguments::None => {}
        syn::PathArguments::AngleBracketed(args) if args.args.len() == 1 => {
            let syn::GenericArgument::Type(syn::Type::Slice(slice)) = &args.args[0] else {
                anyhow::bail!("unsupported explicit slice pointer type")
            };
            after.push_str(&format!("::<{}>", &before[slice.elem.span().byte_range()]));
        }
        _ => anyhow::bail!("unsupported slice pointer arguments"),
    }
    Ok(after)
}

// Never call this scalar loop in place of a runtime slice operation.
// The compiler adapter reports only const-only sites and both modes
// must agree. Keep the original assertion and failure text.
const ASCII_HELPER: &str = "__rattle_const_is_ascii";
const ASCII_DECL: &str = r#"
const fn __rattle_const_is_ascii(bytes: &[u8]) -> bool {
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] >= 128 {
            return false;
        }
        i += 1;
    }
    true
}
"#;

const SLICE_HELPER: &str = "__rattle_slice_ptr_eq";
const DECL: &str = r#"
#[inline(always)]
pub(crate) fn __rattle_slice_ptr_eq<T>(a:&[T], b:&[T])->bool {
    a.len() == b.len() && a.as_ptr() == b.as_ptr()
}
"#;
// A repeated macro argument is safe to annotate only if all expansions agree
// and no other expanded tokens (for example, a stringified copy) change.
fn check_expansion(mut before: &str, mut after: &str, mut counts: BTreeMap<String, usize>) -> Result<()> {
    while before != after {
        let offset = before.bytes().zip(after.bytes()).take_while(|(a, b)| a == b).count();
        let (head, tail) = before.split_at_checked(offset).context("changed expanded tokens")?;
        ensure!(head.ends_with("as *const ") && tail.starts_with("_ as *const _"), "unexpected expanded cast change");
        let right = &after[offset..];
        let (name, _) = right.split_once(" as *const _").context("changed cast target")?;
        let count = counts.get_mut(name).context("unexpected expanded pointee")?;
        *count = count.checked_sub(1).context("extra expanded cast")?;
        before = &tail[1..];
        after = &right[name.len()..];
    }
    ensure!(counts.values().all(|&n| n == 0), "missing expanded cast");
    Ok(())
}

fn annotate(
    src: &Path,
    input: &Path,
    id: &str,
    p: &Package,
    resolver: &Resolver<'_>,
    records: &str,
) -> Result<Vec<Value>> {
    let mut edits = BTreeMap::new();
    let mut counts = BTreeMap::new();
    for line in records.lines().filter_map(|l| l.strip_prefix("intermediate\t")) {
        let mut fields = line.split('\t');
        let (file, lo) = fields.next().and_then(|s| s.rsplit_once(':')).context("missing cast source")?;
        let (other, hi) = fields.next().and_then(|s| s.rsplit_once(':')).context("missing cast end")?;
        let name = fields.next().context("missing pointee")?;
        syn::parse_str::<syn::Ident>(name)?;
        let path = Path::new(file);
        ensure!(file == other && path.canonicalize()?.starts_with(input.canonicalize()?), "cast outside input");
        let path = src.join(path.strip_prefix(input)?);
        ensure!(path.canonicalize()?.starts_with(src.canonicalize()?), "cast outside staging");
        let lo = lo.parse::<usize>()?;
        let hi = hi.parse::<usize>()?;
        let text = fs::read_to_string(&path)?;
        let ty = syn::parse_str::<syn::TypePtr>(text.get(lo..hi).context("invalid cast span")?)?;
        let syn::Type::Infer(infer) = *ty.elem else { continue };
        let at = lo + infer.span().byte_range().start;
        ensure!(text.get(at..at + 1) == Some("_"), "invalid inferred type span");
        let prev = edits.insert((path, at), name);
        ensure!(prev.is_none_or(|old| old == name), "ambiguous inferred pointer type");
        *counts.entry(name.to_owned()).or_default() += 1;
    }
    if edits.is_empty() {
        return Ok(vec![]);
    }
    let before = resolver.expanded(id, p, src)?;
    let mir = resolver.mir(id, p, src)?;
    let mut changes = vec![];
    for ((file, at), name) in edits.into_iter().rev() {
        let mut text = fs::read_to_string(&file)?;
        changes.push(json!({"classification":"compatibility","rule":"intermediate","reason":"rustc inferred the original pointer parameter at every expansion","file":file.strip_prefix(src)?,"line":text[..at].bytes().filter(|b|*b==b'\n').count()+1,"byte":at,"input":"_","output":name,"expanded_mir_checked":true}));
        text.replace_range(at..at + 1, name);
        fs::write(file, text)?;
    }
    check_expansion(&before, &resolver.expanded(id, p, src)?, counts)?;
    ensure!(mir == resolver.mir(id, p, src)?, "inferred pointer annotation changed Rust MIR");
    Ok(changes)
}

#[cfg(test)]
pub fn apply(src: &Path, input: &Path, id: &str, p: &Package, resolver: &Resolver<'_>) -> Result<Vec<Value>> {
    apply_with_notes(src, input, id, p, resolver, &mut vec![], "")
}
pub fn apply_with_notes(
    src: &Path,
    input: &Path,
    id: &str,
    p: &Package,
    resolver: &Resolver<'_>,
    notes: &mut Vec<String>,
    identities: &str,
) -> Result<Vec<Value>> {
    // Before any edits, use Cargo's source location so compile-time
    // includes (e.g. crate documentation) keep their original paths.
    let mut records = resolver.inspect(id, p, input)?;
    let mut changes = crate::qualify::apply(src, input, id, p, resolver, &records)?;
    let mut input = if changes.is_empty() {
        input
    } else {
        records = resolver.inspect(id, p, src)?;
        src
    };
    if !identities.is_empty() || records.lines().any(|l| l == "identity_root") {
        let bounds = crate::identity::apply(src, id, p, resolver, identities)?;
        if !bounds.is_empty() {
            changes.extend(bounds);
            records = resolver.inspect(id, p, src)?;
            input = src;
        }
    }
    let equality = crate::equality::apply(src, input, id, p, resolver, &records, notes)?;
    let input = if equality.is_empty() {
        input
    } else {
        changes.extend(equality);
        records = resolver.inspect(id, p, src)?;
        src
    };
    changes.extend(annotate(src, input, id, p, resolver, &records)?);
    let input = if changes.is_empty() {
        input
    } else {
        records = resolver.inspect(id, p, src)?;
        src
    };
    let mut edits = BTreeMap::new();
    let mut slice = false;
    let sites_for = |data: &str, key: &str| {
        let mut sites = data.lines().filter(|l| l.starts_with(key)).map(String::from).collect::<Vec<_>>();
        sites.sort();
        sites
    };
    let ascii = sites_for(&records, "const_ascii\t");
    let starts = sites_for(&records, "slice_start\t");
    let alternate = if ascii.is_empty() && starts.is_empty() {
        None
    } else {
        let other = resolver.inspect_mode(id, p, input, !p.test)?;
        ensure!(ascii == sites_for(&other, "const_ascii\t"), "constant ASCII usage differs in test mode");
        ensure!(starts == sites_for(&other, "slice_start\t"), "non-null slice conversion differs in test mode");
        Some(other)
    };
    for line in records.lines() {
        let fields: Vec<_> = line.split('\t').collect();
        let [kind @ ("slice_eq" | "raw" | "const_ascii" | "slice_start"), lo, hi] = fields.as_slice() else { continue };
        let (file, start) = lo.rsplit_once(':').context("call in macro expansion")?;
        let (other, end) = hi.rsplit_once(':').context("missing end of call")?;
        let path = Path::new(file);
        ensure!(
            file == other && path.canonicalize()?.starts_with(input.canonicalize()?) && path.starts_with(input),
            "call outside staged source"
        );
        let range = start.parse::<usize>()?..end.parse::<usize>()?;
        let path = src.join(path.strip_prefix(input)?);
        ensure!(path.canonicalize()?.starts_with(src.canonicalize()?), "call outside generated source");
        let prev = edits.entry(path).or_insert_with(BTreeMap::new).insert((range.start, range.end), *kind);
        ensure!(prev.is_none(), "repeated macro substitution at {lo}");
        slice |= *kind == "slice_eq";
    }
    if edits.is_empty() {
        return Ok(changes);
    }
    let root = src.join("lib.rs");
    if slice || alternate.is_some() {
        let mut paths = vec![];
        crate::specialize::files(src, &mut paths)?;
        for f in paths {
            let text = fs::read_to_string(f)?;
            ensure!(!slice || !text.contains(SLICE_HELPER), "slice helper name collision");
            ensure!(ascii.is_empty() || !text.contains(ASCII_HELPER), "constant ASCII helper name collision");
            ensure!(starts.is_empty() || !text.contains(slice_start::MODULE), "slice start helper name collision");
        }
    }
    for (file, mut sites) in edits {
        let mut text = fs::read_to_string(&file)?;
        let prefix = format!("assert\t{}:", input.join(file.strip_prefix(src)?).display());
        let mut calls = Calls {
            assertions: records.lines().filter_map(|l| l.strip_prefix(&prefix)?.parse().ok()).collect(),
            ..Default::default()
        };
        let tree = syn::parse_file(&text)?;
        calls.visit_file(&tree);
        if let Some(other) = &alternate {
            let mut check = Calls {
                assertions: other.lines().filter_map(|l| l.strip_prefix(&prefix)?.parse().ok()).collect(),
                ..Default::default()
            };
            check.visit_file(&tree);
            for (&(start, end), &kind) in &sites {
                if matches!(kind, "const_ascii" | "slice_start") {
                    ensure!(check.sites.contains(&(start, end, kind)), "{kind} call in opaque macro in alternate mode");
                }
            }
        }
        let prefix = prefix.replacen("assert", "panic_text", 1);
        for (range, at) in calls.implicit {
            if sites.keys().any(|(start, _)| range.contains(start)) {
                let key = format!("{prefix}{at}\t");
                let mut found = records.lines().filter_map(|l| l.strip_prefix(&key));
                let literal = found.next().context("missing default assertion message")?;
                ensure!(found.next().is_none(), "ambiguous assertion message");
                if sites
                    .iter()
                    .any(|(&(start, _), &kind)| matches!(kind, "const_ascii" | "slice_start") && range.contains(&start))
                {
                    let other = alternate.as_ref().context("missing alternate assertion configuration")?;
                    ensure!(
                        other.lines().filter_map(|l| l.strip_prefix(&key)).eq([literal]),
                        "assertion message differs in test mode"
                    );
                }
                let text = syn::parse_str::<syn::LitStr>(literal)?.value();
                ensure!(!text.contains(['{', '}']), "assertion message contains format syntax");
                calls.messages.insert(range.end, format!(", {literal}"));
                sites.insert((range.end, range.end), "assert_message");
            }
        }
        let mut limit = text.len();
        for ((start, end), kind) in sites.into_iter().rev() {
            ensure!((start < end || kind == "assert_message") && end <= limit, "overlapping call rewrites");
            ensure!(
                kind == "assert_message" || calls.sites.contains(&(start, end, kind)),
                "call rewrite in opaque macro or unsupported call syntax at {}:{start}",
                file.display()
            );
            let before = text.get(start..end).context("invalid source span")?;
            let (after, reason) = if kind == "assert_message" {
                (calls.messages.remove(&start).unwrap(), "preserve rustc's original assertion panic message")
            } else if kind == "const_ascii" {
                let method = syn::parse_str::<syn::ExprMethodCall>(before)?;
                let receiver = &before[method.receiver.span().byte_range()];
                (
                    format!("crate::{ASCII_HELPER}({receiver})"),
                    "constant-only standard byte-slice ASCII check in both Rust configurations",
                )
            } else if kind == "slice_start" {
                (
                    format!("crate::{}::address", slice_start::MODULE),
                    "core NonNull::from on a shared slice immediately followed by its inherent thin cast",
                )
            } else if kind == "slice_eq" {
                (slice_callee(before)?, "rustc resolved ptr::eq on shared slices; compare address and length once")
            } else {
                syn::parse_str::<syn::Expr>(before)?;
                (
                    format!("::core::ptr::from_ref({before})"),
                    "rustc coerced a shared primitive reference to a pointer to the same type",
                )
            };
            changes.push(json!({"classification":"compatibility","rule":kind,"reason":reason,"file":file.strip_prefix(src)?,"line":text[..start].bytes().filter(|b|*b==b'\n').count()+1,"byte":start,"input":before,"output":after}));
            text.replace_range(start..end, &after);
            limit = start;
        }
        fs::write(file, text)?;
    }
    if slice || !ascii.is_empty() {
        let mut s = fs::read_to_string(&root)?;
        if slice {
            s.push_str(DECL);
        }
        if !ascii.is_empty() {
            s.push_str(ASCII_DECL);
        }
        fs::write(root, s)?;
    }
    if !starts.is_empty() {
        slice_start::stage(src, id, p, resolver)?;
    }
    let checked = resolver.inspect(id, p, src).context("checking call rewrites")?;
    if alternate.is_some() {
        let other = resolver.inspect_mode(id, p, src, !p.test)?;
        ensure!(
            [&checked, &other]
                .iter()
                .all(|s| sites_for(s, "const_ascii\t").is_empty() && sites_for(s, "slice_start\t").is_empty()),
            "incomplete constant ASCII or non-null slice conversion"
        );
    }
    ensure!(
        !checked.lines().any(|l| l.starts_with("slice_eq\t") || l.starts_with("raw\t")),
        "unresolved pointer conversions"
    );
    Ok(changes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::Graph;
    use std::process::Command;
    #[test]
    fn const_ascii_leaves_runtime_and_escaping_methods_alone() -> Result<()> {
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let pkg = Package { edition: "2024".into(), ..Default::default() };
        let src = tempfile::tempdir()?;
        let file = src.path().join("lib.rs");
        let run = |source: &str| -> Result<_> {
            fs::write(&file, source)?;
            let edits = apply(src.path(), src.path(), "sample", &pkg, &resolver)?;
            Ok((fs::read_to_string(&file)?, edits))
        };
        let base = r#"
struct Table;
impl Table {
    const fn check(&self, word:&[u8])->bool {word.is_ascii()}
}
const CHECK: bool = Table.check(b"\x00\x7f") && !Table.check(b"\x80") && Table.check(b"");
"#;
        let primary = format!(
            r#"{base}
const _: () = {{
    let word: &[u8]=b"yes";
    assert!(CHECK && word.is_ascii());
}};
pub fn runtime(word:&[u8])->bool {{ word.is_ascii() }}
"#
        );
        let (generated, edits) = run(&primary)?;
        assert_eq!(edits.iter().filter(|e| e["rule"] == "const_ascii").count(), 2);
        assert_eq!(edits.iter().filter(|e| e["rule"] == "assert_message").count(), 1);
        assert!(generated.contains(r#""assertion failed: CHECK && word.is_ascii()""#));
        assert!(generated.contains("pub fn runtime(word:&[u8])->bool { word.is_ascii() }"));
        assert_eq!(run(&generated)?, (generated, vec![]));

        for source in [
            format!("{base} fn call(x:&[u8])->bool {{ Table.check(x) }}"),
            format!("{base} const PTR: fn(&Table,&[u8])->bool = Table::check;"),
            base.replace("struct Table", "pub struct Table").replace("const fn check", "pub const fn check"),
            base.replace("const fn check", r#"#[unsafe(export_name="other")] const fn check"#),
            "struct Named; impl Named{const fn is_ascii(self)->bool{false}} const C:bool=Named.is_ascii();".into(),
            "pub const fn called_at_runtime(x:&[u8])->bool{x.is_ascii()}".into(),
        ] {
            assert_eq!(run(&source)?, (source, vec![]));
        }
        let test_caller = format!("{base} #[cfg(test)] fn call(x:&[u8])->bool{{Table.check(x)}}");
        assert!(run(&test_caller).unwrap_err().to_string().contains("usage differs in test mode"));
        let quoted = r#"
macro_rules! pair {($e:expr)=>{($e,stringify!($e))}}
const INPUT:&[u8]=b"no";
const DATA:(bool,&str)=pair!(INPUT.is_ascii());
"#;
        assert!(run(quoted).unwrap_err().to_string().contains("opaque macro"));
        assert!(
            run(&format!("{base} const {ASCII_HELPER}:bool=true;")).unwrap_err().to_string().contains("name collision")
        );
        Ok(())
    }

    #[test]
    fn repeated_cast_requires_consistent_expansion() -> Result<()> {
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let pkg = Package { edition: "2024".into(), ..Default::default() };
        let src = tempfile::tempdir()?;
        let file = src.path().join("lib.rs");
        let example = r#"
macro_rules! twice { ($e:expr) => { ($e, $e) } }
pub fn convert<T>(p: *mut T) -> *const u8 {
    let pair: (*const u8, *const u8) = twice!(p as *const _ as *const _);
    pair.0
}
"#;
        let run = || apply(src.path(), src.path(), "sample", &pkg, &resolver);
        fs::write(&file, example)?;
        let changes = run()?;
        assert_eq!(changes.len(), 1);
        assert_eq!(changes[0]["rule"], "intermediate");
        assert_eq!(fs::read_to_string(&file)?, example.replacen("const _", "const T", 1));
        assert!(run()?.is_empty());
        fs::write(
            &file,
            example.replace("($e, $e)", "($e, $e, stringify!($e))").replace("*const u8) =", "*const u8, &str) ="),
        )?;
        let error = run().unwrap_err();
        assert!(error.to_string().contains("expanded"), "{error}");
        Ok(())
    }
    #[test]
    fn resolved_alias_and_slice_metadata() -> Result<()> {
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let pkg = Package { edition: "2024".into(), test: true, ..Default::default() };
        let src = tempfile::tempdir()?;
        let f = src.path().join("lib.rs");
        fs::write(
            &f,
            r#"
 use core::ptr::eq as same;
 fn eq(a:&[u8],b:&[u8])->bool {a==b}
 fn get(p:*const u32)->bool{!p.is_null()}
 #[test]
 fn test(){
 let x=[3u8;4];
 let a=&x[..2];
 let b=&x[..3];
 let c=&x[1..3];
 assert!(!same(a,b), "pointer check");
 assert!(!same(a,c), "pointer check");
 assert!(same(a,a), "pointer check");
 assert!(eq(a,c));
 assert!(same(a.as_ptr(),a.as_ptr()));
 let val=45u32;
 assert!(get(&val), "pointer check");
 }
 "#,
        )?;
        let records = apply(src.path(), src.path(), "unrelated", &pkg, &resolver)?;
        assert_eq!(records.iter().filter(|r| r["rule"] == "slice_eq").count(), 3);
        assert_eq!(records.iter().filter(|r| r["rule"] == "raw").count(), 1);
        let transformed = fs::read_to_string(&f)?;
        assert!(transformed.contains("assert!(eq(a,c))"));
        let test = src.path().join("check");
        assert!(
            Command::new("rustc").args(["--edition=2024", "--test"]).arg(f).arg("-o").arg(&test).status()?.success()
        );
        assert!(Command::new(test).status()?.success());
        Ok(())
    }
    #[test]
    fn compare_effects_metadata_and_inference() -> Result<()> {
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let src = tempfile::tempdir()?;
        let file = src.path().join("lib.rs");
        let code = r#"
use core::ptr::eq as same;
fn tap<'a,T:?Sized>(log:&mut u32,n:u32,x:&'a T)->&'a T{*log=*log*10+n;x}
fn thin(a:*const u32,b:*const u32)->bool{same(a,b)}
fn observe()->([bool;8],usize,u32){
    let mut log=0;
    let a=[7u32,7];let b=[7u32,7];let z=[();3];
    let inferred=[1,2];
    let checks=[
        thin(tap(&mut log,1,&a[0]),tap(&mut log,2,&a[0])),
        same(tap(&mut log,3,&a[..]),tap(&mut log,4,&a[..])),
        same(&a[..],&b[..]),
        same(&a[..0],&a[1..1]),
        same(&a[..0],&a[..0]),
        same(&z[..],&z[..2]),
        same(&z[..1],&z[1..2]),
        same::<[u64]>(&inferred[..],&inferred[..])
    ];
    (checks,core::mem::size_of_val(&inferred[0]),log)
}
fn main(){println!("{:?}",observe());}
#[test] fn harness(){assert_eq!(observe(),([true,true,false,false,true,false,true,true],8,1234));}
"#;
        for test in [false, true] {
            let pkg = Package { edition: "2024".into(), test, ..Default::default() };
            let run = || -> Result<Vec<u8>> {
                let bin = src.path().join("check");
                let mut c = Command::new("rustc");
                if test {
                    c.arg("--test");
                }
                let build = c.args(["--edition=2024", "-O"]).arg(&file).arg("-o").arg(&bin).output()?;
                ensure!(build.status.success(), "{}", String::from_utf8_lossy(&build.stderr));
                let result = Command::new(bin).output()?;
                ensure!(result.status.success(), "{}", String::from_utf8_lossy(&result.stdout));
                Ok(result.stdout)
            };
            fs::write(&file, code)?;
            let reference = run()?;
            let changes = apply(src.path(), src.path(), "sample", &pkg, &resolver)?;
            assert_eq!(changes.iter().filter(|c| c["rule"] == "raw").count(), 2);
            assert_eq!(changes.iter().filter(|c| c["rule"] == "slice_eq").count(), 7);
            let actual = run()?;
            if !test {
                assert_eq!(reference, actual);
            }
        }
        let pkg = Package { edition: "2024".into(), ..Default::default() };
        fs::write(
            &file,
            r#"fn take(_: *const u8)->bool{false}
fn main(){
    let payload=std::panic::catch_unwind(||assert!(take(&1),)).unwrap_err();
    assert_eq!(payload.downcast_ref::<&str>(),Some(&"assertion failed: take(&1)"));
}"#,
        )?;
        let bin = src.path().join("panic");
        for staged in [false, true] {
            if staged {
                apply(src.path(), src.path(), "sample", &pkg, &resolver)?;
            }
            assert!(Command::new("rustc").arg("--edition=2024").arg(&file).arg("-o").arg(&bin).status()?.success());
            assert!(Command::new(&bin).output()?.status.success());
        }
        let untouched = "fn take(_: *mut u32,_:*const str,_:*const [u8],_:Box<u8>){} fn run(){take(&mut 1,\"s\",&[1][..],Box::new(2));}";
        fs::write(&file, untouched)?;
        assert!(apply(src.path(), src.path(), "sample", &pkg, &resolver)?.is_empty());
        assert_eq!(fs::read_to_string(&file)?, untouched);
        fs::write(
            &file,
            r#"macro_rules! data{($e:expr)=>{($e,stringify!($e))}} fn take(_: *const u8){} fn run(){let _=data!(take(&1));}"#,
        )?;
        assert!(
            apply(src.path(), src.path(), "sample", &pkg, &resolver).unwrap_err().to_string().contains("opaque macro")
        );
        Ok(())
    }
    #[test]
    #[ignore = "requires Rattle and Bazel"]
    fn pointer_harness() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let file = temp.path().join("lib.rs");
        fs::copy(Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/pointers.rs"), &file)?;
        let native = tempfile::tempdir()?;
        let bin = native.path().join("test");
        ensure!(
            Command::new("rustc").args(["--test", "--edition=2024"]).arg(&file).arg("-o").arg(&bin).status()?.success(),
            "native harness failed to compile"
        );
        ensure!(Command::new(bin).status()?.success(), "native pointer test failed");
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let pkg = Package { src: temp.path().into(), test: true, edition: "2024".into(), ..Default::default() };
        let (root, _) = crate::staging::workspace()?;
        let (label, changes) = crate::emit::generate(&root, "pointer_checks", &pkg, &BTreeMap::new(), &resolver)?;
        assert_eq!(changes.iter().filter(|e| e["rule"] == "slice_eq").count(), 7);
        assert_eq!(changes.iter().filter(|e| e["rule"] == "raw").count(), 4);
        assert_eq!(changes.iter().filter(|e| e["rule"] == "slice_start").count(), 2);
        ensure!(
            Command::new("bazel")
                .current_dir(&root)
                .args(["test", "--jobs=3", "--test_output=errors", &format!("{label}:check")])
                .status()?
                .success(),
            "Rattle pointer test failed"
        );
        // The source and its advertised guarantee must agree. Alter a private
        // copy, leaving the generated content-addressed package untouched.
        let tmp = tempfile::Builder::new().prefix("false_address_").tempdir_in(&root)?;
        let wrong = tmp.path().join("bad");
        let good_package = root.join(label.trim_start_matches("//"));
        fs::create_dir(&wrong)?;
        fs::copy(good_package.join("BUILD.bazel"), wrong.join("BUILD.bazel"))?;
        for dir in ["src", "proofs"] {
            crate::emit::copy(&good_package.join(dir), &wrong.join(dir))?;
        }
        let path = wrong.join(format!("src/{}.rt", slice_start::MODULE));
        let good = fs::read_to_string(&path)?;
        let fact = "result ≡ pointer_of (slice_start bytes-mir)";
        assert_eq!(good.matches(fact).count(), 1);
        fs::write(path, good.replace(fact, "result.address ≡ 0"))?;
        let label = format!("//{}/bad:pointer_checks", tmp.path().file_name().unwrap().display());
        let out = Command::new("bazel").current_dir(&root).args(["build", "--jobs=2", &label]).output()?;
        let err = String::from_utf8(out.stderr)?;
        ensure!(
            !out.status.success()
                && err.contains(&format!("Checking the theorem of {label} failed"))
                && err.contains("bad/proofs/SliceStart.antt:")
                && err.contains(".address` (left)")
                && err.contains("`0` (right)"),
            "the false address contract must fail at the proof of identity: {err}"
        );
        Ok(())
    }
}
