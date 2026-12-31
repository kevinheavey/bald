//! Keep pointer provenance and the element count through an otherwise
//! unobserved raw slice handoff. Never allocate or drop the backing store.
#[cfg(test)]
mod tests;

use crate::{
    graph::Package, import_cleanup::Inventory, reports::digest_bytes, resolve::Resolver, storage::at,
    test_scope::TestScope,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};
use syn::{Type, spanned::Spanned, visit::Visit};

const MODULE: &str = "__rt_slice_cleanup";
const PARTS: &str = r#"
    #[inline(always)]
    pub(super) fn parts<T>(start: *mut T, len: usize) -> (*mut T, usize) {
        (start, len)
    }
"#;
const DETACH: &str = r#"
    #[inline(always)]
    pub(super) fn detach<T>(items: &mut [T]) -> (*mut T, usize) {
        let len = items.len();
        (items.as_mut_ptr(), len)
    }
"#;
const CLEANUP: &str = r#"
    struct Tail<T> {
        start: *mut T,
        remaining: usize,
    }
    impl<T> Tail<T> {
        #[inline(always)]
        fn finish(&mut self) {
            while self.remaining != 0 {
                let item = self.start;
                // Commit the advance before a destructor can unwind.
                self.remaining -= 1;
                self.start = unsafe { item.add(1) };
                unsafe { ::core::ptr::drop_in_place(item) };
            }
        }
    }
    impl<T> Drop for Tail<T> {
        #[inline(always)]
        fn drop(&mut self) {
            self.finish();
        }
    }
    #[inline(always)]
    pub(super) unsafe fn destroy<T>(parts: (*mut T, usize)) {
        if ::core::mem::needs_drop::<T>() {
            let mut tail = Tail { start: parts.0, remaining: parts.1 };
            tail.finish();
        }
    }
}
"#;

#[derive(PartialEq, Eq)]
enum Op {
    Destroy,
    Parts,
    Detach,
    Place,
    Annotation,
}
#[derive(PartialEq, Eq)]
struct Edit {
    end: usize,
    op: Op,
    element: String,
}
type Plan = BTreeMap<PathBuf, BTreeMap<usize, Edit>>;

fn plan(src: &Path, records: &str) -> Result<Plan> {
    let mut uses = BTreeMap::new();
    for key in records.lines().filter_map(|s| s.strip_prefix("slice_pointer_use\t")) {
        *uses.entry(key).or_insert(0usize) += 1;
    }
    let mut changes = Plan::new();
    for row in records.lines().filter_map(|s| s.strip_prefix("destroy_slice\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [lo, hi, element, origin @ ..] = fields.as_slice() else { bail!("invalid slice destruction evidence") };
        let mut add = |lo: &str, hi: &str, op: Op| -> Result<()> {
            let (file, start) = at(src, lo)?;
            let (other, end) = at(src, hi)?;
            ensure!(file == other && start < end, "invalid raw slice span");
            let edit = Edit { end, op, element: element.to_string() };
            ensure!(changes.entry(file).or_default().insert(start, edit).is_none(), "ambiguous slice handoff");
            Ok(())
        };
        add(lo, hi, Op::Destroy)?;
        match origin {
            ["parts", begin, end] => add(begin, end, Op::Parts)?,
            [kind @ ("borrow" | "place"), ty, end, init, last, key] => {
                ensure!(uses.get(key) == Some(&1), "slice pointer observed outside destruction at {lo}");
                add(ty, end, Op::Annotation)?;
                add(init, last, if *kind == "place" { Op::Place } else { Op::Detach })?;
            }
            _ => bail!("unexpected slice pointer origin"),
        }
    }
    Ok(changes)
}

fn unwrap_slice<'s>(s: &'s str, ty: &Type) -> Result<&'s str> {
    let Type::Slice(v) = ty else { bail!("expected a literal slice type") };
    s.get(v.elem.span().byte_range()).context("invalid element type coordinates")
}

fn path(s: &str, destroy: bool) -> Result<String> {
    let f = syn::parse_str::<syn::ExprPath>(s)?;
    ensure!(f.attrs.is_empty() && f.qself.is_none() && !s.contains(['\n', '\r', '!']), "unsupported slice path");
    let last = f.path.segments.last().context("missing callee")?;
    let method = if destroy { "destroy" } else { "parts" };
    let mut name = format!("crate::{MODULE}::{method}");
    if !last.arguments.is_empty() {
        let syn::PathArguments::AngleBracketed(args) = &last.arguments else { bail!("unsupported raw slice generics") };
        let Some(syn::GenericArgument::Type(ty)) = args.args.first() else { bail!("unsupported pointer type") };
        ensure!(args.args.len() == 1, "unsupported raw slice arguments");
        let arg = if destroy {
            unwrap_slice(s, ty)?
        } else {
            s.get(ty.span().byte_range()).context("invalid pointer argument")?
        };
        name.push_str(&format!("::<{arg}>"));
    }
    Ok(name)
}

// A macro argument can carry the original source span after expansion,
// even if the macro also stringifies it. Only touch complete local
// declarations and calls directly present in this file's syntax tree.
#[derive(Default)]
struct Direct {
    calls: BTreeMap<usize, usize>,
    values: BTreeMap<usize, usize>,
    types: BTreeMap<usize, usize>,
}

impl<'a> Visit<'a> for Direct {
    fn visit_expr_call(&mut self, e: &'a syn::ExprCall) {
        if let syn::Expr::Path(path) = e.func.as_ref() {
            let span = path.span().byte_range();
            self.calls.insert(span.start, span.end);
        }
        syn::visit::visit_expr_call(self, e);
    }
    fn visit_local(&mut self, l: &'a syn::Local) {
        if let syn::Pat::Type(ty) = &l.pat
            && let Some(init) = &l.init
        {
            let r = ty.ty.span().byte_range();
            self.types.insert(r.start, r.end);
            let r = init.expr.span().byte_range();
            self.values.insert(r.start, r.end);
        }
        syn::visit::visit_local(self, l);
    }
}

type Position = (PathBuf, usize);
type Chains = BTreeMap<Position, String>;
#[derive(Default)]
struct Expected {
    drops: Chains,
    // Position of the new detach call -> position of its input borrow.
    places: BTreeMap<Position, Position>,
}

fn chains(src: &Path, rows: &str, prefix: &str) -> Result<Chains> {
    let mut out = Chains::new();
    for row in rows.lines().filter_map(|row| row.strip_prefix(prefix)) {
        let (lo, chain) = row.split_once('\t').context("missing slice dereference evidence")?;
        ensure!(
            !chain.is_empty() && out.insert(at(src, lo)?, chain.to_string()).is_none(),
            "duplicate or empty slice dereference evidence"
        );
    }
    Ok(out)
}

fn edit(src: &Path, changes: Plan) -> Result<(Expected, Vec<Value>, String)> {
    let mut parts = false;
    let mut borrow = false;
    let mut expected = Expected::default();
    let mut sites = vec![];
    for (file, edits) in changes {
        let text = fs::read_to_string(&file)?;
        let mut code = String::new();
        let mut direct = Direct::default();
        direct.visit_file(&syn::parse_file(&text)?);
        let mut cursor = 0;
        for (start, Edit { end, op, element }) in edits {
            code.push_str(text.get(cursor..start).context("overlapping slice operations")?);
            let s = text.get(start..end).context("invalid slice coordinates")?;
            let spans = match op {
                Op::Destroy | Op::Parts => &direct.calls,
                Op::Detach | Op::Place => &direct.values,
                Op::Annotation => &direct.types,
            };
            ensure!(spans.get(&start) == Some(&end), "slice transfer requires a direct call or binding outside macros");
            let replacement = match op {
                Op::Destroy => {
                    expected.drops.insert((file.clone(), code.len()), element.clone());
                    path(s, true)?
                }
                Op::Parts => {
                    parts = true;
                    path(s, false)?
                }
                Op::Detach | Op::Place => {
                    if op == Op::Place {
                        expected.places.insert((file.clone(), code.len()), (file.clone(), start));
                    }
                    borrow = true;
                    format!("crate::{MODULE}::detach({s})")
                }
                Op::Annotation => {
                    let t = syn::parse_str::<syn::TypePtr>(s)?;
                    ensure!(
                        t.mutability.is_some() && !s.contains(['\n', '\r', '!']),
                        "expected a mutable slice pointer"
                    );
                    let t = unwrap_slice(s, &t.elem)?;
                    format!("(*mut {t}, usize)")
                }
            };
            sites.push(json!({"file":file.strip_prefix(src)?,"byte":start,"element":element,
                    "before":s,"after":replacement}));
            code.push_str(&replacement);
            cursor = end;
        }
        code.push_str(&text[cursor..]);
        fs::write(&file, code)?;
    }
    let mut helper = format!("\nmod {MODULE} {{\n");
    if parts {
        helper.push_str(PARTS);
    }
    if borrow {
        helper.push_str(DETACH);
    }
    helper.push_str(CLEANUP);
    let root = src.join("lib.rs");
    fs::write(&root, fs::read_to_string(&root)? + &helper)?;
    Ok((expected, sites, helper))
}

fn check(src: &Path, expected: &Expected, original: &str, records: &str) -> Result<()> {
    let before = chains(src, original, "detach_place\t")?;
    let after = chains(src, records, "detached_place\t")?;
    ensure!(
        before.len() == expected.places.len()
            && after.len() == before.len()
            && expected
                .places
                .iter()
                .all(|(new, old)| before.get(old).is_some_and(|path| after.get(new) == Some(path))),
        "changed dereference in slice destruction"
    );
    let mut found = Chains::new();
    for row in records.lines() {
        ensure!(!row.starts_with("destroy_slice\t"), "remaining slice destruction candidate");
        if let Some(t) = row.strip_prefix("destroyed_slice\t") {
            let (position, element) = t.split_once('\t').context("missing slice destruction type")?;
            ensure!(
                found.insert(at(src, position)?, element.to_string()).is_none(),
                "duplicate slice destruction result"
            );
        }
    }
    ensure!(expected.drops == found, "changed element type or callee in slice destruction");
    Ok(())
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, records: &str) -> Result<Value> {
    let edits = plan(src, records)?;
    let (other, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    let other = other.context("slice destruction requires both Rust configurations")?;
    ensure!(!edits.is_empty() && edits == plan(src, &other)?, "slice destruction varies under cfg(test)");
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    for file in files {
        ensure!(!fs::read_to_string(&file)?.contains(MODULE), "slice cleanup helper name collision");
    }
    let library = r.location_inputs(id, p, src, false)?;
    let tests = r.location_inputs(id, p, src, true)?;
    let imports = Inventory::capture(edits.keys().cloned().collect(), id, p, src, r)?;
    let (expected, sites, helper) = edit(src, edits)?;
    let removed = imports.clean(id, p, src, r)?;
    let mut after = vec![];
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        check(src, &expected, if test == p.test { records } else { &other }, &r.discover_mode(id, p, src, test)?)?;
        after.push(r.location_inputs(id, p, src, test)?);
    }
    let (tracked, unread) = crate::script::check_read_locations(&p.src, src, &[library, tests], &after)?;
    Ok(json!({"rule":"slice destruction","classification":"experimental","sites":sites,
        "destructors":expected.drops.len(),"argument_reborrows":expected.places.len(),"tracked_references":tracked,"unread_sources":unread,"removed_imports":removed,
        "helper_sha256":digest_bytes(helper.as_bytes()),
        "limit":"Only direct raw parts or an unobserved local converted from a fresh mutable slice or an explicit mutable reborrow through argument dereferences. Unsafe callers remain responsible for validity and ownership. Rattle aborts on panic."}))
}
