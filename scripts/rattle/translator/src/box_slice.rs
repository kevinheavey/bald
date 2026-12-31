//! Preserve the Global Box allocation and transfer it without allocating
//! a second buffer. In Rust and Rattle, an exact-capacity Vec already has
//! the layout required by into_boxed_slice. A raw pointer to a slice is
//! represented as its two inputs only at a direct handoff or through an
//! unobserved single-use local. A cast can also carry the element count
//! unchanged through a second local into a new box.
mod locals;
use crate::{
    graph::Package, import_cleanup::Inventory, reports::digest_bytes, resolve::Resolver, storage::at,
    test_scope::TestScope,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::{spanned::Spanned, visit::Visit};

const ALLOC: &str = "\nextern crate alloc as __rtalloc;\n";
const PARTS: &str = r#"
#[inline(always)]
fn __sp<T>(p: *mut T, len: usize) -> (*mut T, usize) { (p, len) }"#;
const RAW: &str = r#"
#[inline(always)]
unsafe fn __ob<T>(parts: (*mut T, usize)) -> crate::__rtalloc::boxed::Box<[T]> {
    let (p, len) = parts;
    unsafe { crate::__rtalloc::vec::Vec::<T>::from_raw_parts(p, len, len) }.into_boxed_slice()
}
"#;
const BORROWED: &str = r#"
#[inline(always)]
unsafe fn __om<T>(s: &mut [T]) -> crate::__rtalloc::boxed::Box<[T]> {
    let len = s.len();
    let p = s.as_mut_ptr();
    unsafe { crate::__rtalloc::vec::Vec::<T>::from_raw_parts(p, len, len) }.into_boxed_slice()
}
"#;
// Keep extension traits in the caller's module out of method resolution.
// Rust's Vec::into_parts is safe. Rattle makes the handoff unsafe because
// the buffer can hold linear values. No element reference is constructed.
const THIN: &str = r#"
use self::__rt_move_slice::__ix;
mod __rt_move_slice {
    #[inline(always)]
    #[expect(unused_unsafe, reason = "Rattle requires unsafe for Vec::into_parts")]
    pub(super) fn __ix<T>(boxed: crate::__rtalloc::boxed::Box<[T]>) -> *mut T {
        unsafe { boxed.into_vec().into_parts() }.0.as_ptr()
    }
}
"#;

// Moving into a Vec and taking its parts transfers the existing
// allocation. This does not allocate or drop a single element. Form the
// reference from the logical length, even for ZSTs with a larger capacity.
const LEAK: &str = r#"
use self::__rt_leak_slice::_l;
mod __rt_leak_slice {
    #[inline(always)]
    #[expect(unused_unsafe, reason = "Rattle requires unsafe for Vec::into_parts")]
    pub(super) fn _l<'a,T:'a>(boxed: crate::__rtalloc::boxed::Box<[T]>) -> &'a mut [T] {
        let (data, len, _) = unsafe { boxed.into_vec().into_parts() };
        // The box gave up exclusive ownership. The caller may later
        // recover it, just as after Box::leak on a Global allocation.
        unsafe { ::core::slice::from_raw_parts_mut(data.as_ptr(), len) }
    }
}
"#;

type Sites = BTreeMap<PathBuf, BTreeMap<usize, (usize, &'static str, String)>>;

// HIR can retain the source span of a macro's argument. Editing that
// argument could also change another expansion such as stringify!().
#[derive(Default)]
struct Direct(BTreeMap<usize, usize>);

impl<'a> Visit<'a> for Direct {
    fn visit_expr_call(&mut self, e: &'a syn::ExprCall) {
        if let syn::Expr::Path(path) = e.func.as_ref() {
            let range = path.span().byte_range();
            self.0.insert(range.start, range.end);
        }
        syn::visit::visit_expr_call(self, e);
    }
}

fn sites(src: &Path, records: &str) -> Result<Sites> {
    let mut sources = BTreeSet::new();
    for lo in records.lines().filter_map(|s| s.strip_prefix("boxed_source\t")) {
        ensure!(sources.insert(lo), "duplicate boxed slice result at {lo}");
    }
    let mut uses = BTreeMap::new();
    for key in records.lines().filter_map(|s| s.strip_prefix("slice_pointer_use\t")) {
        *uses.entry(key).or_insert(0usize) += 1;
    }
    let mut out = Sites::new();
    let mut add = |lo: &str, hi: &str, name: &'static str, element: &str| -> Result<()> {
        let (file, start) = at(src, lo)?;
        let (other, end) = at(src, hi)?;
        ensure!(file == other && start < end, "invalid box slice span");
        ensure!(
            out.entry(file).or_default().insert(start, (end, name, element.into())).is_none(),
            "duplicate box slice edit"
        );
        Ok(())
    };
    for row in records.lines().filter_map(|s| s.strip_prefix("boxed_call\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        match fields.as_slice() {
            [lo, hi, element] => add(lo, hi, "__om", element)?,
            [lo, hi, element, direction @ ("thin" | "__ib")] => {
                ensure!(sources.remove(*lo), "unresolved source of boxed slice at {lo}");
                add(lo, hi, if *direction == "thin" { "__ix" } else { "__ib" }, element)?;
            }
            [lo, hi, element, "leak"] => add(lo, hi, "_l", element)?,
            [lo, hi, element, "_bc"] => add(lo, hi, "_bc", element)?,
            [lo, hi, element, "__rp"] => add(lo, hi, "__rp", element)?,
            [lo, hi, element, "__ob"] => add(lo, hi, "__ob", element)?,
            [lo, hi, element, key, begin, end] => {
                ensure!(
                    *key == "direct" || uses.get(key) == Some(&1),
                    "slice pointer is observed outside the transfer at {lo}"
                );
                add(begin, end, "__sp", element)?;
                add(lo, hi, "__ob", element)?;
            }
            _ => bail!("invalid box slice evidence"),
        }
    }
    let mut syntax = BTreeMap::new();
    for row in records.lines().filter_map(|s| s.strip_prefix("boxed_type\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [lo, hi, key, consumer, element] = fields.as_slice() else { bail!("invalid raw slice type evidence") };
        ensure!(uses.get(key) == Some(&1), "slice pointer is observed outside the transfer at {lo}");
        let (path, start) = at(src, lo)?;
        let (following, next) = at(src, consumer)?;
        ensure!(path == following, "pointer used in another file");
        if !syntax.contains_key(&path) {
            let mut nodes = locals::Syntax::default();
            nodes.visit_file(&syn::parse_file(&fs::read_to_string(&path)?)?);
            syntax.insert(path.clone(), nodes);
        }
        syntax[&path].annotation(start, at(src, hi)?.1, next)?;
        add(lo, hi, "_", element)?;
    }
    if let Some(lo) = sources.first() {
        bail!("Box::into_raw slice metadata needs an immediate pointer cast or a checked transfer at {lo}");
    }
    Ok(out)
}

fn check(src: &Path, expected: &Sites, rows: &str) -> Result<()> {
    let mut wanted = BTreeMap::new();
    for (file, edits) in expected {
        for (lo, (_, op, ty)) in edits {
            if !matches!(*op, "__sp" | "_") {
                wanted.insert((file.clone(), *lo), (*op, ty.as_str()));
            }
        }
    }
    for row in rows.lines() {
        ensure!(!row.starts_with("boxed_call\t") && !row.starts_with("boxed_source\t"), "remaining raw slice transfer");
        if let Some(record) = row.strip_prefix("boxed_result\t") {
            let parts = record.split('\t').collect::<Vec<_>>();
            let [pos, method, ty] = parts.as_slice() else { bail!("invalid box slice result") };
            ensure!(
                wanted.remove(&at(src, pos)?) == Some((*method, *ty)),
                "changed box slice type or binding at {pos}"
            );
        }
    }
    ensure!(wanted.is_empty(), "missing box slice transfer");
    Ok(())
}

pub fn apply(src: &Path, id: &str, p: &Package, resolver: &Resolver<'_>, records: &str) -> Result<Value> {
    let edits = sites(src, records)?;
    let (other, _) = TestScope::inspect(id, p, resolver, || resolver.discover_mode(id, p, src, !p.test))?;
    let other = other.context("slice ownership requires both compiler configurations")?;
    ensure!(!edits.is_empty() && edits == sites(src, &other)?, "slice ownership differs under cfg(test)");
    let leaks = edits.values().flat_map(|rows| rows.values()).any(|(_, name, _)| *name == "_l");
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    for file in files {
        let source = fs::read_to_string(file)?;
        for name in source.split(|c: char| c != '_' && !c.is_alphanumeric()) {
            ensure!(
                !matches!(
                    name,
                    "__rtalloc"
                        | "__om"
                        | "__ob"
                        | "__sp"
                        | "__ix"
                        | "__rt_move_slice"
                        | "__rt_wide"
                        | "__ib"
                        | "_bc"
                        | "__rp"
                        | "__rt_wide_core"
                ) && !(leaks && matches!(name, "_l" | "__rt_leak_slice")),
                "box slice helper name collision: {name}"
            );
        }
    }
    let library = resolver.location_inputs(id, p, src, false)?;
    let tests = resolver.location_inputs(id, p, src, true)?;
    let mut imports = Inventory::capture(edits.keys().cloned().collect(), id, p, src, resolver)?;
    let mut ops = BTreeSet::new();
    let mut changes = vec![];
    for (file, rows) in &edits {
        let mut code = fs::read_to_string(file)?;
        let mut calls = Direct::default();
        let mut spans = locals::Syntax::default();
        let parsed = syn::parse_file(&code)?;
        calls.visit_file(&parsed);
        spans.visit_file(&parsed);
        let mut limit = code.len();
        for (&lo, (hi, name, element)) in rows.iter().rev() {
            ensure!(*hi <= limit, "overlapping box slice paths");
            let original = code.get(lo..*hi).context("invalid box slice path")?;
            let path = match *name {
                "_" => "_".to_owned(),
                "_bc" => spans.cast(lo, *hi)?,
                _ => {
                    ensure!(calls.0.get(&lo) == Some(hi), "box transfer requires a direct call outside macros at {lo}");
                    let _ = syn::parse_str::<syn::ExprPath>(original)?;
                    format!("crate::{name}")
                }
            };
            ensure!(
                original.is_ascii()
                    && !original.contains(['\n', '\r', '\t', '!', '#'])
                    && !original.contains("/*")
                    && original.len() >= path.len(),
                "cannot preserve box slice path coordinates at {lo}"
            );
            ops.insert(*name);
            changes.push(json!({"file":file.strip_prefix(src)?,"byte":lo,"element":element,"operation":name,"original":original}));
            code.replace_range(lo..*hi, &format!("{path:width$}", width = hi - lo));
            limit = lo;
        }
        fs::write(file, code)?;
    }
    let mut helper = ALLOC.to_owned();
    if ops.contains("__sp") {
        helper.push_str(PARTS);
    }
    if ops.contains("__ob") {
        helper.push_str(RAW);
    }
    if ops.contains("__om") {
        helper.push_str(BORROWED);
    }
    if ops.contains("__ix") {
        helper.push_str(THIN);
    }
    if ops.contains("_l") {
        helper.push_str(LEAK);
    }
    locals::helpers(&ops, &mut helper);
    let root = src.join("lib.rs");
    imports.append(&root, &helper)?;
    let removed = imports.clean(id, p, src, resolver)?;
    let mut after = vec![];
    for test in [false, true] {
        resolver.check_lints(id, p, src, test)?;
        check(src, &edits, &resolver.discover_mode(id, p, src, test)?)?;
        after.push(resolver.location_inputs(id, p, src, test)?);
    }
    let (tracked, unread) = crate::script::check_read_locations(&p.src, src, &[library, tests], &after)?;
    Ok(json!({"rule":"boxed slice ownership","classification":"experimental","sites":changes,
        "tracked_references":tracked,"unread_sources":unread,"removed_imports":removed,
        "helper_sha256":digest_bytes(helper.as_bytes()),"fixed_width":true,
        "limit":"The unsafe caller must transfer a uniquely owned Global allocation of the exact slice layout. Leaking a boxed slice preserves the allocation, element count and exclusive reference. A raw pointer leaving a box must lose metadata immediately or carry the element count unchanged to the next box. Rattle models vector capacities through isize::MAX, including zero-sized elements."}))
}

#[cfg(test)]
mod tests;
