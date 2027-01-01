//! A private two-arm Copy union inside UnsafeCell. A closed application
//! supplies the dimensions, and every original dereference stays unsafe.
//! The compiler does not prove which member is active or who may write.
use crate::{graph::Package, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::Path,
};
use syn::{Expr, Item, spanned::Spanned, visit::Visit};

#[cfg(test)]
mod clients;
#[cfg(test)]
mod tests;

const MANIFEST: &str = "cell-union.json";

pub fn observations(dir: &Path) -> Result<BTreeMap<String, BTreeSet<String>>> {
    let mut found = BTreeMap::<String, BTreeSet<String>>::new();
    let enabled = dir.join("observe-cells").is_file();
    let mut units = 0;
    for file in fs::read_dir(dir)? {
        let path = file?.path();
        if enabled && path.extension().is_some_and(|ext| ext == "reach") {
            ensure!(path.with_extension("cells").is_file(), "missing union observation for {}", path.display());
            units += 1;
        }
        if path.extension().is_none_or(|ext| ext != "cells") {
            continue;
        }
        ensure!(path.with_extension("reach").is_file(), "union observation without a compiler unit");
        for row in fs::read_to_string(path)?.lines() {
            let (id, rest) = row.split_once('\t').context("invalid cell observation")?;
            found.entry(id.into()).or_default().insert(rest.into());
        }
    }
    ensure!(!enabled || units != 0, "no units checked for union layouts");
    Ok(found)
}

struct Layout<'a> {
    slot: &'a str,
    owner: &'a str,
    arms: [&'a str; 2],
    members: [(usize, usize); 2],
    size: usize,
    align: usize,
}

impl<'a> Layout<'a> {
    fn read(rows: &'a BTreeSet<String>) -> Result<Self> {
        ensure!(rows.len() == 1, "expected one concrete union layout");
        let fields = rows.first().unwrap().split('\t').collect::<Vec<_>>();
        let [slot, owner, bytes, alignment, a, "0", sa, aa, b, "0", sb, ab] = fields.as_slice() else {
            bail!("expected two union fields at byte zero")
        };
        let size: usize = bytes.parse()?;
        let align: usize = alignment.parse()?;
        let mut largest = 0;
        let mut strictest = 1;
        let mut members = [(0, 0); 2];
        for (i, (s, a)) in [(sa, aa), (sb, ab)].into_iter().enumerate() {
            let width: usize = s.parse()?;
            let needed: usize = a.parse()?;
            ensure!(needed.is_power_of_two() && width.is_multiple_of(needed), "invalid union field layout");
            members[i] = (width, needed);
            largest = largest.max(width);
            strictest = strictest.max(needed);
        }
        ensure!(
            size > 0
                && size <= isize::MAX as usize
                // Stock Rattle's MAX_WRITTEN_ALIGN, even on x86-64.
                && align <= 4096
                && align == strictest
                && largest.checked_next_multiple_of(align) == Some(size),
            "unexpected union layout"
        );
        Ok(Self { slot, owner, arms: [a, b], members, size, align })
    }

    fn storage(&self, item: &syn::ItemUnion) -> Result<String> {
        let params = item.generics.type_params().collect::<Vec<_>>();
        ensure!(
            item.ident == self.slot
                && matches!(item.vis, syn::Visibility::Inherited)
                && item.attrs.is_empty()
                && params.len() == 2
                && item.generics.params.len() == 2
                && item.generics.where_clause.is_none()
                && item.fields.named.len() == 2,
            "expected a private, plain two-parameter union"
        );
        for (i, (param, field)) in params.iter().zip(&item.fields.named).enumerate() {
            ensure!(
                param.attrs.is_empty()
                    && param.default.is_none()
                    && param.bounds.len() == 1
                    && matches!(param.bounds.first(),Some(syn::TypeParamBound::Trait(t)) if t.path.is_ident("Copy"))
                    && field.attrs.is_empty()
                    && matches!(field.vis, syn::Visibility::Inherited)
                    && field.ident.as_ref().is_some_and(|n| n == self.arms[i])
                    && matches!(&field.ty,syn::Type::Path(t) if t.qself.is_none() && t.path.is_ident(&param.ident)),
                "expected direct Copy union members"
            );
        }
        let Self { slot, size, align, members: [(sa, aa), (sb, ab)], .. } = self;
        // MaybeUninit<B> could discard seed bytes in B's padding on a
        // typed move. A byte array has no padding. No reference to the
        // entire array or the inactive arm is created by the projection.
        Ok(format!(
            r#"#[repr(C, align({align}))]
struct {slot}<A: ::core::marker::Copy, B: ::core::marker::Copy> {{
    __rt_bytes: ::core::mem::MaybeUninit<[u8; {size}]>,
    __rt_types: ::core::marker::PhantomData<(A, B)>,
}}
impl<A: ::core::marker::Copy, B: ::core::marker::Copy> {slot}<A, B> {{
    #[inline(always)]
    const fn __rt_seed(value: A) -> Self {{
        Self::__rt_layout();
        let mut slot = Self {{
            __rt_bytes: ::core::mem::MaybeUninit::uninit(),
            __rt_types: ::core::marker::PhantomData,
        }};
        // SAFETY: first repr(C) field, checked extent and alignment.
        unsafe {{ ::core::ptr::write(slot.__rt_bytes.as_mut_ptr().cast::<A>(), value) }};
        slot
    }}
    #[inline(always)]
    const fn __rt_layout() {{
        ::core::assert!(::core::mem::size_of::<A>() == {sa});
        ::core::assert!(::core::mem::align_of::<A>() == {aa});
        ::core::assert!(::core::mem::size_of::<B>() == {sb});
        ::core::assert!(::core::mem::align_of::<B>() == {ab});
        ::core::assert!(::core::mem::size_of::<Self>() == {size});
        ::core::assert!(::core::mem::align_of::<Self>() == {align});
    }}
    #[inline(always)]
    const fn __rt_first(ptr: *mut Self) -> *mut A {{ Self::__rt_layout(); ptr.cast::<A>() }}
    #[inline(always)]
    const fn __rt_second(ptr: *mut Self) -> *mut B {{ Self::__rt_layout(); ptr.cast::<B>() }}
}}"#
        ))
    }
}

#[derive(PartialEq, Eq)]
struct Access {
    init: bool,
    field: String,
    span: Range<usize>,
}
#[derive(Default, PartialEq, Eq)]
struct Sites {
    accesses: BTreeMap<usize, Access>,
    cells: BTreeMap<usize, String>,
}

impl Sites {
    fn is_empty(&self) -> bool {
        self.accesses.is_empty() && self.cells.is_empty()
    }
}

fn evidence(src: &Path, rows: &str, layout: &Layout<'_>) -> Result<Sites> {
    let mut sites = Sites::default();
    let offset = |loc: &str| -> Result<usize> {
        let (file, byte) = at(src, loc)?;
        ensure!(file == src.join("lib.rs"), "cell access outside the crate root");
        Ok(byte)
    };
    for row in rows.lines().filter_map(|s| s.strip_prefix("cell_owner\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [slot, field, loc] = fields.as_slice() else { bail!("invalid cell owner evidence") };
        if *slot == layout.slot {
            ensure!(sites.cells.insert(offset(loc)?, field.to_string()).is_none(), "duplicate cell access");
        }
    }
    for row in rows.lines().filter_map(|s| s.strip_prefix("cell_union\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [name, kind, field, location, start, end] = fields.as_slice() else { bail!("invalid union evidence") };
        if *name != layout.slot {
            continue;
        }
        ensure!(matches!(*kind, "init" | "cell") && layout.arms.contains(field), "unsupported union access");
        let site = Access { init: *kind == "init", field: field.to_string(), span: offset(start)?..offset(end)? };
        ensure!(sites.accesses.insert(offset(location)?, site).is_none(), "duplicate union access");
    }
    Ok(sites)
}

// The only accepted uses are a seed literal, reads through the actual
// UnsafeCell::get and a direct assignment of a local Copy value. Keep
// the unsafe context around each access. In particular, no shared borrow
// of the union is used to obtain a pointer for a write.
struct Places<'a> {
    layout: &'a Layout<'a>,
    cell: &'a syn::Ident,
    sites: Sites,
    edits: Vec<(Range<usize>, String)>,
    counts: [usize; 4],
}

fn simple(e: &Expr) -> bool {
    matches!(e,Expr::Path(p) if p.qself.is_none() && p.attrs.is_empty() && p.path.get_ident().is_some())
}

impl Places<'_> {
    fn place(&mut self, f: &syn::ExprField, assignment: Option<(&syn::ExprAssign, &syn::Ident)>) {
        let syn::Member::Named(member) = &f.member else { return };
        let byte = member.span().byte_range().start;
        let Some(site) = self.sites.accesses.get(&byte) else { return };
        let Expr::Paren(paren) = f.base.as_ref() else { return };
        let Expr::Unary(deref) = paren.expr.as_ref() else { return };
        let Expr::MethodCall(get) = deref.expr.as_ref() else { return };
        let Expr::Field(cell) = get.receiver.as_ref() else { return };
        let syn::Member::Named(cell_name) = &cell.member else { return };
        let Expr::Path(this) = cell.base.as_ref() else { return };
        let field_location = cell_name.span().byte_range().start;
        if cell_name != self.cell
            || self.sites.cells.get(&field_location).is_none_or(|name| cell_name != name)
            || !this.path.is_ident("self")
            || !this.attrs.is_empty()
            || !cell.attrs.is_empty()
            || !get.attrs.is_empty()
            || get.method != "get"
            || get.turbofish.is_some()
            || !get.args.is_empty()
            || !matches!(deref.op, syn::UnOp::Deref(_))
            || !deref.attrs.is_empty()
            || !paren.attrs.is_empty()
            || !f.attrs.is_empty()
            || site.init
            || site.span != f.span().byte_range()
            || member != &site.field
        {
            return;
        }
        let index = usize::from(site.field == self.layout.arms[1]);
        let method = if index == 0 { "__rt_first" } else { "__rt_second" };
        let slot = self.layout.slot;
        let pointer = format!("crate::{slot}::{method}(self.{cell_name}.get())");
        if let Some((assign, value)) = assignment {
            if index == 0 {
                return;
            }
            // The right side is a plain local. The left side has no
            // effect apart from forming the pointer. Never load or drop
            // a destination whose old active member is different.
            self.edits.push((assign.span().byte_range(), format!("::core::ptr::write({pointer}, {value})")));
            self.counts[3] += 1;
        } else {
            self.edits.push((site.span.clone(), format!("*{pointer}")));
            self.counts[index + 1] += 1;
        }
        self.sites.accesses.remove(&byte);
        self.sites.cells.remove(&field_location);
    }
}

impl<'ast> Visit<'ast> for Places<'_> {
    fn visit_expr_struct(&mut self, literal: &'ast syn::ExprStruct) {
        if literal.path.is_ident(self.layout.slot)
            && literal.attrs.is_empty()
            && literal.rest.is_none()
            && literal.qself.is_none()
            && literal.fields.len() == 1
            && let Some(field) = literal.fields.first()
            && field.attrs.is_empty()
            && field.colon_token.is_none()
            && let syn::Member::Named(member) = &field.member
            && member == self.layout.arms[0]
            && simple(&field.expr)
            && let byte = member.span().byte_range().start
            && let Some(site) = self.sites.accesses.get(&byte)
            && site.init
            && site.field == self.layout.arms[0]
            && site.span == literal.span().byte_range()
        {
            self.edits.push((site.span.clone(), format!("crate::{}::__rt_seed({member})", self.layout.slot)));
            self.counts[0] += 1;
            self.sites.accesses.remove(&byte);
        }
        syn::visit::visit_expr_struct(self, literal);
    }
    fn visit_expr_unsafe(&mut self, block: &'ast syn::ExprUnsafe) {
        // Accept only the tail of a single-expression unsafe block.
        // Reject borrowed places, projections, compound writes and
        // conditional statements even when the HIR field is unchanged.
        if block.attrs.is_empty()
            && let [syn::Stmt::Expr(e, None)] = block.block.stmts.as_slice()
        {
            match e {
                Expr::Field(f) => self.place(f, None),
                Expr::Assign(a) if a.attrs.is_empty() && simple(&a.right) => {
                    if let Expr::Field(f) = a.left.as_ref()
                        && let Expr::Path(p) = a.right.as_ref()
                        && let Some(value) = p.path.get_ident()
                    {
                        self.place(f, Some((a, value)));
                    }
                }
                _ => (),
            }
        }
        syn::visit::visit_expr_unsafe(self, block);
    }
}

fn owner_field<'a>(file: &'a syn::File, layout: &Layout<'_>) -> Result<&'a syn::Ident> {
    let owner = file
        .items
        .iter()
        .find_map(|i| match i {
            Item::Struct(s) if s.ident == layout.owner => Some(s),
            _ => None,
        })
        .context("missing union owner")?;
    let mut fields = owner.fields.iter().filter_map(|field| {
        let syn::Type::Path(ty) = &field.ty else { return None };
        let outer = ty.path.segments.last()?;
        let syn::PathArguments::AngleBracketed(args) = &outer.arguments else { return None };
        let syn::GenericArgument::Type(syn::Type::Path(inner)) = args.args.first()? else { return None };
        (field.attrs.is_empty()
            && matches!(field.vis, syn::Visibility::Inherited)
            && ty.qself.is_none()
            && outer.ident == "UnsafeCell"
            && args.args.len() == 1
            && inner.qself.is_none()
            && inner.path.segments.len() == 1
            && inner.path.segments.first()?.ident == layout.slot)
            .then_some(field.ident.as_ref()?)
    });
    let name = fields.next().context("expected a private UnsafeCell field")?;
    ensure!(fields.next().is_none(), "ambiguous cell owner");
    Ok(name)
}

// Only the declaration, the enclosing field and the seed literal may
// name the union, including in disabled modules and unexpanded macros.
fn mentions(tokens: proc_macro2::TokenStream, slot: &str) -> usize {
    use proc_macro2::TokenTree;
    use syn::ext::IdentExt;
    tokens
        .into_iter()
        .map(|t| match t {
            TokenTree::Ident(id) => usize::from(id.unraw() == slot),
            TokenTree::Group(g) => mentions(g.stream(), slot),
            _ => 0,
        })
        .sum()
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<Value> {
    let layout = Layout::read(&p.cell_layouts)?;
    let inspect = |test| evidence(src, &r.discover_mode(id, p, src, test)?, &layout);
    let sites = inspect(false)?;
    ensure!(sites == inspect(true)?, "cell union differs under cfg(test)");
    crate::script::check_locations(src)?;
    let root = src.join("lib.rs");
    let mut text = fs::read_to_string(&root)?;
    let file = syn::parse_file(&text)?;
    let union = file
        .items
        .iter()
        .find_map(|item| match item {
            Item::Union(u) if u.ident == layout.slot => Some(u),
            _ => None,
        })
        .context("missing captured union")?;
    let storage = layout.storage(union)?;
    let cell = owner_field(&file, &layout)?;
    let mut files = Vec::new();
    crate::specialize::files(src, &mut files)?;
    for f in files {
        let code = fs::read_to_string(&f)?;
        let tokens = code.parse().map_err(|_| anyhow::anyhow!("invalid cell source"))?;
        ensure!(mentions(tokens, layout.slot) == if f == root { 3 } else { 0 }, "unexpected use of the union type");
        ensure!(
            !["__rt_layout", "__rt_seed", "__rt_first", "__rt_second", "__rt_bytes", "__rt_types"]
                .iter()
                .any(|name| code.contains(name)),
            "union helper name collision"
        );
    }
    let mut places = Places { layout: &layout, cell, sites, edits: vec![], counts: [0; 4] };
    places.visit_file(&file);
    ensure!(
        places.sites.is_empty() && places.counts == [1, 1, 2, 1],
        "expected seed construction, seed read, two value reads and one value write, got {:?}",
        places.counts
    );
    places.edits.push((union.span().byte_range(), storage));
    places.edits.sort_by_key(|(range, _)| range.start);
    let mut end = text.len();
    for (range, replacement) in places.edits.iter().rev() {
        ensure!(range.end <= end, "overlapping union edits");
        text.replace_range(range.clone(), replacement);
        end = range.start;
    }
    syn::parse_file(&text)?;
    fs::write(root, text)?;
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        ensure!(inspect(test)?.is_empty(), "unresolved union operations");
    }
    let report = json!({"rule":"closed UnsafeCell union","classification":"experimental",
        "slot":layout.slot,"owner":layout.owner,"size":layout.size,"alignment":layout.align,
        "members":layout.members,"observations":p.cell_layouts,"edits":places.edits,
        "limit":"Selected layouts only. Validity, field activity, publication and disjoint access remain caller obligations."});
    crate::save_json(&src.parent().context("missing cell consumer")?.join(MANIFEST), &report)?;
    Ok(report)
}

// The package digest covers the manifest. Rebind a closed projection to
// the release report before allowing a driver to instantiate its types.
pub fn replay(package: &Path, measured: &Value) -> Result<BTreeSet<String>> {
    let path = package.join(MANIFEST);
    if measured.is_null() {
        ensure!(!path.try_exists()?, "missing union layout in release capture");
        return Ok(BTreeSet::new());
    }
    let manifest: Value = serde_json::from_slice(&fs::read(path)?)?;
    let rows = serde_json::from_value(measured.clone())?;
    let layout = Layout::read(&rows)?;
    ensure!(
        manifest["observations"] == *measured
            && manifest["slot"] == layout.slot
            && manifest["owner"] == layout.owner
            && manifest["members"] == json!(layout.members)
            && manifest["alignment"] == layout.align
            && manifest["size"] == layout.size,
        "generated union differs from release capture"
    );
    Ok(rows)
}

pub fn check_client(dir: &Path, selected: &BTreeMap<&str, &BTreeSet<String>>) -> Result<Value> {
    ensure!(dir.join("observe-cells").is_file(), "client has no union layout capture");
    let rows = observations(dir)?;
    for (name, expected) in selected {
        if let Some(found) = rows.get(*name) {
            ensure!(found.is_subset(expected), "client requires a different union layout for {name}");
        }
    }
    Ok(json!({"captured":selected,"observed":rows}))
}
