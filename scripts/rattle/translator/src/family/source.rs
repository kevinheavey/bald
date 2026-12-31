//! Only select an unexported function, enum of shared borrows and sole
//! consuming method. Use the type parameter's declaration in each item,
//! so the three spellings need not agree. Never substitute identifiers
//! in a value path or in a macro.
use super::*;
use std::ops::Range;
use syn::{
    GenericArgument, GenericParam, Generics, Ident, Item, ItemEnum, ItemFn, ItemImpl, PathArguments, Signature, Type,
    Visibility, spanned::Spanned, visit::Visit,
};

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Plan {
    pub fun: String,
    pub data: String,
    pub param: usize,
    pub calls: BTreeMap<usize, String>,
    pub control: String,
    pub output: String,
}

type Edit = (Range<usize>, String);

fn replace(text: &str, part: Range<usize>, mut edits: Vec<Edit>) -> Result<String> {
    let mut result = text.get(part.clone()).context("invalid item span")?.to_owned();
    edits.sort_by_key(|e| e.0.start);
    let mut end = part.end;
    for (at, value) in edits.into_iter().rev() {
        ensure!(
            part.start <= at.start && at.end <= end && text.get(at.clone()).is_some(),
            "overlapping type specialization"
        );
        end = at.start;
        result.replace_range(at.start - part.start..at.end - part.start, &value);
    }
    Ok(result)
}

fn ordinary(f: &Signature) -> bool {
    f.constness.is_none()
        && f.unsafety.is_none()
        && f.asyncness.is_none()
        && f.abi.is_none()
        && f.variadic.is_none()
        && !f.ident.to_string().starts_with("r#")
}

fn parameter(g: &Generics) -> Option<(usize, &Ident, Range<usize>)> {
    let mut found = None;
    for (i, p) in g.params.iter().enumerate() {
        let GenericParam::Type(t) = p else {
            continue;
        };
        if t.bounds.len() == 1
            && let syn::TypeParamBound::Trait(b) = t.bounds.first()?
            && matches!(b.modifier, syn::TraitBoundModifier::Maybe(_))
            && b.path.is_ident("Sized")
            && t.attrs.is_empty()
            && t.default.is_none()
        {
            if found.is_some() {
                return None;
            }
            let span = if g.params.len() == 1 {
                g.lt_token?.span.byte_range().start..g.gt_token?.span.byte_range().end
            } else if let Some(next) = g.params.get(i + 1) {
                p.span().byte_range().start..next.span().byte_range().start
            } else {
                g.params.get(i - 1)?.span().byte_range().end..g.gt_token?.span.byte_range().start
            };
            found = Some((i, &t.ident, span));
        }
    }
    found
}

fn borrowed(data: &ItemEnum) -> Option<(&Ident, Range<usize>)> {
    let (i, param, span) = parameter(&data.generics)?;
    let GenericParam::Lifetime(life) = data.generics.params.first()? else {
        return None;
    };
    if i != 1
        || data.generics.params.len() != 2
        || !data.attrs.is_empty()
        || !life.bounds.is_empty()
        || !matches!(data.vis, Visibility::Inherited)
        || data.generics.where_clause.is_some()
        || data.variants.is_empty()
        || data.ident.to_string().starts_with("r#")
    {
        return None;
    }
    for v in &data.variants {
        if !v.attrs.is_empty() || v.discriminant.is_some() || v.fields.is_empty() {
            return None;
        }
        for f in &v.fields {
            let Type::Reference(r) = &f.ty else {
                return None;
            };
            if !f.attrs.is_empty()
                || r.mutability.is_some()
                || r.lifetime.as_ref()? != &life.lifetime
                || !matches!(&*r.elem,Type::Path(ty) if ty.qself.is_none() && ty.path.is_ident(param))
            {
                return None;
            }
        }
    }
    Some((param, span))
}

fn implementation<'a>(imp: &'a ItemImpl, data: &Ident) -> Option<(&'a Ident, Vec<Edit>)> {
    let (0, param, decl) = parameter(&imp.generics)? else {
        return None;
    };
    if imp.generics.params.len() != 1
        || imp.generics.where_clause.is_some()
        || !imp.attrs.is_empty()
        || imp.trait_.is_some()
        || imp.unsafety.is_some()
    {
        return None;
    }
    let [syn::ImplItem::Fn(method)] = imp.items.as_slice() else {
        return None;
    };
    let receiver = method.sig.receiver()?;
    if !ordinary(&method.sig)
        || !method.attrs.is_empty()
        || !matches!(method.vis, Visibility::Inherited)
        || receiver.reference.is_some()
        || receiver.colon_token.is_some()
    {
        return None;
    }
    let Type::Path(t) = &*imp.self_ty else {
        return None;
    };
    let seg = t.path.segments.first()?;
    if t.qself.is_some() || t.path.leading_colon.is_some() || t.path.segments.len() != 1 || seg.ident != *data {
        return None;
    }
    let PathArguments::AngleBracketed(a) = &seg.arguments else {
        return None;
    };
    let GenericArgument::Lifetime(l) = a.args.first()? else {
        return None;
    };
    if a.args.len() != 2
        || l.ident != "_"
        || !matches!(a.args.last()?,GenericArgument::Type(Type::Path(ty)) if ty.qself.is_none() && ty.path.is_ident(param))
    {
        return None;
    }
    Some((
        param,
        vec![(decl, String::new()), (l.span().byte_range().end..a.gt_token.span.byte_range().start, String::new())],
    ))
}

struct Substitute<'a> {
    name: &'a Ident,
    value: &'a str,
    edits: Vec<Edit>,
    invalid: bool,
}
impl<'ast> Visit<'ast> for Substitute<'_> {
    fn visit_type_path(&mut self, t: &'ast syn::TypePath) {
        if t.qself.is_none() && t.path.is_ident(self.name) {
            self.edits.push((t.span().byte_range(), self.value.to_owned()));
        } else {
            syn::visit::visit_type_path(self, t);
        }
    }
    fn visit_ident(&mut self, id: &'ast Ident) {
        self.invalid |= id == self.name;
    }
    fn visit_macro(&mut self, _: &'ast syn::Macro) {
        self.invalid = true;
    }
    fn visit_item(&mut self, _: &'ast Item) {
        self.invalid = true;
    }
    fn visit_attribute(&mut self, _: &'ast syn::Attribute) {
        self.invalid = true;
    }
    fn visit_expr_const(&mut self, _: &'ast syn::ExprConst) {
        self.invalid = true;
    }
    fn visit_expr_unsafe(&mut self, _: &'ast syn::ExprUnsafe) {
        self.invalid = true;
    }
    fn visit_expr_async(&mut self, _: &'ast syn::ExprAsync) {
        self.invalid = true;
    }
}

fn specialize(input: &str, part: Range<usize>, name: &Ident, value: &str, edits: Vec<Edit>) -> Result<String> {
    // Remove the parameter declarations first. Reparse the isolated
    // declaration so references to the parameter are the only legal uses.
    let item = replace(input, part, edits)?;
    let mut visitor = Substitute { name, value, edits: vec![], invalid: false };
    syn::visit::visit_item(&mut visitor, &syn::parse_str::<Item>(&item)?);
    ensure!(!visitor.invalid, "private specialization has an unsupported type use or nested declaration");
    replace(&item, 0..item.len(), visitor.edits)
}

#[derive(Default)]
struct Paths(BTreeSet<String>);
impl<'ast> Visit<'ast> for Paths {
    fn visit_path(&mut self, p: &'ast syn::Path) {
        if p.leading_colon.is_none() && p.segments.len() == 2 {
            self.0.insert(p.segments[0].ident.to_string());
        }
        syn::visit::visit_path(self, p);
    }
}

fn pieces<'a>(f: &ItemFn, tree: &'a syn::File) -> Option<(&'a ItemEnum, &'a ItemImpl)> {
    let mut paths = Paths::default();
    paths.visit_block(&f.block);
    let mut pairs = tree.items.iter().filter_map(|item| {
        let Item::Enum(data) = item else {
            return None;
        };
        if !paths.0.contains(&data.ident.to_string()) {
            return None;
        }
        borrowed(data)?;
        let mut methods = tree.items.iter().filter_map(|i| {
            let Item::Impl(imp) = i else {
                return None;
            };
            implementation(imp, &data.ident)?;
            Some(imp)
        });
        let imp = methods.next()?;
        methods.next().is_none().then_some((data, imp))
    });
    let pair = pairs.next()?;
    pairs.next().is_none().then_some(pair)
}

fn calls(src: &Path, rows: &str, name: &Ident, index: usize) -> Result<BTreeMap<usize, String>> {
    let root = src.join("lib.rs");
    let mut out = BTreeMap::new();
    for row in rows.lines().filter_map(|s| s.strip_prefix("family_call\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [func, call, pos, key] = fields.as_slice() else { bail!("invalid private specialization call") };
        if pos.parse::<usize>()? != index || at(src, func)? != (root.clone(), name.span().byte_range().start) {
            continue;
        }
        let (file, offset) = at(src, call)?;
        ensure!(
            file == root && out.insert(offset, key.to_string()).is_none(),
            "duplicate or non-root private specialization call"
        );
    }
    Ok(out)
}

pub(super) fn plan(src: &Path, input: &str, rows: &str) -> Result<Option<Plan>> {
    let tree = syn::parse_file(input)?;
    let mut plan = None;
    for item in &tree.items {
        let Item::Fn(f) = item else {
            continue;
        };
        if !ordinary(&f.sig)
            || !f.attrs.is_empty()
            || !matches!(f.vis, Visibility::Inherited)
            || !f.sig.generics.params.iter().all(|p| matches!(p, GenericParam::Type(_)))
        {
            continue;
        }
        let Some((index, param, decl)) = parameter(&f.sig.generics) else {
            continue;
        };
        let Some((data, imp)) = pieces(f, &tree) else {
            continue;
        };
        let calls = calls(src, rows, &f.sig.ident, index)?;
        if calls.is_empty() {
            continue;
        }
        ensure!(plan.is_none(), "multiple private specialization families");
        ensure!(!input.contains("__bald_borrow_"), "reserved private specialization module");
        let (enum_name, enum_decl) = borrowed(data).unwrap();
        let (impl_name, impl_edits) = implementation(imp, &data.ident).unwrap();
        let mut control = input.to_owned();
        let fun = f.sig.ident.to_string();
        let mut modules = String::new();
        for key in calls.values().collect::<BTreeSet<_>>() {
            let ty = match key.as_str() {
                "str" => "str",
                "os" => "::std::ffi::OsStr",
                "bytes" => "[u8]",
                "path" => "::std::path::Path",
                _ => bail!("unknown private specialization type"),
            };
            let a =
                specialize(input, data.span().byte_range(), enum_name, ty, vec![(enum_decl.clone(), String::new())])?;
            let b = specialize(input, imp.span().byte_range(), impl_name, ty, impl_edits.clone())?;
            let c = specialize(input, f.span().byte_range(), param, ty, vec![(decl.clone(), String::new())])?;
            let module = format!("\nmod __bald_borrow_{key} {{\n{a}\n{b}\npub(super) {c}\n}}\n");
            control.push_str("\n#[allow(dead_code)]");
            control.push_str(&module);
            modules.push_str(&module);
            // Keep a one-segment path at the call. Extra segments change
            // rustc's local HIR numbering for closure arguments, including
            // the lint roots recorded in the untouched closure bodies.
            modules.push_str(&format!("use crate::__bald_borrow_{key}::{fun} as __bald_borrow_call_{key};\n"));
        }
        let mut edits = vec![];
        for span in [data.span(), imp.span(), f.span()] {
            let range = span.byte_range();
            let empty = "\n".repeat(input[range.clone()].matches('\n').count());
            edits.push((range, empty));
        }
        for (&start, key) in &calls {
            let range = start..start.checked_add(fun.len()).context("invalid call position")?;
            ensure!(input.get(range.clone()) == Some(&fun), "private specialization call spelling changed");
            edits.push((range, format!("__bald_borrow_call_{key}")));
        }
        let output = replace(input, 0..input.len(), edits)? + &modules;
        plan = Some(Plan { fun, data: data.ident.to_string(), param: index, calls, control, output });
    }
    Ok(plan)
}
