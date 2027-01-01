//! Honor explicit size assertions on dense, named records containing
//! byte owners. The Rust and Rattle layout algorithms can differ when
//! they combine tags of different widths with opaque owners. Keep the
//! size assertion, constrain all field offsets, and keep declaration
//! order observable through drops and the original built-in derives.
use super::{BTreeMap, BTreeSet, Changes, Context, Result, Span, Value, bail, coords, ensure, json, part};
use std::fmt::Write;
use syn::{Expr, GenericArgument, Item, ItemStruct, PathArguments, Type, punctuated::Punctuated, spanned::Spanned};

#[derive(Debug, Eq, PartialEq)]
struct Field {
    name: String,
    offset: usize,
    size: usize,
    align: usize,
    drops: bool,
}

#[derive(Debug, Eq, PartialEq)]
struct Record {
    owner: String,
    guard: usize,
    name: String,
    size: usize,
    align: usize,
    fields: Vec<Field>,
    derives: BTreeSet<String>,
}

#[derive(Default)]
pub(super) struct Sites(BTreeMap<Span, (Record, BTreeSet<bool>)>);

impl Sites {
    pub(super) fn add(&mut self, at: Span, path: &str, guard: usize, facts: &[&str]) -> Result<()> {
        let [name, size, align, fields, test, traits] = facts else { bail!("invalid byte record") };
        let fields = fields
            .split(',')
            .map(|field| {
                let bits = field.split(':').collect::<Vec<_>>();
                let [name, offset, size, align, drops] = bits.as_slice() else { bail!("invalid byte field") };
                Ok(Field {
                    name: (*name).to_owned(),
                    offset: offset.parse()?,
                    size: size.parse()?,
                    align: align.parse()?,
                    drops: drops.parse()?,
                })
            })
            .collect::<Result<Vec<_>>>()?;
        let mut derives = traits.split(',').filter(|s| !s.is_empty()).map(str::to_owned).collect::<BTreeSet<_>>();
        ensure!(derives.remove("StructuralPartialEq") == derives.contains("PartialEq"), "incomplete equality evidence");
        let item = Record {
            guard,
            owner: path.to_owned(),
            name: (*name).to_owned(),
            size: size.parse()?,
            align: align.parse()?,
            fields,
            derives,
        };
        let test = test.parse()?;
        if let Some((before, seen)) = self.0.get_mut(&at) {
            ensure!(*before == item && seen.insert(test), "different or repeated byte record observations");
        } else {
            self.0.insert(at, (item, BTreeSet::from([test])));
        }
        Ok(())
    }

    pub(super) fn apply(mut self, tree: &syn::File, text: &str, edits: &mut Changes) -> Result<Vec<Value>> {
        let mut reports = vec![];
        for decl in &tree.items {
            let Item::Struct(s) = decl else { continue };
            let Some((layout, seen)) = self.0.remove(&coords(&s.ident)) else { continue };
            if seen.len() != 2 || !guarded(tree, &layout) {
                continue;
            }
            if let Some(report) = layout.emit(s, text, edits)? {
                reports.push(report);
            }
        }
        Ok(reports)
    }
}

// Restrict this rule to explicit, positive compile-time size checks.
// In particular, a runtime size query cannot trigger a rearrangement.
fn checked(expr: &Expr, r: &Record) -> bool {
    let Expr::Binary(b) = expr else { return false };
    match b.op {
        syn::BinOp::And(_) => checked(&b.left, r) || checked(&b.right, r),
        syn::BinOp::Eq(_) => {
            let (Expr::Call(call), Expr::Lit(value)) = (&*b.left, &*b.right) else { return false };
            let Expr::Path(f) = &*call.func else { return false };
            let Some(p) = f.path.segments.last() else { return false };
            let PathArguments::AngleBracketed(args) = &p.arguments else { return false };
            call.span().byte_range().start == r.guard
                && call.args.is_empty()
                && p.ident == "size_of"
                && args.args.len() == 1
                && matches!(args.args.first(),Some(GenericArgument::Type(Type::Path(t))) if t.path.is_ident(&r.name))
                && matches!(&value.lit,syn::Lit::Int(n) if n.base10_parse::<usize>().ok()==Some(r.size))
        }
        _ => false,
    }
}

fn guarded(tree: &syn::File, r: &Record) -> bool {
    tree.items.iter().any(|i| {
        let Item::Const(c) = i else { return false };
        let Expr::Macro(m) = &*c.expr else { return false };
        c.ident == "_" && m.mac.path.is_ident("assert") && m.mac.parse_body::<Expr>().is_ok_and(|arg| checked(&arg, r))
    })
}

fn named(ty: &Type) -> bool {
    let Type::Path(t) = ty else { return false };
    t.qself.is_none()
        && t.path.segments.iter().all(|p| {
            !["super", "self", "Self"].iter().any(|n| p.ident == n)
                && match &p.arguments {
                    PathArguments::None => true,
                    PathArguments::AngleBracketed(a) => {
                        a.args.iter().all(|t| matches!(t,GenericArgument::Type(t) if named(t)))
                    }
                    _ => false,
                }
        })
}

impl Record {
    fn emit(&self, s: &ItemStruct, text: &str, edits: &mut Changes) -> Result<Option<Value>> {
        let syn::Fields::Named(body) = &s.fields else { return Ok(None) };
        let fields = &body.named;
        if !s.generics.params.is_empty()
            || s.generics.where_clause.is_some()
            || fields.iter().any(|f| !named(&f.ty) || f.attrs.iter().any(|a| !a.path().is_ident("doc")))
        {
            return Ok(None);
        }
        let mut declared = BTreeSet::new();
        let mut attrs = vec![];
        for attr in &s.attrs {
            if attr.path().is_ident("doc") {
                continue;
            }
            if !attr.path().is_ident("derive") {
                return Ok(None);
            }
            let Ok(ids) = attr.parse_args_with(Punctuated::<syn::Ident, syn::Token![,]>::parse_terminated) else {
                return Ok(None);
            };
            declared.extend(ids.iter().map(ToString::to_string));
            attrs.push(attr);
        }
        if declared != self.derives
            || declared.iter().any(|d| !matches!(d.as_str(), "Clone" | "Debug" | "PartialEq" | "Eq" | "Hash"))
        {
            return Ok(None);
        }
        let name = &self.name;
        ensure!(s.ident == name && fields.len() == self.fields.len(), "changed byte record");
        let mut prev = None;
        let mut order = Vec::new();
        for (data, f) in self.fields.iter().zip(fields) {
            ensure!(f.ident.as_ref().is_some_and(|id| id == &data.name), "changed byte field");
            if data.drops {
                ensure!(prev.is_none_or(|x| x < data.offset), "changed byte record drop order");
                prev = Some(data.offset);
            }
            order.push((data, f));
        }
        order.sort_by_key(|(data, _)| data.offset);
        let mut pos = 0usize;
        let mut aligned = 1;
        let mut sorted = String::from("{\n");
        let mut check = format!(
            "const _: () = {{\nassert!(::core::mem::size_of::<{name}>() == {});\nassert!(::core::mem::align_of::<{name}>() == {});\n",
            self.size, self.align
        );
        for (data, field) in &order {
            ensure!(
                data.size > 0 && data.offset == pos && data.align.is_power_of_two() && pos.is_multiple_of(data.align),
                "non-dense byte record"
            );
            pos = pos.checked_add(data.size).context("large byte record")?;
            aligned = aligned.max(data.align);
            writeln!(sorted, "{},", part(text, field))?;
            writeln!(check, "assert!(::core::mem::offset_of!({name}, {}) == {});", data.name, data.offset)?;
        }
        ensure!(pos == self.size && aligned == self.align, "wrong byte record footprint");
        // Rattle may still reorder even an already offset-sorted
        // declaration. Fix this order and verify it on both compilers.
        let begin = s.span().byte_range().start;
        edits.0.push((begin..begin, "#[repr(C)]\n".into()));
        let mut tail = format!("{sorted}}}\n{check}}};\n");
        if !attrs.is_empty() {
            let eq = if declared.contains("Eq") { "#[derive(Eq)]" } else { "" };
            for (n, a) in attrs.iter().enumerate() {
                edits.set(*a, if n == 0 { eq } else { "" });
            }
            self.forward(s, text, &mut tail)?;
        }
        edits.0.push((body.brace_token.span.join().byte_range(), tail));
        Ok(Some(
            json!({"record":name,"owner":self.owner,"size_query_byte":self.guard,"size":self.size,"align":self.align,
            "declarations":self.fields.iter().map(|x|&x.name).collect::<Vec<_>>(),
            "offsets":order.iter().map(|(x,_)|(&x.name,x.offset)).collect::<BTreeMap<_,_>>(),
            "drop_order": self.fields.iter().filter(|x|x.drops).map(|x|&x.name).collect::<Vec<_>>(),
            "derives":declared}),
        ))
    }
}

// A borrowed record with the original name, field names and order
// reuses the compiler's derives. References delegate Debug, Hash and
// equality to their referent. Clone must produce owners. Use the same
// field calls as the built-in struct derive, in source order.
impl Record {
    fn forward(&self, s: &ItemStruct, text: &str, out: &mut String) -> Result<()> {
        let name = &self.name;
        if self.derives.contains("Clone") {
            writeln!(out, "impl ::core::clone::Clone for {name} {{ #[inline] fn clone(&self) -> Self {{ Self {{")?;
            for field in &self.fields {
                let n = &field.name;
                writeln!(out, "{n}: ::core::clone::Clone::clone(&self.{n}),")?;
            }
            writeln!(out, "}} }} }}")?;
        }
        let derive = self.derives.iter().filter(|s| s.as_str() != "Clone").cloned().collect::<Vec<_>>().join(",");
        if derive.is_empty() {
            return Ok(());
        }
        let helper = format!("__bald_fields_{}", name.to_ascii_lowercase());
        ensure!(!text.contains(&helper), "byte record helper collision");
        writeln!(out, "mod {helper} {{ use super::*;\n#[derive({derive})] pub(super) struct {name}<'a> {{")?;
        for (data, field) in self.fields.iter().zip(&s.fields) {
            writeln!(out, "pub(super) {}: &'a {},", data.name, part(text, &field.ty))?;
        }
        writeln!(out, "}}\npub(super) fn view(value: &super::{name}) -> {name}<'_> {{ {name} {{")?;
        for field in &self.fields {
            let n = &field.name;
            writeln!(out, "{n}: &value.{n},")?;
        }
        writeln!(out, "}} }} }}")?;
        if self.derives.contains("PartialEq") {
            writeln!(
                out,
                "impl ::core::cmp::PartialEq for {name} {{
                #[inline] fn eq(&self, other:&Self) -> bool {{
                    ::core::cmp::PartialEq::eq(&{helper}::view(self), &{helper}::view(other))
                }}
            }}"
            )?;
        }
        if self.derives.contains("Hash") {
            writeln!(
                out,
                "impl ::core::hash::Hash for {name} {{
                #[inline] fn hash<H: ::core::hash::Hasher>(&self, state:&mut H) {{
                    ::core::hash::Hash::hash(&{helper}::view(self),state)
                }}
            }}"
            )?;
        }
        if self.derives.contains("Debug") {
            writeln!(
                out,
                "impl ::core::fmt::Debug for {name} {{
                fn fmt(&self, fmt:&mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{
                    ::core::fmt::Debug::fmt(&{helper}::view(self),fmt)
                }}
            }}"
            )?;
        }
        Ok(())
    }
}
