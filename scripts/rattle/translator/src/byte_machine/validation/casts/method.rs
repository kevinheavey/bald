//! Only hoist the first expression of a validator call, never a later
//! read. A single sealed projection may be shared by a map closure or
//! the arms of a match. Buffered loops and cursors already use one view.
use super::{
    Branch, Client, Form, Names, VIEW,
    observe::{Calls, Source},
};
use crate::byte_machine::syntax::{init, name, same};
use anyhow::{Result, ensure};
use std::{collections::BTreeMap, ops::Range, path::Path};
use syn::{
    Block, Expr, ExprCall, ExprMethodCall, ImplItem, Item, Signature, Stmt, TraitItem, Type, spanned::Spanned,
    visit::Visit,
};

fn label(n: &str) -> bool {
    !n.is_empty() && n.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

enum Owner {
    Default(String),
    Slice(String),
    Cursor(String),
}

impl Owner {
    fn tag(&self, module: &str, method: &str) -> Option<String> {
        let mut scope = String::new();
        if !module.is_empty() {
            for part in module.split("::") {
                if !label(part) {
                    return None;
                }
                scope.push_str(part);
                scope.push('-');
            }
        }
        let owner = match self {
            Self::Default(tr) => tr.clone(),
            Self::Slice(tr) => format!("impl-{tr}-for-u8"),
            Self::Cursor(ty) => format!("impl-Iterator-for-{ty}"),
        };
        (label(method) && owner.split('-').all(label)).then(|| format!("{scope}{owner}-{method}"))
    }

    fn for_impl(i: &syn::ItemImpl) -> Option<Self> {
        let (None, tr, _) = i.trait_.as_ref()? else { return None };
        let trait_name = tr.segments.last()?.ident.to_string();
        match &*i.self_ty {
            Type::Slice(s)
                if matches!(&*s.elem,Type::Path(p) if p.path.is_ident("u8")) && i.generics.params.is_empty() =>
            {
                Some(Self::Slice(trait_name))
            }
            Type::Path(p) if trait_name == "Iterator" && i.generics.params.len() == 1 => {
                let ty = p.path.segments.last()?;
                let lifetime = i.generics.lifetimes().next()?;
                Some(Self::Cursor(format!("{}-{}", ty.ident, lifetime.lifetime.ident)))
            }
            _ => None,
        }
    }
}

#[derive(Default)]
struct Uses<'a> {
    methods: BTreeMap<usize, &'a ExprMethodCall>,
    functions: BTreeMap<usize, &'a ExprCall>,
    conditional: bool,
}

impl<'a> Visit<'a> for Uses<'a> {
    fn visit_expr_method_call(&mut self, e: &'a ExprMethodCall) {
        self.methods.insert(e.method.span().byte_range().start, e);
        syn::visit::visit_expr_method_call(self, e);
    }
    fn visit_expr_call(&mut self, e: &'a ExprCall) {
        self.functions.insert(e.func.span().byte_range().start, e);
        syn::visit::visit_expr_call(self, e);
    }
    fn visit_macro(&mut self, _: &'a syn::Macro) {
        self.conditional = true;
    }
    fn visit_attribute(&mut self, _: &'a syn::Attribute) {
        self.conditional = true;
    }
    fn visit_item(&mut self, _: &'a Item) {
        self.conditional = true;
    }
}

fn local(e: &Expr) -> Option<String> {
    let Expr::Path(p) = e else { return None };
    Some(p.path.get_ident()?.to_string())
}

fn view(e: &Expr) -> Option<String> {
    let Expr::MethodCall(m) = e else { return None };
    (m.args.is_empty() && m.turbofish.is_none() && local(&m.receiver)? == "self").then(|| m.method.to_string())
}

fn split(calls: &Calls, used: &Uses<'_>, second: &Expr) -> Option<String> {
    let valid = local(second)?;
    let at = *calls.positions.first()?;
    let call = used.methods.get(&at)?;
    let receivers = used.methods.values().filter(|e| e.method == "split_at").filter(|e| {
        e.args.len() == 1 && e.args.first().is_some_and(|arg| arg.span().byte_range() == call.span().byte_range())
    });
    (receivers.count() == 1 && label(&valid)).then_some(valid)
}

struct Shape {
    form: Form,
    checked: usize,
    save: Option<String>,
}

fn shape(block: &Block, owner: &Owner, calls: &Calls, used: &Uses<'_>, names: &Names) -> Option<Shape> {
    let cursor = matches!(owner, Owner::Cursor(_));
    let (branch, input) = match block.stmts.as_slice() {
        [Stmt::Expr(Expr::MethodCall(map), None)]
            if !cursor
                && map.method == "map"
                && map.args.len() == 1
                && matches!(map.args.first(), Some(Expr::Closure(_))) =>
        {
            (Branch::Map, &*map.receiver)
        }
        [Stmt::Expr(Expr::Match(m), None)] if !cursor => (Branch::View, &*m.expr),
        [Stmt::Local(seed), _, Stmt::Expr(Expr::Loop(w), _)] if !cursor => {
            let [Stmt::Expr(Expr::Match(m), _)] = w.body.stmts.as_slice() else { return None };
            view(init(seed)?)?;
            (Branch::Loop(name(&seed.pat)?), &*m.expr)
        }
        [Stmt::Expr(Expr::If(_), _), Stmt::Expr(Expr::Match(m), _)] if cursor => (Branch::Cursor, &*m.expr),
        _ => return None,
    };
    let Expr::Call(check) = input else { return None };
    let Expr::Path(f) = &*check.func else { return None };
    let bytes = check.args.first()?;
    if check.args.len() != 1 || f.path.segments.last()?.ident != names["validator"] {
        return None;
    }
    let checked = check.func.span().byte_range().start;
    let mut casts = calls.casts.keys().map(|k| used.functions.get(k)?.args.first());
    let first = casts.next()??;
    let mapped = matches!(branch, Branch::Map);
    let (save, xs) = match &branch {
        Branch::Cursor => {
            let Expr::Field(field) = bytes else { return None };
            let syn::Member::Named(id) = &field.member else { return None };
            if local(&field.base)? != "self" || !label(&id.to_string()) {
                return None;
            }
            (None, format!("k.args.self.old.{id}"))
        }
        Branch::Loop(v) => {
            if !label(v) || local(bytes)? != *v || local(first)? != *v {
                return None;
            }
            (None, format!("k.loop-{v}.{v}"))
        }
        Branch::Map | Branch::View => {
            let method = view(bytes)?;
            if view(first)? != method || !label(&method) || calls.views.len() < 2 {
                return None;
            }
            let xs = format!("k.{method}-{VIEW}.result");
            (Some(method), xs)
        }
    };
    let prefix = if mapped {
        if !calls.positions.is_empty() {
            return None;
        }
        None
    } else {
        if calls.positions.len() != 1 {
            return None;
        }
        let prefix = split(calls, used, casts.next()??)?;
        if cursor && local(first)? != prefix {
            return None;
        }
        Some(prefix)
    };
    if casts.next().is_some() {
        return None;
    }
    Some(Shape { form: Form { branch, xs, prefix }, checked, save })
}

// Every named projection in the body must be backed by a rustc record.
// With macros, cfg branches, or a different projected receiver, abstain.
fn ranges(used: &Uses<'_>, calls: &Calls, method: &str, bytes: &str) -> Result<Option<Vec<Range<usize>>>> {
    let Some(first) = calls.views.values().next() else { return Ok(None) };
    let mut spans = vec![];
    for (&pos, m) in used.methods.iter().filter(|(_, m)| m.method == method) {
        let span = m.span().byte_range();
        if calls.views.get(&pos) != Some(first) || !same(&bytes[span.clone()], &format!("self.{method}()"))? {
            return Ok(None);
        }
        spans.push(span);
    }
    Ok((spans.len() == calls.views.len()).then_some(spans))
}

struct Context<'a> {
    file: &'a Path,
    text: &'a str,
    calls: &'a Source,
    names: &'a Names,
}

impl Context<'_> {
    fn method(&self, owner: &Owner, sig: &Signature, block: &Block) -> Result<Option<Client>> {
        let start = sig.ident.span().byte_range().start;
        let scope = start..block.span().byte_range().end;
        let Some(calls) = self.calls.methods.get(&start).filter(|c| !c.casts.is_empty()) else { return Ok(None) };
        if !sig.generics.params.is_empty()
            || sig.unsafety.is_some()
            || sig.receiver().is_none_or(|r| {
                r.reference.is_none()
                    || r.colon_token.is_some()
                    || r.mutability.is_some() != matches!(owner, Owner::Cursor(_))
            })
        {
            return Ok(None);
        }
        let Some(tag) = owner.tag(&calls.module, &sig.ident.to_string()) else { return Ok(None) };
        let mut used = Uses::default();
        used.visit_block(block);
        let Some(s) = shape(block, owner, calls, &used, self.names) else { return Ok(None) };
        if used.conditional || self.calls.validators.range(scope.clone()).copied().ne([s.checked]) {
            return Ok(None);
        }
        let original = &self.text[scope.clone()];
        let mut edited = original.to_owned();
        let mut expected = calls.at_offsets(|p| p - start);
        let mut checked = s.checked - start;
        if let Some(m) = s.save {
            if original.contains(VIEW) {
                return Ok(None);
            }
            let Some(sites) = ranges(&used, calls, &m, self.text)? else { return Ok(None) };
            let span = &sites[0];
            let rhs = &self.text[span.clone()];
            let assignment = format!(" let {VIEW} = ");
            let prefix = format!("{assignment}{rhs}; ");
            let at = block.brace_token.span.open().byte_range().end;
            ensure!(at < s.checked && s.checked < span.start, "projection does not follow validation");
            for site in sites.iter().rev() {
                let keep = "\n".repeat(self.text[site.clone()].matches('\n').count());
                edited.replace_range(site.start - start..site.end - start, &format!("{VIEW}{keep}"));
            }
            edited.insert_str(at - start, &prefix);
            checked += prefix.len();
            let (&first, identity) = calls.views.first_key_value().unwrap();
            let view = at - start + assignment.len() + (first - span.start);
            expected = calls.at_offsets(|p| {
                let removed = sites
                    .iter()
                    .take_while(|s| s.end <= p)
                    .map(|s| s.len() - VIEW.len() - self.text[s.clone()].matches('\n').count())
                    .sum::<usize>();
                p - start + prefix.len() - removed
            });
            expected.views = BTreeMap::from([(view, identity.clone())]);
        }
        let hidden = calls.casts.values().next().unwrap();
        if !calls.casts.values().all(|v| v == hidden) || !hidden.is_empty() && !matches!(owner, Owner::Default(_)) {
            return Ok(None);
        }
        Ok(Some(Client {
            relative: self.file.to_owned(),
            start,
            original: original.to_owned(),
            edited,
            checked,
            expected,
            prior: calls.clone(),
            validator: s.checked,
            tag,
            generic: matches!(owner, Owner::Default(_)),
            hidden: hidden.clone(),
            form: s.form,
        }))
    }
}

pub(super) fn discover(
    relative: &Path,
    text: &str,
    source: &Source,
    names: &Names,
    out: &mut Vec<Client>,
) -> Result<()> {
    let ctx = Context { file: relative, text, calls: source, names };
    for item in syn::parse_file(text)?.items {
        match item {
            Item::Trait(t) if t.generics.params.is_empty() => {
                let owner = Owner::Default(t.ident.to_string());
                for it in &t.items {
                    if let TraitItem::Fn(f) = it
                        && let Some(b) = &f.default
                        && let Some(c) = ctx.method(&owner, &f.sig, b)?
                    {
                        out.push(c);
                    }
                }
            }
            Item::Impl(i) => {
                let Some(owner) = Owner::for_impl(&i) else { continue };
                for it in &i.items {
                    if let ImplItem::Fn(f) = it
                        && let Some(c) = ctx.method(&owner, &f.sig, &f.block)?
                    {
                        out.push(c);
                    }
                }
            }
            _ => {}
        }
    }
    Ok(())
}
