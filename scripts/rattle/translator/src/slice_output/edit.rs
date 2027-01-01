use super::*;
use std::ops::Range;
use syn::{spanned::Spanned, visit::Visit};

pub(super) type Changes = BTreeMap<PathBuf, Vec<(Range<usize>, String)>>;

pub(super) fn replace(src: &Path, changes: Changes) -> Result<Vec<Value>> {
    let mut report = vec![];
    for (file, mut edits) in changes {
        edits.sort_by_key(|e| (e.0.start, e.0.end));
        let mut text = fs::read_to_string(&file)?;
        let mut limit = text.len();
        for (r, replacement) in edits.into_iter().rev() {
            ensure!(r.end <= limit, "overlapping slice output edits");
            let body = text.get(r.clone()).context("invalid slice output coordinates")?;
            report.push(json!({"file":file.strip_prefix(src)?,"byte":r.start,"before":body,"after":replacement}));
            limit = r.start;
            text.replace_range(r, &replacement);
        }
        fs::write(file, text)?;
    }
    Ok(report)
}

pub(super) fn preserve_messages(src: &Path, modes: &[Scan]) -> Result<Vec<Value>> {
    let mut changes = Changes::new();
    let mut seen = BTreeMap::new();
    for m in modes {
        for (site @ (file, lo, hi), literal) in &m.messages {
            if !m.calls.keys().any(|(f, a, b)| file == f && lo <= a && b <= hi) {
                continue;
            }
            if let Some(old) = seen.insert(site, literal) {
                ensure!(old == literal, "assertion text differs under cfg(test)");
                continue;
            }
            ensure!(m.assertions.get(site).is_some_and(|s| s == "assert"), "unresolved slice assertion");
            let text = fs::read_to_string(file)?;
            let mac = syn::parse_str::<syn::Macro>(text.get(*lo..*hi).context("assertion span")?)?;
            let args =
                mac.parse_body_with(syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated)?;
            ensure!(args.len() == 1, "expected implicit assertion");
            let pos = *lo + args[0].span().byte_range().end;
            let message = syn::parse_str::<syn::LitStr>(literal)?.value();
            ensure!(!message.contains(['{', '}']), "slice assertion contains format syntax");
            changes.entry(file.clone()).or_default().push((pos..pos, format!(", {literal}")));
        }
    }
    replace(src, changes)
}

// A source span supplied as a macro argument can also be stringified,
// matched as tokens or evaluated at a different type. Only parse the
// operands of standard assertion and printing macros resolved by rustc.
struct Syntax<'a> {
    macros: BTreeSet<(usize, usize)>,
    brackets: BTreeSet<(usize, usize)>,
    impls: BTreeMap<usize, &'a syn::ItemImpl>,
}
impl Syntax<'_> {
    fn bracket(&mut self, e: &syn::Expr) {
        let mut inner = e;
        while let syn::Expr::Paren(p) = inner {
            inner = &p.expr;
        }
        if matches!(inner, syn::Expr::Index(_)) {
            let r = e.span().byte_range();
            self.brackets.insert((r.start, r.end));
        }
    }
}
impl<'a> Visit<'a> for Syntax<'a> {
    fn visit_item_impl(&mut self, i: &'a syn::ItemImpl) {
        self.impls.insert(i.impl_token.span.byte_range().start, i);
        syn::visit::visit_item_impl(self, i);
    }
    fn visit_expr(&mut self, e: &'a syn::Expr) {
        self.bracket(e);
        syn::visit::visit_expr(self, e);
    }
    fn visit_macro(&mut self, m: &'a syn::Macro) {
        let r = m.span().byte_range();
        if !self.macros.contains(&(r.start, r.end)) {
            return;
        }
        if let Ok(args) = m.parse_body_with(syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated)
        {
            let mut inner = Syntax { macros: BTreeSet::new(), brackets: BTreeSet::new(), impls: BTreeMap::new() };
            for arg in &args {
                inner.visit_expr(arg);
            }
            self.brackets.extend(inner.brackets);
        }
    }
}

pub(super) fn blank(s: &str) -> String {
    s.chars().map(|c| if c.is_whitespace() { c } else { ' ' }).collect()
}

fn declaration(
    text: &str,
    item: &syn::ItemImpl,
    op: &str,
    edits: &mut Vec<(Range<usize>, String)>,
) -> Result<(String, String)> {
    let (_, path, token) = item.trait_.as_ref().context("expected Index impl")?;
    ensure!(
        item.attrs.iter().all(|a| a.path().is_ident("doc"))
            && item.unsafety.is_none()
            && item.defaultness.is_none()
            && item.generics.where_clause.is_none(),
        "unsupported slice output header"
    );
    // Retain exactly one generic type argument. The method and its
    // associated type can both name that parameter directly.
    let mut params = item.generics.type_params();
    let param = params.next().context("missing slice element parameter")?;
    ensure!(
        item.generics.params.len() == 1 && param.bounds.is_empty() && param.attrs.is_empty() && param.default.is_none(),
        "unsupported slice element parameter"
    );
    let ty = param.ident.to_string();
    let owner = &text[item.self_ty.span().byte_range()];
    let span = path.span().byte_range().start..token.span.byte_range().end;
    edits.push((span.clone(), blank(&text[span])));
    let method = match item.items.as_slice() {
        [syn::ImplItem::Type(t), syn::ImplItem::Fn(m)] if op == "index" => {
            ensure!(
                t.ident == "Output"
                    && t.attrs.is_empty()
                    && matches!(&t.ty,syn::Type::Slice(s) if matches!(&*s.elem,syn::Type::Path(p) if p.qself.is_none() && p.path.is_ident(&param.ident))),
                "unsupported slice output type"
            );
            let range = t.span().byte_range();
            edits.push((range.clone(), blank(&text[range])));
            m
        }
        [syn::ImplItem::Fn(m)] if op == "index_mut" => m,
        _ => bail!("unsupported slice output impl shape"),
    };
    ensure!(
        method.sig.ident == op
            && method.attrs.iter().all(|a| a.path().is_ident("inline") || a.path().is_ident("doc"))
            && matches!(method.vis, syn::Visibility::Inherited),
        "unsupported slice indexing method"
    );
    let syn::ReturnType::Type(_, ret) = &method.sig.output else { bail!("missing Index output") };
    let syn::Type::Reference(r) = &**ret else { bail!("expected borrowed Index output") };
    let syn::Type::Path(out) = &*r.elem else { bail!("expected Self::Output") };
    let mut parts = out.path.segments.iter();
    ensure!(
        out.qself.is_none()
            && parts.next().is_some_and(|s| s.ident == "Self")
            && parts.next().is_some_and(|s| s.ident == "Output")
            && parts.next().is_none()
            && r.mutability.is_some() == (op == "index_mut"),
        "unsupported slice return type"
    );
    edits.push((out.span().byte_range(), format!("[{ty}]")));
    let start = method.sig.fn_token.span.byte_range().start;
    edits.push((start..start, "#[track_caller] pub ".into()));
    edits.push((method.sig.ident.span().byte_range(), format!("{PREFIX}{op}")));
    Ok((owner.into(), ty))
}

fn bracket(body: &str, target: &Target, local: bool) -> Result<String> {
    let mut parsed = syn::parse_str::<syn::Expr>(body)?;
    while let syn::Expr::Paren(p) = parsed {
        ensure!(p.attrs.is_empty(), "attributes on slice indexing");
        parsed = *p.expr;
    }
    let syn::Expr::Index(index) = parsed else { bail!("expected slice indexing") };
    ensure!(index.attrs.is_empty(), "attributes on slice indexing");
    let base = body.get(index.expr.span().byte_range()).context("invalid slice receiver")?;
    let index = body.get(index.index.span().byte_range()).context("invalid slice operand")?;
    if element::owner(&target.key) {
        element::call(target, local, base, index)
    } else {
        Ok(format!("(*({base}).{PREFIX}{}({index}))", target.method))
    }
}

pub(super) fn apply(src: &Path, modes: &[Scan]) -> Result<Vec<Value>> {
    let first = &modes[0];
    let mut calls = BTreeMap::new();
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    let mut changes = Changes::new();
    for m in modes {
        ensure!(first.owners == m.owners && first.declarations == m.declarations, "slice impls differ under cfg(test)");
        ensure!(first.elements == m.elements, "element indexing differs under cfg(test)");
        ensure!(
            first.delegated == m.delegated && first.bounds == m.bounds && first.slice_predicates == m.slice_predicates,
            "slice delegation differs under cfg(test)"
        );
        for (site, target) in &m.calls {
            ensure!(
                !modes.iter().any(|s| s.ordinary.contains(site))
                    && calls.insert(site, target).is_none_or(|other| other == target),
                "slice indexing changes under cfg(test)"
            );
        }
    }
    let mut shapes = BTreeMap::new();
    let mut count = 0;
    for file in files {
        let text = fs::read_to_string(&file)?;
        ensure!(!text.contains(PREFIX) && !text.contains(element::MODULE), "slice indexing helper name collision");
        if !first.declarations.values().any(|(f, _)| f == &file) && !calls.keys().any(|(f, _, _)| f == &file) {
            continue;
        }
        let tree = syn::parse_file(&text)?;
        let mut syntax = Syntax {
            macros: modes
                .iter()
                .flat_map(|s| s.assertions.keys())
                .filter_map(|(f, a, b)| (f == &file).then_some((*a, *b)))
                .collect(),
            brackets: BTreeSet::new(),
            impls: BTreeMap::new(),
        };
        syntax.visit_file(&tree);
        let edits = changes.entry(file.clone()).or_default();
        for ((key, op), (f, place)) in &first.declarations {
            if f != &file {
                continue;
            }
            let item = syntax.impls.get(place).context("expected unexpanded Index impl")?;
            let shape = if first.delegated.contains(&(key.clone(), op.clone())) {
                let predicate = first.slice_predicates.get(&(key.clone(), op.clone()));
                generic::declaration(&file, &text, item, op, &first.bounds, predicate, edits)?
            } else {
                declaration(&text, item, op, edits)?
            };
            ensure!(
                shapes.insert(key, shape.clone()).is_none_or(|old| old == shape),
                "inconsistent Index and IndexMut impls"
            );
            count += 1;
        }
        for ((f, a, b), target) in &calls {
            if f != &file {
                continue;
            }
            ensure!(syntax.brackets.contains(&(*a, *b)), "slice indexing in opaque macro or invalid expression");
            let body = text.get(*a..*b).context("invalid slice use")?;
            let local = first.elements.contains_key(&(target.key.clone(), target.method.clone()));
            edits.push((*a..*b, bracket(body, target, local)?));
            count += 1;
        }
    }
    ensure!(count == first.declarations.len() + calls.len(), "unvisited slice output source");
    element::apply(src, first, &mut changes)?;
    replace(src, changes)
}
