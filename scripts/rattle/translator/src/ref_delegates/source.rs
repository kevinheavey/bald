//! Materialize only the implementations confirmed by rustc. Keep the
//! original method tokens and attributes. The temporary Sized bound is
//! for the Rust coherence check alone.
use super::*;
use syn::{GenericParam, ImplItem, Item, ItemImpl, Type, TypeParamBound, WherePredicate, spanned::Spanned};

struct Addition<'a> {
    site: &'a Site,
    question: usize,
    insert: usize,
    items: Vec<(&'static str, String)>,
}

fn named(t: &Type, name: &syn::Ident) -> bool {
    matches!(t,Type::Path(p) if p.qself.is_none() && p.path.is_ident(name))
}

fn concrete<'a>(
    site: &'a Site,
    source: &str,
    base: usize,
    imp: &ItemImpl,
    insert: usize,
    inline: bool,
) -> Result<Addition<'a>> {
    let (None, tr, _) = imp.trait_.as_ref().context("missing reference trait")? else {
        bail!("negative reference impl")
    };
    ensure!(
        imp.attrs.is_empty() && imp.unsafety.is_none() && imp.defaultness.is_none() && tr.is_ident(site.name.as_str()),
        "unexpected reference impl header"
    );
    let Type::Reference(r) = &*imp.self_ty else { bail!("expected reference receiver") };
    let mut args = imp.generics.params.iter();
    let life = if let Some(l) = &r.lifetime {
        ensure!(
            matches!(args.next(),Some(GenericParam::Lifetime(a)) if a.attrs.is_empty()&&a.bounds.is_empty()&&a.lifetime==*l),
            "unsupported forwarding lifetime"
        );
        format!("{l} ")
    } else {
        String::new()
    };
    let Some(GenericParam::Type(t)) = args.next() else { bail!("missing forwarding type") };
    let elem = &t.ident;
    ensure!(
        args.next().is_none()
            && t.attrs.is_empty()
            && t.default.is_none()
            && r.mutability.is_none()
            && named(&r.elem, elem),
        "expected shared reference to one generic parameter"
    );
    let bounds = match &imp.generics.where_clause {
        Some(w) => {
            let Some(WherePredicate::Type(p)) = w.predicates.first() else { bail!("expected a trait bound") };
            ensure!(
                w.predicates.len() == 1 && p.lifetimes.is_none() && named(&p.bounded_ty, elem) && t.bounds.is_empty(),
                "additional reference bounds"
            );
            &p.bounds
        }
        None => &t.bounds,
    };
    ensure!(bounds.len() == 2, "expected ?Sized and one forwarding trait");
    let mut question = None;
    let mut bound = false;
    for b in bounds {
        let TypeParamBound::Trait(b) = b else { bail!("unsupported forwarding predicate") };
        ensure!(b.paren_token.is_none() && b.lifetimes.is_none(), "unsupported reference bound");
        match b.modifier {
            syn::TraitBoundModifier::Maybe(q) if b.path.is_ident("Sized") => {
                question = Some(base + q.span.byte_range().start)
            }
            syn::TraitBoundModifier::None if b.path.is_ident(site.name.as_str()) => bound = true,
            _ => bail!("unexpected reference bound"),
        }
    }
    ensure!(bound && imp.items.len() == site.methods.len(), "missing forwarder");
    for (m, n) in imp.items.iter().zip(&site.methods) {
        let ImplItem::Fn(f) = m else { bail!("non-method reference item") };
        ensure!(
            f.sig.ident == n.as_str()
                && f.sig.unsafety.is_none()
                && f.sig.asyncness.is_none()
                && f.sig.abi.is_none()
                && f.sig.constness.is_none()
                && !f.sig.inputs.is_empty()
                && f.attrs.iter().all(|a| a.path().is_ident("inline")),
            "unsupported forwarding method or attributes"
        );
    }
    let begin = imp.brace_token.span.open().byte_range().start;
    let end = imp.brace_token.span.close().byte_range().end;
    let body = source.get(begin..end).context("missing reference body")?;
    ensure!(!inline || !body.contains(['\r', '\n']), "inserting methods would shift an inline module");
    let params = |element: bool| {
        let mut params = vec![];
        if !life.is_empty() {
            params.push(life.trim().to_owned());
        }
        if element {
            params.push(elem.to_string());
        }
        if params.is_empty() { String::new() } else { format!("<{}>", params.join(", ")) }
    };
    let name = &site.name;
    let mut items = vec![];
    if site.text {
        items.push(("str", format!("impl{} {name} for &{life}str {body}", params(false))));
    }
    if site.slice {
        items.push(("slice", format!("impl{} {name} for &{life}[{elem}] where {elem}: {name} {body}", params(true))));
    }
    Ok(Addition { site, question: question.context("missing ?Sized bound")?, insert, items })
}

// Macro input may be an impl header rather than a full item. Parse
// that header with the actual body at the definition site. Never replay
// the macro on new tokens, which could select a different arm.
fn from_macro<'a>(
    site: &'a Site,
    text: &str,
    item: &syn::ItemMacro,
    insert: usize,
    inline: bool,
) -> Result<Addition<'a>> {
    ensure!(item.attrs.is_empty() && item.ident.is_none(), "unexpected macro attributes");
    let m = &item.mac;
    let start = m.delimiter.span().open().byte_range().end;
    let end = m.delimiter.span().close().byte_range().start;
    let input = text.get(start..end).context("missing reference macro input")?;
    let raw = text.get(site.template.clone()).context("missing forwarding template")?;
    let (header, _) = raw.split_once('{').context("expected an impl template")?;
    let body = &raw[header.len()..];
    ensure!(
        header.starts_with("impl ")
            && header.contains('$')
            && !body.contains('$')
            && input.trim_start().starts_with('<'),
        "expected a literal forwarding body and one impl header"
    );
    let prefix = "impl ";
    let expanded = format!("{prefix}{input} {body}");
    let imp = syn::parse_str::<ItemImpl>(&expanded)?;
    let plan = concrete(
        site,
        &expanded,
        start.checked_sub(prefix.len()).context("truncated macro call")?,
        &imp,
        insert,
        inline,
    )?;
    ensure!((start..end).contains(&plan.question), "bound outside the macro header");
    Ok(plan)
}

fn find<'a>(site: &'a Site, text: &str, items: &[Item], insert: usize, inline: bool) -> Result<Addition<'a>> {
    for item in items {
        match item {
            Item::Impl(i) if i.impl_token.span.byte_range().start == site.at => {
                ensure!(site.template.start == site.at, "expanded reference impl");
                return concrete(site, text, 0, i, insert, inline);
            }
            Item::Macro(m) if m.mac.path.span().byte_range().start == site.at => {
                return from_macro(site, text, m, insert, inline);
            }
            Item::Mod(m) if m.span().byte_range().contains(&site.at) => {
                let (delim, children) = m.content.as_ref().context("missing inline module body")?;
                return find(site, text, children, delim.span.close().byte_range().start, true);
            }
            _ => {}
        }
    }
    bail!("reference impl is not a direct module item")
}

pub(super) fn edit(sites: &[&Site], text: String, expected: &mut Expected) -> Result<File> {
    let parsed = syn::parse_file(&text)?;
    let mut additions =
        sites.iter().map(|s| find(s, &text, &parsed.items, text.len(), false)).collect::<Result<Vec<_>>>()?;
    additions.sort_by_key(|a| (a.insert, a.site.at));
    let mut output = text.clone();
    let mut control = text.clone();
    let mut shift = 0;
    let mut shifts = vec![];
    for a in additions {
        let site = a.site;
        let size = |at| shifts.iter().filter(|(start, _)| *start <= at).map(|(_, len)| len).sum::<usize>();
        let original_at = site.at + size(site.at);
        let q = a.question + size(a.question);
        ensure!(control.as_bytes().get(q) == Some(&b'?'), "reference bound position changed");
        control.replace_range(q..q + 1, " ");
        let sep = if a.insert == text.len() { "\n" } else { " " };
        for (kind, body) in a.items {
            let pos = a.insert + shift;
            let insert = format!("{sep}{body}{sep}");
            let key = (site.path.clone(), kind.into());
            ensure!(expected.insert(key, (original_at, pos + sep.len())).is_none(), "duplicate reference delegate");
            output.insert_str(pos, &insert);
            control.insert_str(pos, &insert);
            shifts.push((a.insert, insert.len()));
            shift += insert.len();
        }
    }
    Ok(File { original: text, control, output })
}
