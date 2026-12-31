//! Rattle can lend an unsized value through DerefUnsized<'a>. Its associated
//! type is a whole reference, including the borrow, not Rust's unsized Target.
//! Keep the owner, both function bodies and the call sites byte-for-byte.
//! The AsRef pass similarly parameterizes its output by a whole borrow.
mod as_ref;
use crate::{graph::Package, resolve::Resolver};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{ImplItem, Item, ItemImpl, ReturnType, Type, TypeParamBound, spanned::Spanned};

pub(crate) const CONTROL: &str = "rust-reference/dereference.json";

#[derive(Debug, Eq, PartialEq)]
struct View<'a> {
    shared: &'a str,
    unique: Option<&'a str>,
    form: &'a str,
}

type Pairs<'a> = BTreeMap<&'a str, View<'a>>;

pub fn candidate(records: &str) -> bool {
    records.lines().any(|row| row.starts_with("borrow_deref\t"))
}

fn pairs(records: &str) -> Result<Pairs<'_>> {
    let mut counts = BTreeMap::new();
    let mut result = Pairs::new();
    for line in records.lines() {
        if let Some(site) = line.strip_prefix("trait_impl\t") {
            *counts.entry(site).or_insert(0) += 1;
        }
        if let Some(row) = line.strip_prefix("borrow_deref\t") {
            let (owner, rest) = row.split_once('\t').context("invalid dereference record")?;
            let (shared, form) = rest.split_once('\t').context("missing dereference target")?;
            ensure!(matches!(form, "dyn" | "Path" | "OsStr"), "unknown dereference form");
            let value = View { shared, unique: None, form };
            ensure!(owner != "expanded" && result.insert(owner, value).is_none(), "ambiguous dereference owner");
        }
    }
    if result.is_empty() {
        return Ok(result);
    }
    for line in records.lines() {
        let Some((kind, rest)) = line.split_once('\t') else { continue };
        let Some((owner, site)) = rest.split_once('\t') else { continue };
        let Some(view) = result.get_mut(owner) else { continue };
        match kind {
            "deref_mut" => {
                ensure!(view.form == "dyn", "mutable {} dereference needs a separate target representation", view.form);
                ensure!(view.unique.replace(site).is_none(), "ambiguous mutable dyn view");
            }
            "deref_call" => bail!("explicit call or reference to dereference method at {site}"),
            _ => (),
        }
    }
    for View { shared, unique, .. } in result.values() {
        for site in std::iter::once(shared).chain(unique.iter()) {
            ensure!(*site != "expanded" && counts.get(site) == Some(&1), "ambiguous dereference impl at {site}");
        }
    }
    Ok(result)
}

fn position(site: &str, root: &Path) -> Result<(PathBuf, usize)> {
    let (path, at) = site.rsplit_once(':').context("missing dereference impl position")?;
    let path = Path::new(path);
    ensure!(path.canonicalize()?.starts_with(root.canonicalize()?), "dereference impl outside the staged crate");
    Ok((path.strip_prefix(root)?.into(), at.parse()?))
}

// Limit both halves to the same top-level module. Moving an unqualified
// trait name to another scope could select a different vtable.
fn implementation(file: &syn::File, at: usize) -> Result<&ItemImpl> {
    let Some(Item::Impl(item)) =
        file.items.iter().find(|item| matches!(item, Item::Impl(i) if i.impl_token.span.byte_range().start == at))
    else {
        bail!("expected top-level dereference at byte {at}")
    };
    ensure!(
        item.generics.params.is_empty()
            && item.generics.where_clause.is_none()
            && item.attrs.iter().all(|a| ["cfg", "doc", "allow", "expect"].iter().any(|k| a.path().is_ident(k)))
            && matches!(&*item.self_ty, Type::Path(t) if t.qself.is_none() && t.path.get_ident().is_some()),
        "unsupported dereference header at byte {at}"
    );
    Ok(item)
}

fn direct(ty: &Type) -> bool {
    matches!(ty, Type::Path(p) if p.qself.is_none()
        && p.path.segments.iter().all(|s| s.ident != "Self" && s.arguments.is_none()))
}

fn target(item: &ItemImpl, text: &str, form: &str) -> Result<String> {
    let assoc = item
        .items
        .iter()
        .find_map(|i| if let ImplItem::Type(t) = i { Some(t) } else { None })
        .context("missing dereference target")?;
    ensure!(
        assoc.ident == "Target"
            && assoc.attrs.is_empty()
            && assoc.generics.params.is_empty()
            && assoc.generics.where_clause.is_none(),
        "unsupported Target header"
    );
    let mut ty = text[assoc.ty.span().byte_range()].to_owned();
    if form != "dyn" {
        ensure!(direct(&assoc.ty), "expected a direct path for {form}");
        return Ok(ty);
    }
    let Type::TraitObject(obj) = &assoc.ty else { bail!("expected a direct dyn Target") };
    ensure!(obj.dyn_token.is_some() && !obj.bounds.trailing_punct(), "unsupported dyn Target header");
    // The implicit object lifetime of an associated type is static here.
    // Behind a reference it would otherwise be the borrow's lifetime.
    if !static_bound(obj)? {
        ty.push_str(" + 'static");
    }
    Ok(ty)
}

fn static_bound(obj: &syn::TypeTraitObject) -> Result<bool> {
    let mut is_static = false;
    for bound in &obj.bounds {
        match bound {
            TypeParamBound::Lifetime(l) if l.ident == "static" => is_static = true,
            TypeParamBound::Trait(t)
                if t.lifetimes.is_none()
                    && t.paren_token.is_none()
                    && t.path.segments.iter().all(|s| s.ident != "Self" && s.arguments.is_none()) => {}
            _ => bail!("unsupported dyn Target bound"),
        }
    }
    Ok(is_static)
}

fn lifetime(text: &str) -> String {
    let mut name = "'__bald_view".to_owned();
    while text.contains(&name) {
        name.push('_');
    }
    name
}

struct Edit {
    range: Range<usize>,
    rust: Option<String>,
    rattle: String,
}

fn reserved(tokens: proc_macro2::TokenStream) -> bool {
    tokens.into_iter().any(|token| match token {
        proc_macro2::TokenTree::Group(g) => reserved(g.stream()),
        proc_macro2::TokenTree::Ident(i) => matches!(i.to_string().trim_start_matches("r#"), "Target" | "Ref" | "Mut"),
        _ => false,
    })
}

fn lower(item: &ItemImpl, text: &str, ty: &str, lt: &str, mutable: bool, form: &str) -> Result<Vec<Edit>> {
    let (name, method, assoc, access) =
        if mutable { ("DerefUnsizedMut", "deref_mut", "Mut", "mut ") } else { ("DerefUnsized", "deref", "Ref", "") };
    ensure!(item.items.len() == if mutable { 1 } else { 2 }, "unexpected dereference items");
    let func = item
        .items
        .iter()
        .find_map(|i| if let ImplItem::Fn(f) = i { Some(f) } else { None })
        .context("missing dereference method")?;
    let sig = &func.sig;
    let r = sig.receiver().context("missing dereference receiver")?;
    let ReturnType::Type(_, ret) = &sig.output else { bail!("missing dereference return") };
    let Type::Reference(result) = ret.as_ref() else { bail!("expected borrowed Target") };
    let projection = matches!(result.elem.as_ref(), Type::Path(p) if p.qself.is_none() && p.path.segments.len() == 2
        && p.path.segments[0].ident == "Self" && p.path.segments[1].ident == "Target"
        && p.path.segments.iter().all(|s| s.arguments.is_none()));
    ensure!(
        sig.ident == method
            && sig.inputs.len() == 1
            && sig.generics.params.is_empty()
            && sig.generics.where_clause.is_none()
            && r.colon_token.is_none()
            && r.attrs.is_empty()
            && matches!(r.reference, Some((_, None)))
            && r.mutability.is_some() == mutable
            && result.mutability.is_some() == mutable
            && result.lifetime.is_none()
            && (projection || form != "dyn" && direct(&result.elem))
            && func.attrs.iter().all(|a| ["inline", "doc", "allow", "expect"].iter().any(|k| a.path().is_ident(k))),
        "unsupported {method} signature"
    );
    let body = &text[func.block.span().byte_range()];
    ensure!(
        !reserved(body.parse().map_err(|_| anyhow::anyhow!("invalid dereference body"))?),
        "potential associated type use in {method}"
    );
    let (_, path, _) = item.trait_.as_ref().context("missing dereference trait")?;
    let referent = if form == "dyn" { format!("({ty})") } else { ty.to_owned() };
    let declaration = format!("type {assoc} = &{lt} {access}{referent};");
    let mut edits = vec![
        Edit {
            range: item.impl_token.span.byte_range().start..path.span().byte_range().end,
            rust: None,
            rattle: format!("impl<{lt}> ::core::ops::{name}<{lt}>"),
        },
        Edit { range: r.span().byte_range(), rust: None, rattle: format!("&{lt} {access}self") },
        Edit {
            range: ret.span().byte_range(),
            rust: Some(format!("&{access}{referent}")),
            rattle: format!("Self::{assoc}"),
        },
    ];
    if mutable {
        let at = item.brace_token.span.open().byte_range().end;
        edits.push(Edit { range: at..at, rust: None, rattle: format!(" {declaration}") });
    } else {
        let target = item.items.iter().find(|i| matches!(i, ImplItem::Type(_))).context("missing Target")?;
        edits.push(Edit { range: target.span().byte_range(), rust: None, rattle: declaration });
    }
    {
        // Target-only headers must leave executable expressions at their
        // original positions, including calls observing line! or column!.
        let head = item.brace_token.span.open().byte_range().end;
        let signature = func.block.brace_token.span.open().byte_range().end;
        let declaration = item
            .items
            .iter()
            .find_map(|v| if let ImplItem::Type(t) = v { Some(t.span().byte_range().end) } else { None });
        for end in [head, signature].into_iter().chain(declaration) {
            ensure!(
                text[end..].lines().next().is_some_and(|s| s.trim().is_empty()),
                "unsized dereference needs a separate line for the body"
            );
        }
        ensure!(
            edits
                .iter()
                .all(|e| !text[e.range.clone()].contains(['\n', '\r', '/', '#', '!'])
                    && !e.rattle.contains(['\n', '\r'])),
            "unsupported multiline or annotated dereference declaration"
        );
    }
    Ok(edits)
}

struct Source {
    text: String,
    edits: Vec<Edit>,
}

pub(crate) fn as_refs(src: &Path, id: &str, p: &Package, resolver: &Resolver<'_>, records: &str) -> Result<Vec<Value>> {
    if !as_ref::needed(records) {
        return Ok(vec![]);
    }
    let fresh = resolver.inspect(id, p, src)?;
    as_ref::apply(src, id, p, resolver, &fresh)
}

// Run after Rust method forwarding, while the selected library and test
// metadata still describe all dependency overlays. Keep the Rust form so a
// translated client can also be checked against the same Rust declarations.
pub(crate) fn dereferences(
    src: &Path,
    id: &str,
    p: &Package,
    resolver: &Resolver<'_>,
    reference_src: &Path,
) -> Result<Vec<Value>> {
    let read = |test| resolver.discover_mode(id, p, src, test);
    let records = read(false)?;
    let mut changes = vec![];
    let selected = pairs(&records)?;
    let (other, _) = crate::test_scope::TestScope::inspect(id, p, resolver, || read(true))?;
    let other = other.context("dereference needs both configurations")?;
    ensure!(!selected.is_empty() && selected == pairs(&other)?, "dereferences differ in test mode");
    let mut sources = BTreeMap::new();
    for View { shared: read, unique: write, form } in selected.values() {
        let (file, shared) = position(read, src)?;
        let mutable = write.map(|site| position(site, src)).transpose()?;
        ensure!(mutable.as_ref().is_none_or(|(f, _)| f == &file), "dereference impls in different files");
        let source = match sources.entry(file.clone()) {
            std::collections::btree_map::Entry::Vacant(v) => {
                v.insert(Source { text: fs::read_to_string(src.join(&file))?, edits: vec![] })
            }
            std::collections::btree_map::Entry::Occupied(v) => v.into_mut(),
        };
        let lt = lifetime(&source.text);
        let parsed = syn::parse_file(&source.text)?;
        let item = implementation(&parsed, shared)?;
        let ty = target(item, &source.text, form)?;
        let owner = &source.text[item.self_ty.span().byte_range()];
        for (at, unique) in std::iter::once((shared, false)).chain(mutable.map(|(_, pos)| (pos, true))) {
            let imp = implementation(&parsed, at)?;
            ensure!(owner == &source.text[imp.self_ty.span().byte_range()], "mismatched dereference owners");
            source.edits.extend(lower(imp, &source.text, &ty, &lt, unique, form)?);
            let rule = if *form == "dyn" { "dyn dereference" } else { "standard unsized dereference" };
            changes.push(json!({"classification":"compatibility","rule":rule,"form":form,
                "file":file,"byte":at,"owner":owner,"target":ty,"mutable":unique,"lifetime":lt,
                "verification":"explicit borrowed return has identical Rust MIR in library and test modes",
                "limit":"Rattle uses DerefUnsized. Generic callers requiring the original Deref trait remain unsupported."}));
        }
    }
    let mir = || -> Result<_> { Ok((resolver.staged_mir(id, p, src, false)?, resolver.staged_mir(id, p, src, true)?)) };
    let original = mir()?;
    if p.src != src {
        let stage = src.parent().context("missing dereference stage")?.join("rust-reference");
        let reference = stage.join("src");
        ensure!(!reference.try_exists()?, "overlapping Rust reference tree");
        fs::create_dir_all(&stage)?;
        crate::emit::copy(reference_src, &reference)?;
        let hash = crate::emit::hash(&reference)?;
        ensure!(hash == crate::emit::hash(reference_src)?, "changed dereference reference input");
        for change in &mut changes {
            change["rust_reference_sha256"] = json!(hash);
            change["rust_reference_source"] = json!(if reference_src == src { "staged Rust" } else { "package input" });
        }
    }
    for (file, source) in &mut sources {
        source.edits.sort_by_key(|e| std::cmp::Reverse(e.range.start));
        let mut rust = source.text.clone();
        let mut end = rust.len();
        for e in &source.edits {
            ensure!(e.range.end <= end, "overlapping dereference edits");
            if let Some(replacement) = &e.rust {
                rust.replace_range(e.range.clone(), replacement);
            }
            source.text.replace_range(e.range.clone(), &e.rattle);
            end = e.range.start;
        }
        fs::write(src.join(file), rust)?;
    }
    ensure!(original == mir()?, "explicit borrowed return changed Rust MIR");
    for (file, source) in sources {
        syn::parse_file(&source.text)?;
        fs::write(src.join(file), source.text)?;
    }
    // Only the immediately preceding Rust stage can be replayed. Other
    // overlays can have an older package input under rust-reference.
    if src != p.src && src == reference_src {
        let root = src.parent().context("missing dereference package")?;
        let control = root.join(CONTROL);
        ensure!(!control.try_exists()?, "duplicate dereference control");
        crate::save_json(
            &control,
            &json!({
                "unit":id,"package_id":p.package_id,"features":p.features,
                "source_sha256":crate::emit::hash(&p.src)?,
                "rust_sha256":crate::emit::hash(&root.join("rust-reference/src"))?,
                "target_sha256":crate::emit::hash(src)?,"edits":changes,
            }),
        )?;
    }
    Ok(changes)
}

// Re-run the compiler checks and lower the Rust source again. Comparing
// the complete trees prevents a saved reference from hiding edits in
// method bodies, unrelated modules, or a later translation pass.
pub(crate) fn replay(root: &Path, copy: &Path, id: &str, p: &Package, r: &Resolver<'_>, witness: bool) -> Result<()> {
    let file = root.join(CONTROL);
    let evidence: Value = serde_json::from_slice(&fs::read(&file)?)?;
    ensure!(
        !file.is_symlink()
            && evidence["unit"] == id
            && evidence["package_id"] == p.package_id
            && evidence["features"] == json!(p.features)
            && evidence["source_sha256"] == crate::emit::hash(&p.src)?
            && evidence["rust_sha256"] == crate::emit::hash(copy)?,
        "different dereference control for {id}"
    );
    dereferences(copy, id, p, r, copy)?;
    let private = copy.parent().context("missing private dereference package")?;
    ensure!(
        fs::read(private.join(CONTROL))? == fs::read(file)?,
        "Rust dereference replay differs from published source for {id}"
    );
    // Identity finalization changes just this alias after the dereference
    // pass. Compare with the actual published tree including that change.
    if witness {
        crate::identity::publish_witness(copy)?;
    }
    ensure!(
        crate::emit::hash(copy)? == crate::emit::hash(&root.join("src"))?,
        "replayed dereference differs from the published target for {id}"
    );
    // The new control was saved before lowering and is alongside the
    // copied dispatch and layout metadata in this private directory.
    fs::rename(copy, private.join("checked-target"))?;
    fs::rename(private.join("rust-reference/src"), copy)?;
    ensure!(evidence["rust_sha256"] == crate::emit::hash(copy)?, "restored a different Rust dereference control");
    Ok(())
}

#[cfg(test)]
mod tests;
