//! Match a by-value vector conversion only with its own projection,
//! accepted branch, and call through the corresponding slice method.
mod gap;
mod retained;
mod unique;
use anyhow::Result;
use std::path::{Path, PathBuf};
use syn::{Expr, ImplItem, ImplItemFn, Item, Stmt, TraitItem, TraitItemFn, Type, spanned::Spanned};

#[derive(Debug, PartialEq, Eq, Clone)]
pub(super) struct Route {
    pub slice: PathBuf,
    pub vector: PathBuf,
    pub slice_trait: String,
    pub vec_trait: String,
    pub slices: String,
    pub vectors: String,
    pub concrete: String,
    pub project: String,
    pub unchecked: String,
    pub borrowed: Option<super::borrowed::Shape>,
    pub text: String,
    pub mapped: Option<String>,
    pub queries: Option<super::queries::Queries>,
    pub edits: Option<unique::Edits>,
    pub insertion: Option<gap::Gap>,
    pub cast: String,
    pub borrow: String,
    pub take: String,
    pub checked: String,
    pub lossy: String,
    pub hidden: String,
    pub retained: Option<retained::Retained>,
}

struct Call<'a> {
    kind: &'a str,
    module: &'a str,
    tr: &'a str,
    member: &'a str,
    site: &'a str,
    target: &'a str,
    peer: &'a str,
    seal: &'a str,
    hidden: &'a str,
}

fn rows(text: &str) -> Result<Vec<Call<'_>>> {
    text.lines()
        .filter_map(|l| l.strip_prefix("byte_transfer\t"))
        .map(|row| {
            let fields = row.split('\t').collect::<Vec<_>>();
            let [kind, module, tr, member, site, target, peer, seal, hidden] = fields.as_slice() else {
                anyhow::bail!("invalid ownership record")
            };
            Ok(Call { kind, module, tr, member, site, target, peer, seal, hidden })
        })
        .collect()
}

fn only<T>(mut choices: impl Iterator<Item = T>) -> Option<T> {
    let item = choices.next()?;
    choices.next().is_none().then_some(item)
}

pub(super) fn file_pair(src: &Path, records: &str) -> Result<Option<(PathBuf, PathBuf)>> {
    let calls = rows(records)?;
    let Some(cast) = only(calls.iter().filter(|c| c.kind == "cast")) else { return Ok(None) };
    let Some(lossy) = only(calls.iter().filter(|c| {
        c.tr == cast.tr
            && c.kind == "lossy"
            && calls.iter().any(|k| k.kind == "string" && k.member == c.member && k.target == cast.member)
    })) else {
        return Ok(None);
    };
    let (slice, _) = crate::storage::at(src, lossy.target)?;
    let (vector, _) = crate::storage::at(src, cast.member)?;
    Ok((slice != vector).then_some((slice, vector)))
}

fn pos(path: &Path, location: &str) -> Option<usize> {
    let (p, n) = location.rsplit_once(':')?;
    (path == Path::new(p)).then(|| n.parse().ok())?
}

fn id(i: &syn::Ident) -> usize {
    i.span().byte_range().start
}

fn name(key: &str) -> bool {
    !key.is_empty() && key.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

fn prefix(scope: &str) -> Option<String> {
    if scope.is_empty() {
        return Some(String::new());
    }
    scope.split("::").all(name).then(|| format!("{}-", scope.replace("::", "-")))
}

fn method(tr: &syn::ItemTrait, index: usize) -> Option<&TraitItemFn> {
    only(tr.items.iter().filter_map(|m| match m {
        TraitItem::Fn(f) if id(&f.sig.ident) == index => Some(f),
        _ => None,
    }))
}

fn implementation<'a>(i: &'a syn::ItemImpl, method: &str) -> Option<&'a ImplItemFn> {
    only(i.items.iter().filter_map(|m| match m {
        ImplItem::Fn(f) if f.sig.ident == method => Some(f),
        _ => None,
    }))
}

fn tail(body: &syn::Block) -> Option<&Expr> {
    let [Stmt::Expr(e, None)] = body.stmts.as_slice() else { return None };
    Some(e)
}

fn method_call(e: &Expr) -> Option<&syn::ExprMethodCall> {
    let Expr::MethodCall(c) = e else { return None };
    (c.args.is_empty() && matches!(&*c.receiver, Expr::Path(p) if p.path.is_ident("self"))).then_some(c)
}

pub(super) fn conversion(body: &syn::Block) -> Option<(&Expr, &syn::ExprMethodCall)> {
    let Expr::Call(call) = tail(body)? else { return None };
    if call.args.len() != 1 {
        return None;
    }
    Some((&call.func, method_call(call.args.first()?)?))
}

pub(super) struct Input<'a> {
    pub file: &'a Path,
    pub ast: &'a syn::File,
    pub code: &'a str,
}

impl Input<'_> {
    fn text(&self, f: &ImplItemFn) -> &str {
        &self.code[f.sig.ident.span().byte_range().start..f.block.span().byte_range().end]
    }
}

// In addition to proving a cast safe inside a Result::map, we can
// relate the returned bytes to the input when the closure returns that
// very cast. No replacement, secondary call or shortened slice.
fn returned_cast(f: &ImplItemFn) -> bool {
    let [Stmt::Local(saved), Stmt::Expr(Expr::MethodCall(map), None)] = f.block.stmts.as_slice() else { return false };
    let syn::Pat::Ident(view) = &saved.pat else { return false };
    let Some(Expr::Closure(closure)) = map.args.first() else { return false };
    let expr = match closure.body.as_ref() {
        Expr::Block(b) => tail(&b.block),
        e => Some(e),
    };
    let Some(Expr::Unsafe(block)) = expr else { return false };
    let Some(Expr::Call(call)) = tail(&block.block) else { return false };
    call.args.len() == 1 && matches!(&call.args[0],Expr::Path(p) if p.path.is_ident(&view.ident))
}

// Recover the same trait and the existing selected implementation,
// without relying on a public export name or the order of declarations.
struct Slice {
    trait_name: String,
    scope: String,
    read: String,
    cast: String,
    borrowed: Option<super::borrowed::Shape>,
    text: String,
    mapped: Option<String>,
}

fn slice(input: &Input<'_>, target: &str, records: &str, casts: &super::Casts, relative: &Path) -> Option<Slice> {
    let at = pos(input.file, target)?;
    let (tr, f) = only(input.ast.items.iter().filter_map(|item| match item {
        Item::Trait(t) => Some((t, method(t, at)?)),
        _ => None,
    }))?;
    let text = f.sig.ident.to_string();
    let imp = only(input.ast.items.iter().filter_map(|item| match item {
        Item::Impl(i)
            if i.trait_.as_ref()?.1.is_ident(&tr.ident)
                && matches!(&*i.self_ty,Type::Slice(s) if matches!(&*s.elem,Type::Path(t) if t.path.is_ident("u8"))) =>
        {
            Some(i)
        }
        _ => None,
    }))?;
    let projected = implementation(imp, &text)?;
    let (raw, func, read) = only(imp.items.iter().filter_map(|m| match m {
        ImplItem::Fn(g) if g.sig.unsafety.is_some() => {
            let (func, view) = conversion(&g.block)?;
            Some((g, func, view))
        }
        _ => None,
    }))?;
    let get = implementation(imp, &read.method.to_string())?;
    if !matches!(tail(&get.block)?,Expr::Path(p) if p.path.is_ident("self")) {
        return None;
    }
    let head = format!("{}:{}", input.file.display(), id(&raw.sig.ident));
    let active = records
        .lines()
        .filter_map(|l| {
            let args = l.strip_prefix("byte_conversion\t")?.split('\t').collect::<Vec<_>>();
            (args.len() == 8 && args[2] == head).then_some(args)
        })
        .collect::<Vec<_>>();
    let callee = only(active.iter().filter(|args| args[0] == "cast"))?;
    let identity = only(active.iter().filter(|args| args[0] == "identity"))?;
    if pos(input.file, callee[3])? != func.span().byte_range().start
        || pos(input.file, identity[3])? != id(&read.method)
        || method(tr, pos(input.file, identity[4])?)?.sig.ident != read.method
        || identity[1] != callee[1]
    {
        return None;
    }
    if !name(&tr.ident.to_string())
        || [raw, get, projected].iter().any(|f| {
            f.sig.receiver().is_none_or(|r| r.reference.is_none() || r.mutability.is_some() || r.colon_token.is_some())
                || f.sig.inputs.len() != 1
        })
    {
        return None;
    }
    let scope = format!("{}impl-{}-for-u8", prefix(callee[1])?, tr.ident);
    let tag = format!("{scope}-{text}");
    if !casts.has_view(relative, &tag, input.text(projected)) {
        return None;
    }
    let mapped = only(imp.items.iter().filter_map(|item| {
        let ImplItem::Fn(g) = item else { return None };
        let id = g.sig.ident.to_string();
        if !name(&id)
            || !casts.has_map(relative, &format!("{scope}-{id}"), input.text(g), &read.method.to_string())
            || !returned_cast(g)
        {
            return None;
        }
        Some(id)
    }));
    Some(Slice {
        trait_name: tr.ident.to_string(),
        scope,
        read: read.method.to_string(),
        cast: raw.sig.ident.to_string(),
        borrowed: super::borrowed::selected(input, tr, raw, &read.method, records, callee[1]),
        text,
        mapped,
    })
}

fn route(
    src: &Path,
    bytes: &Input<'_>,
    vector: &Input<'_>,
    validator: &str,
    records: &str,
    casts: &super::Casts,
    all: &[Call<'_>],
) -> Option<Route> {
    let relative = bytes.file.strip_prefix(src).ok()?;
    let cast = only(all.iter().filter(|c| c.kind == "cast"))?;
    let linked = |c: &&Call<'_>| c.tr == cast.tr && c.seal == cast.seal && c.module == cast.module;
    let calls = all.iter().filter(linked).collect::<Vec<_>>();
    let lookup = |owner: &str, kind: &str| only(calls.iter().copied().filter(|c| c.member == owner && c.kind == kind));
    let path = vector.file;
    let tr = only(vector.ast.items.iter().filter_map(|item| match item {
        Item::Trait(t) if id(&t.ident) == pos(path, cast.tr)? => Some(t),
        _ => None,
    }))?;
    let raw = method(tr, pos(path, cast.member)?)?;
    let (func, owned) = conversion(raw.default.as_ref()?)?;
    let take = lookup(cast.member, "move")?;
    if raw.sig.unsafety.is_none()
        || pos(path, cast.site)? != func.span().byte_range().start
        || pos(path, take.site)? != id(&owned.method)
        || method(tr, pos(path, take.target)?)?.sig.ident != owned.method
    {
        return None;
    }
    let mut lossy = None;
    let mut checked = None;
    let mut borrow = None;
    for invoke in calls.iter().filter(|c| c.kind == "string" && c.target == cast.member) {
        let owner = method(tr, pos(path, invoke.member)?)?;
        let Expr::Match(m) = tail(owner.default.as_ref()?)? else { return None };
        let view = lookup(invoke.member, "borrow")?;
        let arg = match &*m.expr {
            Expr::MethodCall(f) => {
                let actual = lookup(invoke.member, "lossy")?;
                let sl = slice(bytes, actual.target, records, casts, relative)?;
                if id(&f.method) != pos(path, actual.site)?
                    || f.method != sl.text
                    || lossy.replace((owner.sig.ident.to_string(), sl)).is_some()
                {
                    return None;
                }
                &*f.receiver
            }
            Expr::Call(f) => {
                let site = format!("use\t{validator}\t{}:{}\t", path.display(), f.func.span().byte_range().start);
                if !records.lines().any(|l| l.starts_with(&site))
                    || checked.replace(owner).is_some()
                    || f.args.len() != 1
                {
                    return None;
                }
                f.args.first()?
            }
            _ => return None,
        };
        let get = method_call(arg)?;
        if id(&get.method) != pos(path, view.site)?
            || method(tr, pos(path, view.target)?)?.sig.ident != get.method
            || borrow.replace(view).is_some_and(|prev| prev.target != view.target || prev.peer != view.peer)
        {
            return None;
        }
    }
    let borrow = borrow?;
    let project = method(tr, pos(path, borrow.target)?)?.sig.ident.to_string();
    let imp = only(vector.ast.items.iter().filter_map(|item| match item {
        Item::Impl(i)
            if i.trait_.as_ref()?.1.is_ident(&tr.ident)
                && matches!(&*i.self_ty,Type::Path(t) if t.path.segments.last()?.ident=="Vec") =>
        {
            Some(i)
        }
        _ => None,
    }))?;
    for (def, peer) in [(project.as_str(), borrow.peer), (owned.method.to_string().as_str(), take.peer)] {
        let f = implementation(imp, def)?;
        if id(&f.sig.ident) != pos(path, peer)? || !matches!(tail(&f.block)?,Expr::Path(p) if p.path.is_ident("self")) {
            return None;
        }
    }
    let (lossy, sl) = lossy?;
    let tr_name = tr.ident.to_string();
    let prefix = prefix(cast.module)?;
    let checked = checked?;
    let retained = retained::select(vector, records, checked, take, &calls, &prefix);
    let checked = checked.sig.ident.to_string();
    let unchecked = raw.sig.ident.to_string();
    let take = owned.method.to_string();
    if ![&tr_name, &sl.read, &sl.cast, &sl.text, &unchecked, &project, &take, &checked, &lossy].iter().all(|s| name(s))
    {
        return None;
    }
    Some(Route {
        slice: relative.to_owned(),
        vector: path.strip_prefix(src).ok()?.to_owned(),
        slice_trait: sl.trait_name,
        vec_trait: tr_name.clone(),
        slices: sl.scope,
        vectors: format!("{prefix}{tr_name}"),
        concrete: format!("{prefix}impl-{tr_name}-for-Vec-u8"),
        project: sl.read,
        unchecked: sl.cast,
        borrowed: sl.borrowed,
        text: sl.text,
        mapped: sl.mapped,
        queries: None,
        edits: None,
        insertion: None,
        cast: unchecked,
        borrow: project,
        take,
        checked,
        lossy,
        hidden: cast.hidden.to_owned(),
        retained,
    })
}

pub(super) fn select(
    src: &Path,
    bytes: &Input<'_>,
    vector: &Input<'_>,
    validator: &str,
    records: &str,
    casts: &super::Casts,
) -> Result<Option<Route>> {
    let Some(mut matched) = route(src, bytes, vector, validator, records, casts, &rows(records)?) else {
        return Ok(None);
    };
    matched.edits = unique::Edits::select([bytes, vector], (&matched.slice_trait, &matched.vec_trait), records);
    matched.insertion = gap::select(vector, &matched, records)?;
    Ok(Some(matched))
}

#[cfg(test)]
#[test]
fn a_safe_conversion_need_not_return_the_input() -> Result<()> {
    let header = |body: &str| -> Result<bool> {
        let code = format!(
            "fn text(&self) -> Result<&str, Fault> {{
                let bytes = self.bytes();
                validate(bytes).map(|_| {{ unsafe {{ {body} }} }})
            }}"
        );
        Ok(returned_cast(&syn::parse_str(&code)?))
    };
    assert!(header("str::from_utf8_unchecked(bytes)")?);
    for body in [
        "str::from_utf8_unchecked(&bytes[..0])",
        "str::from_utf8_unchecked(other)",
        "str::from_utf8_unchecked(bytes); \"unrelated\"",
        "str::from_utf8_unchecked(bytes).trim()",
    ] {
        assert!(!header(body)?, "{body}");
    }
    Ok(())
}
