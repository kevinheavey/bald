//! A private application may not instantiate all the local traits of an
//! external library. Consider a single resolved implementation at a time.
//! Keep a view and its forwarding owners together. Do not rely on the
//! absence of a monomorphization to decide whether a bound is required.
use super::*;
use crate::{graph::Package, resolve::Resolver};

pub(in crate::reach) const IMPL: &str = "unused local trait implementation for a standard borrowed or owned view";
pub(in crate::reach) const IMPORT: &str = "import used only by omitted view implementations";

pub(super) fn eligible(kind: &str) -> bool {
    matches!(kind, "view" | "box_view" | "cow_view" | "view_delegate")
}

fn regular(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().all(|a| {
        let path = a.path();
        if path.is_ident("doc") || path.is_ident("inline") || path.is_ident("cfg") {
            return true;
        }
        if !path.is_ident("cfg_attr") {
            return false;
        }
        use syn::{Meta, Token, punctuated::Punctuated};
        a.parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated)
            .is_ok_and(|items| items.len() == 2 && items[1].path().is_ident("doc"))
    })
}

fn subject(i: &Item, row: &Row) -> bool {
    match i {
        Item::Impl(item) => {
            item.defaultness.is_none()
                && item.unsafety.is_none()
                && matches!(item.trait_, Some((None, _, _)))
                && regular(&item.attrs)
                && row.lo == row.invocation
                && !item.items.is_empty()
                && item.items.iter().all(|method| {
                    matches!(method,syn::ImplItem::Fn(f) if f.defaultness.is_none() && regular(&f.attrs)
                    && f.sig.asyncness.is_none() && f.sig.constness.is_none() && f.sig.abi.is_none()
                    && f.sig.unsafety.is_none())
                })
        }
        // A single invocation may define just the one implementation.
        // Its transcriber is shared. Never edit the macro definition.
        Item::Macro(m) => m.ident.is_none() && regular(&m.attrs) && row.lo != row.invocation,
        _ => false,
    }
}

fn candidate(
    row: &Row,
    files: &BTreeMap<String, syn::File>,
    inventory: &[Row],
    ev: &Evidence,
    prior: &[Cut],
) -> Result<Option<Cut>> {
    let Some((file, offset)) = location(&row.invocation) else { return Ok(None) };
    let Some(parsed) = files.get(file) else { return Ok(None) };
    let path = Path::new(file);
    let Some(item) = parsed.items.iter().find(|i| i.span().byte_range().contains(&offset)) else { return Ok(None) };
    if !subject(item, row) {
        return Ok(None);
    }
    let range = item.span().byte_range();
    if prior.iter().any(|cut| cut.path == path && cut.range.start < range.end && range.start < cut.range.end) {
        return Ok(None);
    }
    for other in inventory {
        if other.id == row.id {
            continue;
        }
        if matches!(location(&other.invocation),Some((p,n)) if p==file && range.contains(&n))
            && (matches!(item, Item::Macro(_)) || other.kind != "other" || other.invocation == row.invocation)
        {
            return Ok(None);
        }
    }
    let mut owners = Vec::new();
    let Some(defs) = ev.defs.get(file) else { return Ok(None) };
    for (at, owner) in defs.iter().filter(|(at, _)| range.contains(at)) {
        let id = definition(owner)?;
        if ev.used.contains(&format!("{file}:{at}")) || ev.instances.contains(id) {
            return Ok(None);
        }
        owners.push(owner.clone());
    }
    if owners.is_empty() {
        return Ok(None);
    }
    Ok(Some(Cut { path: path.to_path_buf(), range, owners, reason: IMPL }))
}

fn used_outside_group(ev: &Evidence, edits: &[Cut]) -> Result<bool> {
    for owner in edits.iter().flat_map(|e| &e.owners) {
        if let Some(sites) = ev.references.get(definition(owner)?) {
            for site in sites {
                let Some((file, n)) = location(site) else { return Ok(true) };
                if !edits.iter().any(|e| e.path == Path::new(file) && e.range.contains(&n)) {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

pub(in crate::reach) fn plan(
    dir: &Path,
    unit: &str,
    p: &Package,
    ev: &Evidence,
    r: &Resolver<'_>,
    prior: &[Cut],
) -> Result<Vec<Cut>> {
    if !p.external || !dir.join(format!("{unit}.index")).is_file() {
        return Ok(Vec::new());
    }
    let rows = read(dir, unit)?;
    let mut files = BTreeMap::new();
    let mut groups = BTreeMap::<(&str, &str, &str), Vec<&Row>>::new();
    for row in rows.iter().filter(|r| eligible(&r.kind)) {
        let (ty, base) = row.identity.rsplit_once(":view(").context("missing view declaration")?;
        let (tr, _) = ty.split_once(':').context("missing view trait")?;
        let family = match row.kind.as_str() {
            "view_delegate" => "view",
            other => other,
        };
        groups.entry((tr, base, family)).or_default().push(row);
        if let Some((path, _)) = location(&row.invocation)
            && Path::new(path).starts_with(&p.src)
            && !files.contains_key(path)
        {
            ensure!(Path::new(path).canonicalize()?.starts_with(p.src.canonicalize()?), "view outside crate");
            let text = fs::read_to_string(path)?;
            ensure!(!text.starts_with('\u{feff}'), "view source with byte order mark");
            files.insert(path.to_owned(), syn::parse_file(&text)?);
        }
    }
    let mut proposed = Vec::new();
    let mut removed = BTreeSet::new();
    'group: for ((_, base, kind), members) in groups {
        if members.iter().filter(|m| m.kind == kind).count() != 1 {
            continue;
        }
        let mut edits = Vec::new();
        for m in members {
            let Some(c) = candidate(m, &files, &rows, ev, prior)? else { continue 'group };
            edits.push(c);
        }
        if used_outside_group(ev, &edits)? {
            continue;
        }
        proposed.extend(edits);
        removed.insert(format!("view_use({base}"));
    }
    if !proposed.is_empty() {
        let additional = super::view_imports::required(unit, p, r, &rows, &proposed, &removed)?;
        proposed.extend(additional);
    }
    Ok(proposed)
}
