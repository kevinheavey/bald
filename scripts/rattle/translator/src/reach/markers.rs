//! A positive impl with no methods still participates in type checking.
//! Only consider it inside a specific application. Verify all surviving
//! trait headers in the second compilation, in addition to the ordinary
//! body, use, hook and monomorphization checks.
use super::*;
use proc_macro2::{Delimiter, TokenStream, TokenTree};
use syn::Item;

#[cfg(test)]
mod display_tests;
pub(super) mod dyn_format;
mod ownership;
pub(super) mod storage;
#[cfg(test)]
mod tests;
mod view_imports;
#[cfg(test)]
mod view_tests;
pub(super) mod views;
pub(super) use ownership::{BOXED, plan as ownership};

pub(super) const OMITTED: &str = "unsupported wide-pointer or system-ABI marker impl";

pub(super) fn queries_self_pointer(ev: &Evidence, owners: &[String]) -> bool {
    let [owner] = owners else { return false };
    ev.calls.get(owner).is_some_and(|refs| {
        refs.iter().any(|(target, ty)| {
            target.starts_with("core:")
                && (target.ends_with(":core::mem::size_of") || target.ends_with(":std::mem::size_of"))
                && matches!(ty.as_str(), "*mut Self" | "*const Self")
        })
    })
}

#[derive(Debug, PartialEq, Eq)]
struct Row {
    kind: String,
    invocation: String,
    lo: String,
    hi: String,
    scope: String,
    index: usize,
    id: String,
    identity: String,
}

fn read(dir: &Path, unit: &str) -> Result<Vec<Row>> {
    fs::read_to_string(dir.join(format!("{unit}.markers")))?
        .lines()
        .map(|line| {
            let fields = line.split('\t').collect::<Vec<_>>();
            let [kind, call, lo, hi, scope, index, id, identity] = fields.as_slice() else {
                bail!("malformed trait inventory")
            };
            ensure!(id.split_once(':').is_some_and(|(k, _)| k == unit), "unexpected definition in {unit}");
            ensure!(
                matches!(
                    *kind,
                    "module"
                        | "vector"
                        | "wide"
                        | "system"
                        | "impl"
                        | "other"
                        | "owner_cast"
                        | "boxed"
                        | "inherent"
                        | "storage"
                        | "view"
                        | "display_object"
                        | "display_borrow"
                        | "view_delegate"
                        | "box_view"
                        | "cow_view"
                ),
                "unknown trait inventory entry"
            );
            Ok(Row {
                kind: kind.to_string(),
                invocation: call.to_string(),
                lo: lo.to_string(),
                hi: hi.to_string(),
                scope: scope.to_string(),
                index: index.parse()?,
                id: id.to_string(),
                identity: identity.to_string(),
            })
        })
        .collect()
}

// A macro may also expand ordinary function-pointer impls. The only
// template edit we admit is an entire, unadorned impl delimited by
// sibling token trees in a local macro_rules transcriber.
fn template(stream: TokenStream, r: &Range<usize>) -> bool {
    let tokens = stream.into_iter().collect::<Vec<_>>();
    let Some(start) = tokens.iter().position(|t| t.span().byte_range().start == r.start) else { return false };
    let Some(end) = tokens.iter().position(|t| t.span().byte_range().end == r.end) else { return false };
    if start > 0 && !matches!(&tokens[start-1],TokenTree::Group(g) if g.delimiter()==Delimiter::Brace) {
        return false;
    }
    let Some(parts) = tokens.get(start..=end) else { return false };
    let parts = match parts {
        [TokenTree::Ident(i), rest @ ..] if i == "unsafe" => rest,
        other => other,
    };
    matches!(parts,[TokenTree::Ident(i), .., TokenTree::Group(g)] if i=="impl" && g.delimiter()==Delimiter::Brace && g.stream().is_empty())
        && parts.windows(3).any(|win| {
            matches!(win,[TokenTree::Ident(e),TokenTree::Literal(a),TokenTree::Ident(f)]
            if e=="extern" && a.to_string()=="\"system\"" && f=="fn")
        })
}

fn transcriber(tokens: TokenStream, r: &Range<usize>) -> bool {
    tokens.into_iter().collect::<Vec<_>>().windows(3).any(|parts| {
        matches!(parts,[TokenTree::Punct(a),TokenTree::Punct(b),TokenTree::Group(g)]
            if a.as_char()=='=' && b.as_char()=='>' && template(g.stream(),r))
    })
}

fn candidate(path: &Path, range: Range<usize>, rows: &[&Row]) -> Cut {
    Cut { path: path.to_path_buf(), range, reason: OMITTED, owners: rows.iter().map(|r| r.id.clone()).collect() }
}

pub(super) fn plan(dir: &Path, unit: &str, src: &Path) -> Result<Vec<Cut>> {
    if !dir.join(format!("{unit}.index")).is_file() {
        return Ok(vec![]);
    }
    let rows = read(dir, unit)?;
    let mut paths = BTreeSet::new();
    for row in &rows {
        let anchor = match row.kind.as_str() {
            "system" => &row.lo,
            "wide" => &row.invocation,
            _ => continue,
        };
        if let Some((path, _)) = location(anchor)
            && Path::new(path).starts_with(src)
        {
            paths.insert(path);
        }
    }
    let mut result = vec![];
    for file in paths {
        let path = Path::new(file);
        ensure!(path.canonicalize()?.starts_with(src.canonicalize()?), "marker outside crate");
        let text = fs::read_to_string(path)?;
        ensure!(!text.starts_with('\u{feff}'), "byte order mark in marker source {}", path.display());
        let mut sites = BTreeMap::<usize, Vec<&Row>>::new();
        let mut templates = BTreeMap::<(usize, usize), Vec<&Row>>::new();
        for row in &rows {
            if let Some((f, start)) = location(&row.invocation)
                && f == file
            {
                sites.entry(start).or_default().push(row);
            }
            if let (Some((f, start)), Some((g, end))) = (location(&row.lo), location(&row.hi))
                && f == file
                && g == f
                && start < end
            {
                templates.entry((start, end)).or_default().push(row);
            }
        }
        for item in syn::parse_file(&text)?.items {
            let range = item.span().byte_range();
            if let Item::Macro(m) = &item
                && m.ident.is_some()
                && m.mac.path.is_ident("macro_rules")
                && m.attrs.iter().all(|a| a.path().is_ident("doc") || a.path().is_ident("allow"))
            {
                for (&(a, b), group) in &templates {
                    if range.contains(&a)
                        && b <= range.end
                        && group.iter().all(|r| r.kind == "system" && r.invocation != r.lo)
                        && transcriber(m.mac.tokens.clone(), &(a..b))
                    {
                        result.push(candidate(path, a..b, group));
                    }
                }
                continue;
            }
            let group = sites.range(range.clone()).flat_map(|(_, v)| v.iter().copied()).collect::<Vec<_>>();
            if group.is_empty() {
                continue;
            }
            match &item {
                Item::Impl(i)
                    if group.len() == 1
                        && i.items.is_empty()
                        && group[0].lo == group[0].invocation
                        && matches!(group[0].kind.as_str(), "wide" | "system")
                        && i.attrs.iter().all(|a| a.path().is_ident("cfg") || a.path().is_ident("doc")) =>
                {
                    result.push(candidate(path, range, &group));
                }
                _ => {}
            }
        }
    }
    Ok(result)
}

pub(super) fn verify(
    before: &Path,
    after: &Path,
    unit: &str,
    cuts: &[Cut],
    enclosing: &mut BTreeSet<(String, String)>,
    removed_headers: &BTreeSet<(&str, usize, &str)>,
) -> Result<BTreeSet<(String, usize)>> {
    if cuts.iter().any(|c| {
        c.reason == storage::STORAGE && c.owners.iter().any(|k| k.split_once(':').is_some_and(|(name, _)| name == unit))
    }) {
        return storage::verify(before, after, unit, cuts);
    }
    let mut ids = cuts
        .iter()
        .filter(|c| c.reason == OMITTED)
        .flat_map(|c| &c.owners)
        .filter(|id| id.split_once(':').is_some_and(|(name, _)| name == unit))
        .collect::<BTreeSet<_>>();
    let mut omitted = BTreeSet::new();
    let mut receivers = cuts
        .iter()
        .filter(|c| {
            (c.reason == BOXED || c.reason == views::IMPL || c.reason == super::unused_load::FORMAT)
                && c.owners.iter().any(|s| s.split_once(':').is_some_and(|(k, _)| k == unit))
        })
        .collect::<Vec<_>>();
    if ids.is_empty() && receivers.is_empty() {
        return Ok(omitted);
    }
    let original = read(before, unit)?;
    let reduced = read(after, unit)?;
    let mut kept = Vec::new();
    for row in &original {
        if ids.remove(&row.id) {
            ensure!(matches!(row.kind.as_str(), "system" | "wide"), "unexpected omitted header");
            ensure!(omitted.insert((row.scope.clone(), row.index)), "duplicate omitted impl");
        } else if let Some(index)=receivers.iter().position(|cut| {
            ((row.kind=="boxed" && cut.reason==BOXED) || (views::eligible(&row.kind) && cut.reason==views::IMPL)
                || (row.kind=="impl" && cut.reason==super::unused_load::FORMAT &&
                    [" as core::fmt::Debug>"," as std::fmt::Debug>"].iter().any(|suffix|row.id.ends_with(suffix))))
                && matches!(location(&row.invocation),Some((path,at)) if cut.path == Path::new(path) && cut.range.contains(&at))
        }) {
            receivers.remove(index);
            ensure!(omitted.insert((row.scope.clone(),row.index)),"duplicate omitted receiver");
        } else if row.kind=="impl" && removed_headers.contains(&(row.scope.as_str(),row.index,row.invocation.as_str())){
            ensure!(omitted.insert((row.scope.clone(),row.index)), "duplicate omitted body anchor");
        } else if !matches!(row.kind.as_str(),"other"|"owner_cast"|"inherent"|"storage") {
            kept.push(row);
        }
    }
    ensure!(ids.is_empty() && receivers.is_empty() && !omitted.is_empty(), "missing omitted impl in {unit}");
    let mut remaining =
        reduced.iter().filter(|r| !matches!(r.kind.as_str(), "other" | "owner_cast" | "inherent" | "storage"));
    for row in kept {
        let new = remaining.next().context("missing retained trait header")?;
        // A method can contain another trait impl. If the outer impl
        // moved, its method's hash changes too. Require the exact
        // method mapping from the compiler's full impl index.
        enclosing.insert((row.scope.clone(), new.scope.clone()));
        let shift = omitted.range((row.scope.clone(), 0)..(row.scope.clone(), row.index)).count();
        ensure!(
            row.kind == new.kind
                && row.invocation == new.invocation
                && row.lo == new.lo
                && row.hi == new.hi
                && row.identity == new.identity
                && (row.kind == "module" || row.index == new.index + shift),
            "retained header changed at {} ({}, index {} vs {} with shift {})",
            row.invocation,
            row.id,
            row.index,
            new.index,
            shift
        );
    }
    ensure!(remaining.next().is_none(), "new trait headers");
    Ok(omitted)
}
