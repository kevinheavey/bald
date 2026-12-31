//! Project an allocator-backed owner only inside a captured application.
//! The compiler recognizes its pointer/marker/state layout. Syntax below
//! merely nominates source spans. Keep roots and their transitive callees,
//! including references in retained but uninstantiated functions.
use super::{Row, read};
use crate::reach::{Cut, Evidence, definition, location};
use anyhow::{Context, Result, ensure};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{Item, UseTree, spanned::Spanned, visit::Visit};

// Check the whole set of implementation headers, including empty marker
// implementations that the body index cannot see. The syntax of retained
// methods can only have changed at a removed sibling's byte range.
pub(super) fn verify(before: &Path, after: &Path, unit: &str, cuts: &[Cut]) -> Result<BTreeSet<(String, usize)>> {
    fn header_id(old: &Row, new: &Row, delta: usize) -> Result<bool> {
        let a = definition(&old.id)?;
        let b = definition(&new.id)?;
        // A use can have a new anonymous use index. Its resolved module
        // identity and both locations must still match.
        if old.kind == "module" {
            return Ok(true);
        }
        if old.kind == "storage" || delta == 0 {
            return Ok(old.id == new.id);
        }
        Ok(a != b && old.id.split_once(a) == new.id.split_once(b))
    }
    let mut omitted = BTreeSet::new();
    let mut kept = vec![];
    let indexed = |row: &&Row| !matches!(row.kind.as_str(), "other" | "owner_cast");
    let original = read(before, unit)?;
    let actual = read(after, unit)?;
    ensure!(original.iter().filter(|r| r.kind == "storage").count() == 1, "missing original owner");
    for row in original.iter().filter(indexed) {
        if let Some(c) = cuts.iter().find(|c| c.reason == STORAGE && covers(c, &row.invocation)) {
            ensure!(row.kind != "storage", "cannot remove the owner");
            if row.kind != "module" {
                if row.invocation == row.lo {
                    ensure!(
                        location(&row.hi).is_some_and(|(p, end)| c.path == Path::new(p)
                            && end <= c.range.end
                            && end > c.range.start),
                        "partial impl removal in {unit}"
                    );
                } else {
                    ensure!(
                        c.range.start == 0 && c.range.end as u64 == fs::metadata(&c.path)?.len(),
                        "only whole modules may remove generated impls"
                    );
                }
                ensure!(omitted.insert((row.scope.clone(), row.index)), "duplicate impl number at {}", row.invocation);
            }
        } else {
            kept.push(row);
        }
    }
    let mut reduced = actual.iter().filter(indexed);
    for row in kept {
        let next = reduced.next().context("missing owner or impl header")?;
        let delta = omitted.range((row.scope.clone(), 0)..(row.scope.clone(), row.index)).count();
        ensure!(
            row.kind == next.kind
                && row.identity == next.identity
                && row.invocation == next.invocation
                && row.lo == next.lo
                && row.hi == next.hi
                && row.scope == next.scope
                && header_id(row, next, delta)?
                && (matches!(row.kind.as_str(), "module" | "storage") || row.index == next.index + delta),
            "retained implementation changed at {}",
            row.invocation
        );
    }
    ensure!(reduced.next().is_none(), "added implementation in owner projection");
    Ok(omitted)
}

pub(in crate::reach) const STORAGE: &str = "dormant API of an owning pointer";

// Collect type syntax only for a candidate that survived local projection.
// The second, whole-Cargo build then visits every unit, including a binary
// that was not a candidate for API reduction.
pub(in crate::reach) fn request(before: &Path, dir: &Path, cuts: &[Cut]) -> Result<()> {
    let mut ids = vec![];
    for unit in cuts
        .iter()
        .filter(|c| c.reason == STORAGE)
        .filter_map(|c| c.owners.first()?.split_once(':').map(|(name, _)| name))
        .collect::<BTreeSet<_>>()
    {
        let markers = read(before, unit)?;
        let targets = markers.iter().filter(|r| r.kind == "storage").collect::<Vec<_>>();
        let [owner] = targets.as_slice() else { anyhow::bail!("ambiguous storage declaration in {unit}") };
        ids.push(definition(&owner.id)?.to_owned());
    }
    if !ids.is_empty() {
        fs::write(dir.join("storage-ids"), ids.join("\n"))?;
    }
    Ok(())
}

struct Group {
    pieces: Vec<Cut>,
    module: Option<String>,
}
impl Group {
    fn methods(c: Cut) -> Self {
        Self { pieces: vec![c], module: None }
    }
    fn bodies(&self) -> impl Iterator<Item = &String> {
        self.pieces.iter().flat_map(|p| &p.owners)
    }
}

fn covers(c: &Cut, site: &str) -> bool {
    location(site).is_some_and(|(path, byte)| c.path == Path::new(path) && c.range.contains(&byte))
}
fn piece(ev: &Evidence, file: &Path, range: Range<usize>) -> Result<Cut> {
    let paths = ev.defs.get(file.to_str().context("invalid source path")?);
    let owners = paths.into_iter().flatten().filter(|(byte, _)| range.contains(byte)).map(|(_, o)| o.clone()).collect();
    Ok(Cut { path: file.to_path_buf(), range, owners, reason: STORAGE })
}

#[derive(Default)]
struct Protected(bool);
impl<'a> Visit<'a> for Protected {
    fn visit_attribute(&mut self, a: &syn::Attribute) {
        if a.path().is_ident("doc") {
            return;
        }
        if [
            "test",
            "bench",
            "no_mangle",
            "export_name",
            "link",
            "link_section",
            "macro_export",
            "used",
            "path",
            "unsafe",
        ]
        .iter()
        .any(|name| a.path().is_ident(name))
            || ((a.path().is_ident("cfg") || a.path().is_ident("cfg_attr"))
                && a.meta.require_list().is_ok_and(|m| {
                    m.tokens
                        .to_string()
                        .split(|c: char| !c.is_alphanumeric() && c != '_')
                        .any(|s| s == "test" || s == "path")
                }))
        {
            self.0 = true;
        }
    }
    fn visit_item_static(&mut self, _: &syn::ItemStatic) {
        self.0 = true
    }
    fn visit_item_foreign_mod(&mut self, _: &syn::ItemForeignMod) {
        self.0 = true
    }
    fn visit_item_const(&mut self, _: &syn::ItemConst) {
        self.0 = true
    }
}
fn source(file: &Path, root: &Path) -> Result<(usize, syn::File)> {
    ensure!(
        file.starts_with(root) && file.canonicalize()?.starts_with(root.canonicalize()?),
        "owner source outside package"
    );
    let s = fs::read_to_string(file)?;
    ensure!(!s.starts_with('\u{feff}'), "unexpected byte order mark");
    Ok((s.len(), syn::parse_file(&s)?))
}

fn contains_owner(imp: &syn::ItemImpl, owner: &str) -> bool {
    struct Mentions<'a>(&'a str, bool);
    impl<'a> Visit<'a> for Mentions<'_> {
        fn visit_type_path(&mut self, t: &'a syn::TypePath) {
            self.1 |= t.path.segments.last().is_some_and(|seg| seg.ident == self.0);
            syn::visit::visit_type_path(self, t)
        }
    }
    let mut m = Mentions(owner, false);
    m.visit_type(&imp.self_ty);
    if let Some((_, t, _)) = &imp.trait_ {
        m.visit_path(t)
    }
    m.1
}

// A similarly shaped general-purpose owner need not have any active
// slice operations. Only nominate it if the compiler saw a consumer
// or an actual instance of a method in its slice implementation.
fn active_slices(ev: &Evidence, file: &Path, items: &[Item], owner: &str) -> Result<bool> {
    for item in items {
        let Item::Impl(i) = item else { continue };
        let syn::Type::Path(p) = i.self_ty.as_ref() else { continue };
        let Some(segment) = p.path.segments.last() else { continue };
        let syn::PathArguments::AngleBracketed(args) = &segment.arguments else { continue };
        if i.trait_.is_some()
            || segment.ident != owner
            || !matches!(args.args.first(), Some(syn::GenericArgument::Type(syn::Type::Slice(_))))
        {
            continue;
        }
        for member in &i.items {
            let syn::ImplItem::Fn(f) = member else { continue };
            let part = piece(ev, file, f.span().byte_range())?;
            for id in &part.owners {
                let hash = definition(id)?;
                if ev.instances.contains(hash)
                    || ev.references.get(hash).is_some_and(|refs| {
                        refs.iter().any(|from| location(from).is_some_and(|(path, _)| Path::new(path) != file))
                    })
                {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

fn owner_items(
    ev: &Evidence,
    file: &Path,
    items: &[Item],
    name: &str,
    rows: &[Row],
    groups: &mut Vec<Group>,
    blocks: &mut Vec<Cut>,
) -> Result<()> {
    for item in items {
        if let Item::Mod(m) = item
            && let Some((_, nested)) = &m.content
        {
            owner_items(ev, file, nested, name, rows, groups, blocks)?;
            continue;
        }
        let Item::Impl(imp) = item else { continue };
        if imp.unsafety.is_some() || imp.defaultness.is_some() || !contains_owner(imp, name) {
            continue;
        }
        let mut protected = Protected::default();
        protected.visit_item_impl(imp);
        if protected.0 {
            continue;
        }
        let full = piece(ev, file, item.span().byte_range())?;
        // An active top-level impl has a direct site in the expanded crate.
        let Some(row) = rows.iter().find(|r| {
            matches!(r.kind.as_str(), "impl" | "inherent") && r.invocation == r.lo && covers(&full, &r.invocation)
        }) else {
            continue;
        };
        if let Some((neg, _, _)) = &imp.trait_ {
            if neg.is_some()
                || row.kind != "impl"
                || row.identity.ends_with(":ownership")
                || !imp.items.iter().all(|i| {
                    matches!(i,syn::ImplItem::Fn(f) if f.sig.abi.is_none()) || matches!(i, syn::ImplItem::Type(_))
                })
            {
                continue;
            }
            groups.push(Group::methods(full));
        } else if row.kind == "inherent"
            && imp.items.iter().all(|i| matches!(i,syn::ImplItem::Fn(f) if f.sig.abi.is_none()))
        {
            for method in &imp.items {
                let member = piece(ev, file, method.span().byte_range())?;
                if !member.owners.is_empty() {
                    groups.push(Group::methods(member));
                }
            }
            if !full.owners.is_empty() {
                blocks.push(full)
            }
        }
    }
    Ok(())
}

fn siblings(
    src: &Path,
    parent: &Path,
    items: &[Item],
    file: &Path,
    ev: &Evidence,
    rows: &[Row],
    groups: &mut Vec<Group>,
) -> Result<()> {
    let mut active = BTreeSet::<PathBuf>::new();
    for row in rows {
        if let Some((path, _)) = location(&row.invocation)
            && Path::new(path).starts_with(src)
        {
            active.insert(path.into());
        }
    }
    for path in ev.defs.keys() {
        if Path::new(path).starts_with(src) {
            active.insert(path.into());
        }
    }
    let dir = parent.parent().context("missing parent module")?;
    'modules: for item in items {
        let Item::Mod(m) = item else { continue };
        if m.content.is_some()
            || m.unsafety.is_some()
            || !m.attrs.iter().all(|a| a.path().is_ident("cfg") || a.path().is_ident("doc"))
        {
            continue;
        }
        let name = m.ident.to_string();
        let sub = dir.join(&name);
        let mut pieces = vec![piece(ev, parent, item.span().byte_range())?];
        let single = sub.with_extension("rs");
        if single == file
            || file.starts_with(&sub)
            || !(active.contains(&single) || active.contains(&sub.join("mod.rs")))
        {
            continue;
        }
        for child in active.iter().filter(|p| **p == single || p.starts_with(&sub)) {
            if child.extension().is_none_or(|ext| ext != "rs") {
                continue 'modules;
            }
            let (len, syntax) = source(child, src)?;
            let mut protected = Protected::default();
            protected.visit_file(&syntax);
            if protected.0 {
                continue 'modules;
            }
            pieces.push(piece(ev, child, 0..len)?);
        }
        if pieces.iter().any(|c| !c.owners.is_empty()) {
            groups.push(Group { module: Some(name), pieces });
        }
    }
    Ok(())
}

// Retaining a group can make other groups necessary. Work to a fixed point,
// using compiler definition hashes rather than printed names.
fn prune(ev: &Evidence, groups: &mut Vec<Group>, obligations: &str) -> Result<()> {
    let hooks =
        obligations.lines().map(|l| l.split('\t').nth(1).context("invalid obligation")).collect::<Result<Vec<_>>>()?;
    loop {
        let mut keep = BTreeSet::new();
        let inside = |site: &str| groups.iter().flat_map(|g| &g.pieces).any(|c| covers(c, site));
        for (i, g) in groups.iter().enumerate() {
            if g.pieces.iter().any(|p| hooks.iter().any(|h| covers(p, h)) || ev.used.iter().any(|u| covers(p, u))) {
                keep.insert(i);
                continue;
            }
            for body in g.bodies() {
                let k = definition(body)?;
                if ev.instances.contains(k) || ev.references.get(k).is_some_and(|rs| rs.iter().any(|s| !inside(s))) {
                    keep.insert(i);
                    break;
                }
            }
        }
        // Only sibling modules connected to this particular owner API.
        let mut connected = BTreeSet::new();
        let mut by_body = BTreeMap::new();
        for (i, g) in groups.iter().enumerate() {
            if keep.contains(&i) {
                continue;
            }
            if g.module.is_none() {
                connected.insert(i);
            }
            for body in g.bodies() {
                by_body.insert(definition(body)?, i);
            }
        }
        loop {
            let count = connected.len();
            for (i, g) in groups.iter().enumerate() {
                if keep.contains(&i) {
                    continue;
                }
                for body in g.bodies() {
                    for (target, _) in ev.calls.get(body).into_iter().flatten() {
                        if let Some(&other) = by_body.get(definition(target)?)
                            && (connected.contains(&i) || connected.contains(&other))
                        {
                            connected.insert(i);
                            connected.insert(other);
                        }
                    }
                }
            }
            if count == connected.len() {
                break;
            }
        }
        if connected.len() == groups.len() {
            return Ok(());
        }
        let mut index = 0;
        groups.retain(|_| {
            index += 1;
            connected.contains(&(index - 1))
        });
    }
}

fn imports(
    ev: &Evidence,
    items: &[Item],
    file: &Path,
    base: &str,
    names: &BTreeSet<String>,
    cuts: &mut Vec<Cut>,
) -> Result<()> {
    for item in items {
        if let Item::Use(u) = item
            && u.leading_colon.is_none()
            && let UseTree::Path(prefix) = &u.tree
            && prefix.ident == base
            && let UseTree::Path(child) = prefix.tree.as_ref()
            && names.contains(&child.ident.to_string())
            && u.attrs.iter().all(|a| a.path().is_ident("cfg") || a.path().is_ident("doc"))
        {
            let cut = piece(ev, file, item.span().byte_range())?;
            ensure!(cut.owners.is_empty(), "unexpected body inside an import");
            cuts.push(cut)
        }
    }
    Ok(())
}

pub(in crate::reach) fn plan(dir: &Path, unit: &str, src: &Path, ev: &Evidence) -> Result<Vec<Cut>> {
    if !dir.join(format!("{unit}.index")).is_file() {
        return Ok(vec![]);
    }
    let rows = read(dir, unit)?;
    let owners = rows.iter().filter(|r| r.kind == "storage").collect::<Vec<_>>();
    let [storage] = owners.as_slice() else { return Ok(vec![]) };
    let Some((path, start)) = location(&storage.invocation) else { return Ok(vec![]) };
    let file = Path::new(path);
    if !file.starts_with(src) || storage.invocation != storage.lo {
        return Ok(vec![]);
    }
    let parent = file.with_file_name("mod.rs");
    if parent == file || !parent.is_file() {
        return Ok(vec![]);
    }
    let (_, syntax) = source(file, src)?;
    let Some(Item::Struct(decl)) = syntax.items.iter().find(|item| item.span().byte_range().contains(&start)) else {
        return Ok(vec![]);
    };
    if decl.ident != storage.identity
        || !active_slices(ev, file, &syntax.items, &storage.identity)?
        || !matches!(decl.fields, syn::Fields::Unnamed(_))
        || decl.fields.iter().any(|f| !matches!(f.vis, syn::Visibility::Inherited))
        || !decl.generics.type_params().next().is_some_and(|p| {
            p.bounds.iter().any(|b| {
                matches!(b,syn::TypeParamBound::Trait(t)
            if matches!(t.modifier,syn::TraitBoundModifier::Maybe(_)) && t.path.is_ident("Sized"))
            })
        })
    {
        return Ok(vec![]);
    }
    let mut groups = vec![];
    let mut blocks = vec![];
    owner_items(ev, file, &syntax.items, &storage.identity, &rows, &mut groups, &mut blocks)?;
    let (_, container) = source(&parent, src)?;
    siblings(src, &parent, &container.items, file, ev, &rows, &mut groups)?;
    let obligations = fs::read_to_string(dir.join(format!("{unit}.obligations")))?;
    prune(ev, &mut groups, &obligations)?;
    let names = groups.iter().filter_map(|g| g.module.clone()).collect::<BTreeSet<_>>();
    let mut cuts = groups.into_iter().flat_map(|g| g.pieces).collect::<Vec<_>>();
    for block in blocks {
        let inside =
            |c: &Cut| c.path == block.path && block.range.start <= c.range.start && block.range.end >= c.range.end;
        if block.owners.iter().all(|o| cuts.iter().any(|c| inside(c) && c.owners.contains(o))) {
            cuts.retain(|c| !inside(c));
            cuts.push(block);
        }
    }
    imports(ev, &syntax.items, file, "super", &names, &mut cuts)?;
    imports(ev, &container.items, &parent, "self", &names, &mut cuts)?;
    if !cuts.iter().any(|c| !c.owners.is_empty()) {
        return Ok(vec![]);
    }
    for row in obligations.lines() {
        let anchor = row.split('\t').nth(1).context("missing obligation position")?;
        if cuts.iter().any(|c| covers(c, anchor)) {
            return Ok(vec![]);
        }
    }
    cuts.sort_by(|a, b| (&a.path, a.range.start).cmp(&(&b.path, b.range.start)));
    ensure!(
        cuts.windows(2).all(|p| p[0].path != p[1].path || p[0].range.end <= p[1].range.start),
        "overlapping owner cuts"
    );
    Ok(cuts)
}
