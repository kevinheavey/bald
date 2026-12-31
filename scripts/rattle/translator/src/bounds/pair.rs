//! Keep the inherited equality visible on both sides of a direct call.
//! A fresh, methodless blanket subtrait means exactly the same thing for
//! this Sized trait. The callee, dispatch and bodies are left intact.
use super::*;

#[derive(Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Key {
    parent: String,
    caller: String,
    target: String,
    assoc: String,
}
#[derive(Debug, Eq, PartialEq)]
struct Site {
    bound: String,
    decl: (PathBuf, usize),
    spans: [(PathBuf, usize, usize); 2],
}
type Rows = BTreeMap<Key, Site>;
type Edits<'a> = (Vec<Value>, BTreeMap<&'a Key, String>);

pub fn candidate(records: &str) -> bool {
    records.lines().any(|line| {
        let mut f = line.split('\t');
        f.next() == Some("forwarded_pair") && f.next() == f.next()
    })
}

fn rows(src: &Path, records: &str) -> Result<Rows> {
    let mut out = Rows::new();
    let span = |a: &str, b: &str| -> Result<_> {
        let (file, start) = at(src, a)?;
        let (other, end) = at(src, b)?;
        ensure!(file == other && start < end, "invalid tuple requirement");
        Ok((file, start, end))
    };
    for line in records.lines().filter(|s| s.starts_with("forwarded_pair\t")) {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [_, parent, bound, caller, target, assoc, decl, a, b, c, d] = fields.as_slice() else {
            bail!("invalid tuple requirement record")
        };
        let key = Key {
            parent: parent.to_string(),
            caller: caller.to_string(),
            target: target.to_string(),
            assoc: assoc.to_string(),
        };
        let site = Site { bound: bound.to_string(), decl: at(src, decl)?, spans: [span(a, b)?, span(c, d)?] };
        if let Some(old) = out.get(&key) {
            ensure!(old == &site, "multiple distinct tuple requirements on one call");
        } else {
            out.insert(key, site);
        }
    }
    Ok(out)
}

fn apply_bounds<'a>(src: &Path, plan: &'a Rows) -> Result<Edits<'a>> {
    let mut replacements = BTreeMap::<PathBuf, BTreeMap<usize, (usize, String)>>::new();
    let mut declarations = BTreeMap::<PathBuf, BTreeSet<String>>::new();
    let mut expected = BTreeMap::new();
    let mut changes = vec![];
    for (key, site) in plan {
        if site.bound != key.parent {
            expected.insert(key, site.bound.clone());
            continue;
        }
        let (prefix, name) = key.parent.rsplit_once("::").context("missing declaring trait")?;
        let ident = syn::parse_str::<syn::Ident>(name)?;
        let marker = format!("__RtBoundFor{ident}");
        let alias = format!("{prefix}::{marker}");
        syn::parse_str::<syn::Path>(&format!("crate{alias}"))?;
        let (owner, decl) = &site.decl;
        let body = fs::read_to_string(src.join(owner))?;
        let parsed = syn::parse_file(&body)?;
        ensure!(!body.contains(&marker) && parsed.items.iter().any(|item|
            matches!(item,syn::Item::Trait(t) if t.ident==ident && t.ident.span().byte_range().start==*decl && t.generics.params.is_empty() && t.unsafety.is_none() && t.auto_token.is_none())),
            "tuple requirement needs an ordinary top-level trait and a fresh name");
        declarations.entry(owner.clone()).or_default().insert(format!(
            "\n#[doc(hidden)]\npub trait {marker}: {name} {{}}\nimpl<__RtType: {name}> {marker} for __RtType {{}}\n"
        ));
        for (file, lo, hi) in &site.spans {
            let code = fs::read_to_string(src.join(file))?;
            let text = code.get(*lo..*hi).context("missing tuple requirement")?;
            let path = path(text)?;
            let segment = path.segments.last().context("empty constrained trait path")?;
            let PathArguments::AngleBracketed(args) = &segment.arguments else {
                bail!("missing associated type constraint")
            };
            ensure!(
                segment.ident == ident
                    && args.args.len() == 1
                    && matches!(args.args.first(),Some(syn::GenericArgument::AssocType(x)) if
                    x.generics.is_none() && key.assoc.rsplit("::").next()==Some(x.ident.to_string().as_str())
                    && matches!(&x.ty,syn::Type::Tuple(t) if t.elems.len()==2)),
                "unsupported tuple requirement spelling"
            );
            let end = lo + segment.ident.span().byte_range().end;
            let edit = (end, format!("crate{alias}"));
            ensure!(
                replacements.entry(file.clone()).or_default().insert(*lo, edit.clone()).is_none_or(|old| old == edit),
                "different traits constrain one tuple"
            );
        }
        expected.insert(key, alias.clone());
        changes.push(json!({"caller":key.caller,"callee":key.target,"associated_type":key.assoc,
            "original":key.parent,"blanket":alias,"source":owner.strip_prefix(src)?}));
    }
    ensure!(!changes.is_empty(), "no forwarded tuple equality");
    for file in replacements.keys().chain(declarations.keys()).collect::<BTreeSet<_>>() {
        let path = src.join(file);
        let mut text = fs::read_to_string(&path)?;
        let mut before = text.len();
        if let Some(edits) = replacements.get(file) {
            for (&lo, (end, insert)) in edits.iter().rev() {
                ensure!(*end <= before && lo < *end, "overlapping tuple requirement changes");
                text.replace_range(lo..*end, insert);
                before = lo;
            }
        }
        if let Some(items) = declarations.get(file) {
            for decl in items {
                text.push_str(decl);
            }
        }
        syn::parse_file(&text)?;
        fs::write(path, text)?;
    }
    Ok((changes, expected))
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, facts: &str) -> Result<Value> {
    let first = rows(src, facts)?;
    let (other, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    let second = rows(src, &other.context("forwarded tuple equality requires both Rust configurations")?)?;
    ensure!(first == second, "tuple requirement changes with cfg(test)");
    checked_bounds(src, id, p, r, "forwarded tuple equality", || {
        let (sites, wanted) = apply_bounds(src, &first)?;
        Ok((sites, move |updated: &str, _test| {
            let now = rows(src, updated)?;
            ensure!(
                now.len() == wanted.len() && now.iter().all(|(k, row)| wanted.get(k) == Some(&row.bound)),
                "changed forwarded call or associated type"
            );
            Ok(())
        }))
    })
}
