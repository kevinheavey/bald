//! Spell a lifetime obligation that rustc inferred from the receiver's
//! fields. In particular, an associated type can outlive the borrow even
//! when the parameter that provides it does not.
use super::*;

#[derive(Ord, PartialOrd, PartialEq, Eq)]
struct Projection {
    owner: String,
    record: String,
    implemented: String,
    associated: String,
    predicate: String,
}
#[derive(PartialEq, Eq)]
struct Evidence {
    implementation: (PathBuf, usize),
    field: (PathBuf, usize),
    explicit: bool,
}
type Plan = BTreeMap<Projection, Evidence>;

fn plan(src: &Path, records: &str) -> Result<Plan> {
    let mut sites = Plan::new();
    for line in records.lines().filter(|s| s.starts_with("implied_outlives\t") || s.starts_with("explicit_outlives\t"))
    {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [kind, header, field, owner, record, implemented, associated, parameter, member, lifetime] =
            fields.as_slice()
        else {
            bail!("incomplete associated lifetime evidence")
        };
        let parameter = syn::parse_str::<syn::Ident>(parameter)?;
        let member = syn::parse_str::<syn::Ident>(member)?;
        syn::parse_str::<syn::Lifetime>(lifetime)?;
        let predicate = format!("{parameter}::{member}: {lifetime}");
        syn::parse_str::<syn::WherePredicate>(&predicate)?;
        let key = Projection {
            owner: owner.to_string(),
            record: record.to_string(),
            implemented: implemented.to_string(),
            associated: associated.to_string(),
            predicate,
        };
        let evidence = Evidence {
            implementation: at(src, header)?,
            field: at(src, field)?,
            explicit: *kind == "explicit_outlives",
        };
        ensure!(sites.insert(key, evidence).is_none(), "ambiguous associated lifetime obligation");
    }
    Ok(sites)
}

#[derive(Default)]
struct Headers(BTreeMap<usize, (usize, &'static str)>);
impl<'a> syn::visit::Visit<'a> for Headers {
    fn visit_item_impl(&mut self, item: &'a syn::ItemImpl) {
        if matches!(item.trait_, Some((None, _, _))) && item.unsafety.is_none() && item.defaultness.is_none() {
            let separator = match &item.generics.where_clause {
                None => " where ",
                Some(c) if c.predicates.trailing_punct() || c.predicates.is_empty() => " ",
                Some(_) => ", ",
            };
            self.0.insert(
                item.impl_token.span.byte_range().start,
                (item.brace_token.span.open().byte_range().start, separator),
            );
        }
        syn::visit::visit_item_impl(self, item);
    }
}

fn stage(src: &Path, sites: &Plan) -> Result<Vec<Value>> {
    let mut files = BTreeMap::<&PathBuf, BTreeMap<usize, Vec<&str>>>::new();
    let mut changes = vec![];
    for (projection, evidence) in sites.iter().filter(|(_, e)| !e.explicit) {
        let (file, byte) = &evidence.implementation;
        files.entry(file).or_default().entry(*byte).or_default().push(&projection.predicate);
        changes.push(json!({"source":file.strip_prefix(src)?,"byte":byte,"owner":projection.owner,
            "record":projection.record,"trait":projection.implemented,"associated_type":projection.associated,
            "field":[evidence.field.0.strip_prefix(src)?,evidence.field.1],"predicate":projection.predicate}));
    }
    ensure!(!changes.is_empty(), "missing implied lifetime requirement");
    for (file, impls) in files {
        let path = src.join(file);
        let mut text = fs::read_to_string(&path)?;
        let mut headers = Headers::default();
        syn::visit::Visit::visit_file(&mut headers, &syn::parse_file(&text)?);
        let mut edits = BTreeMap::new();
        for (byte, predicates) in impls {
            let (pos, separator) =
                headers.0.remove(&byte).context("unsupported trait implementation for implied lifetime")?;
            ensure!(
                edits.insert(pos, format!("{separator}{} ", predicates.join(", "))).is_none(),
                "overlapping lifetime edits"
            );
        }
        for (pos, text_to_add) in edits.into_iter().rev() {
            text.insert_str(pos, &text_to_add);
        }
        syn::parse_file(&text)?;
        fs::write(path, text)?;
    }
    Ok(changes)
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, facts: &str) -> Result<Value> {
    let first = plan(src, facts)?;
    let (other, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    let second = plan(src, &other.context("associated lifetime requires both Rust configurations")?)?;
    ensure!(first == second, "associated lifetime changes with cfg(test)");
    checked_bounds(src, id, p, r, "implied associated lifetime", || {
        let sites = stage(src, &first)?;
        Ok((sites, |updated: &str, _test| {
            let now = plan(src, updated)?;
            ensure!(
                now.keys().eq(first.keys()) && now.values().all(|site| site.explicit),
                "implementation does not explicitly state the inferred lifetime requirement"
            );
            Ok(())
        }))
    })
}
