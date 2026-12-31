//! Merge a captured panic and a join without assuming Rust's thread
//! result alias has the same error type in the dialect. In Rust the
//! alias expansion is MIR-identical. The conversion of the join's
//! error is the same identity operation used for resume_unwind.
use super::*;
use std::collections::BTreeSet;
use syn::spanned::Spanned;

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct Span {
    file: PathBuf,
    lo: usize,
    hi: usize,
}

impl Span {
    fn read(src: &Path, start: &str, end: &str) -> Result<Self> {
        let (file, lo) = crate::storage::at(src, start)?;
        let (other, hi) = crate::storage::at(src, end)?;
        ensure!(file == other && lo < hi, "invalid join span");
        Ok(Self { file, lo, hi })
    }
}

#[derive(Debug, Eq, PartialEq, Ord, PartialOrd)]
struct Identity {
    stored: String,
    task: String,
    owner: String,
    method: String,
    kind: String,
}

#[derive(Debug, Eq, PartialEq)]
struct Merge {
    field: Span,
    output: Span,
    join: Span,
    local_definitions: String,
}

#[derive(Debug, Default, Eq, PartialEq)]
struct Inventory {
    calls: BTreeMap<Identity, Merge>,
    captures: BTreeMap<(String, String, PathBuf), BTreeSet<usize>>,
}

fn matches_capture(rows: &str, variant: &str) -> bool {
    rows.lines()
        .filter_map(|s| s.strip_prefix("join_storage\t"))
        .any(|s| s.split_once('\t').is_some_and(|(v, _)| v == variant))
}

pub(super) fn candidate(rows: &str) -> bool {
    rows.lines()
        .filter_map(|s| s.strip_prefix("join_merge\talias\t"))
        .any(|s| s.split_once('\t').is_some_and(|(v, _)| matches_capture(rows, v)))
}

impl Inventory {
    // Library and test crate hashes differ. Compare canonical names,
    // external definitions and exact source sites across configurations.
    // Full local definition hashes must agree within each configuration.
    fn same_sites(&self, other: &Self) -> bool {
        self.captures == other.captures
            && self.calls.keys().eq(other.calls.keys())
            && self
                .calls
                .values()
                .zip(other.calls.values())
                .all(|(a, b)| a.field == b.field && a.output == b.output && a.join == b.join)
    }

    fn collect(src: &Path, rows: &str, state: &str, previous: Option<&Self>) -> Result<Self> {
        let mut found = Self::default();
        for s in rows.lines().filter_map(|s| s.strip_prefix("join_merge\t")) {
            let keys = s.split('\t').collect::<Vec<_>>();
            let [
                form,
                stored,
                task,
                owner,
                method,
                kind @ ("scoped" | "unscoped"),
                definitions,
                f1,
                f2,
                r1,
                r2,
                j1,
                j2,
            ] = keys.as_slice()
            else {
                bail!("invalid join evidence")
            };
            let id = Identity {
                stored: stored.to_string(),
                task: task.to_string(),
                owner: owner.to_string(),
                method: method.to_string(),
                kind: kind.to_string(),
            };
            if *form != state
                || !matches_capture(rows, stored)
                || previous.is_some_and(|old| !old.calls.contains_key(&id))
            {
                continue;
            }
            ensure!(!definitions.is_empty(), "missing join identities");
            let proof = Merge {
                local_definitions: definitions.to_string(),
                field: Span::read(src, f1, f2)?,
                output: Span::read(src, r1, r2)?,
                join: Span::read(src, j1, j2)?,
            };
            ensure!(found.calls.insert(id, proof).is_none(), "ambiguous joined result");
        }
        for s in rows.lines().filter_map(|s| s.strip_prefix("join_storage\t")) {
            let [variant, callee, start] = *s.split('\t').collect::<Vec<_>>().as_slice() else {
                bail!("invalid catch evidence")
            };
            if found.calls.keys().any(|k| k.stored == variant) {
                let (file, at) = crate::storage::at(src, start)?;
                ensure!(
                    found.captures.entry((variant.to_owned(), callee.to_owned(), file)).or_default().insert(at),
                    "duplicated capture site"
                );
            }
        }
        if let Some(old) = previous {
            ensure!(
                old.calls.keys().eq(found.calls.keys())
                    && old
                        .calls
                        .values()
                        .zip(found.calls.values())
                        .all(|(a, b)| a.local_definitions == b.local_definitions)
                    && old.captures.keys().eq(found.captures.keys())
                    && old.captures.values().map(BTreeSet::len).eq(found.captures.values().map(BTreeSet::len)),
                "wrong catch, variant or thread join after resolving {state} results"
            );
        }
        Ok(found)
    }
}

pub(super) struct Approved {
    source: [String; 2],
    before: [Inventory; 2],
    pub(super) report: Value,
}

fn convert(original: &str) -> Result<String> {
    let ty = syn::parse_str::<syn::TypePath>(original)?;
    let segment = ty.path.segments.last().context("empty thread result")?;
    let syn::PathArguments::AngleBracketed(args) = &segment.arguments else { bail!("missing result argument") };
    let Some(syn::GenericArgument::Type(input)) = args.args.first() else { bail!("missing result type") };
    ensure!(
        ty.qself.is_none()
            && args.args.len() == 1
            && !original.contains(['\n', '\r', '!', '#'])
            && !original.contains("/*")
            && !original.contains("//"),
        "unsupported thread result spelling"
    );
    let item = original.get(input.span().byte_range()).context("invalid thread result type argument")?;
    Ok(format!(
        "::core::result::Result<{item}, ::std::boxed::Box<dyn ::core::any::Any + ::core::marker::Send + 'static>>"
    ))
}

pub(super) fn prepare(
    src: &Path,
    id: &str,
    p: &Package,
    r: &Resolver<'_>,
    rows: &[String; 2],
) -> Result<Option<Approved>> {
    if !candidate(&rows[0]) && !candidate(&rows[1]) {
        return Ok(None);
    }
    let before = [Inventory::collect(src, &rows[0], "alias", None)?, Inventory::collect(src, &rows[1], "alias", None)?];
    ensure!(before[0].same_sites(&before[1]) && !before[0].calls.is_empty(), "mixed join sites differ under cfg(test)");
    let source = [r.forward(id, p, src, false)?, r.forward(id, p, src, true)?];
    let mir = [r.qualified_mir(id, p, src, false)?, r.qualified_mir(id, p, src, true)?];
    let mut edits = BTreeMap::<PathBuf, BTreeSet<(usize, usize)>>::new();
    for m in before[0].calls.values() {
        for span in [&m.field, &m.output] {
            edits.entry(span.file.clone()).or_default().insert((span.lo, span.hi));
        }
    }
    let imports = crate::import_cleanup::Inventory::capture(edits.keys().cloned().collect(), id, p, src, r)?;
    let mut sites = vec![];
    for (file, changes) in edits {
        let mut code = fs::read_to_string(&file)?;
        let mut right = code.len();
        for (a, b) in changes.into_iter().rev() {
            ensure!(b <= right, "overlapping result types");
            let original = code.get(a..b).context("invalid result type range")?;
            let new = convert(original)?;
            sites.push(json!({"file":file.strip_prefix(src)?,"byte":a,"original":original,"replacement":new}));
            code.replace_range(a..b, &new);
            right = a;
        }
        fs::write(file, code)?;
    }
    let removed = imports.clean(id, p, src, r)?;
    let mut hashes = vec![];
    for (i, old) in mir.into_iter().enumerate() {
        let test = i == 1;
        let after = r.qualified_mir(id, p, src, test)?;
        ensure!(old == after, "concrete panic type changed original Rust MIR, test={test}");
        hashes.push(r.mir_digest(id, p, src, test, &after)?);
    }
    let report = json!({"aliases":sites,"removed_imports":removed,"rust_mir_sha256":hashes,
        "captures":before[0].captures.values().map(BTreeSet::len).sum::<usize>(),
        "verification":"Both Rust configurations retain the captured payload and original alias MIR. Only a join's error passes through IntoPayload. No panic payload can be constructed from Infallible."});
    Ok(Some(Approved { source, before, report }))
}

impl Approved {
    pub(super) fn add_calls(&self, src: &Path, rows: &[String; 2], plan: &mut Sites) -> Result<()> {
        let a = Inventory::collect(src, &rows[0], "explicit", Some(&self.before[0]))?;
        let b = Inventory::collect(src, &rows[1], "explicit", Some(&self.before[1]))?;
        ensure!(a.same_sites(&b), "mixed join sites changed under cfg(test)");
        for (id, m) in a.calls {
            let site = m.join;
            let entry = plan.entry(site.file.strip_prefix(src)?.to_owned()).or_default();
            ensure!(
                entry.insert(site.lo, (site.hi, format!("merged_{}", id.kind))).is_none(),
                "overlapping joined values"
            );
        }
        Ok(())
    }

    pub(super) fn verify(&mut self, src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<()> {
        let mut after = vec![];
        for (k, test) in [false, true].into_iter().enumerate() {
            let rows = r.abort_joins(id, p, src, test)?;
            Inventory::collect(src, &rows, "mapped", Some(&self.before[k]))?;
            after.push(r.forward(id, p, src, test)?);
        }
        self.report["tracked_references"] =
            json!(crate::script::check_forward_locations(&p.src, src, &self.source[0], Some(&self.source[1]), &after)?);
        Ok(())
    }
}

pub(super) fn expression(original: &str) -> Result<String> {
    let syn::Expr::MethodCall(call) = syn::parse_str::<syn::Expr>(original)? else { bail!("expected a join call") };
    ensure!(
        call.turbofish.is_none()
            && call.args.is_empty()
            && call.method == "join"
            && matches!(*call.receiver,syn::Expr::Path(ref p) if p.qself.is_none()&&p.path.get_ident().is_some())
            && !original.contains(['\n', '\r', '#', '!'])
            && !original.contains("/*")
            && !original.contains("//"),
        "expected an unadjusted join receiver"
    );
    Ok(format!("{original}.map_err(crate::{MODULE}::IntoPayload::payload)"))
}
