//! Supply missing standard collection operations in the Rust dialect.
//! Resolve each call independently, including shared macros, and check
//! the entire Rust MIR while the new path still names std::iter::Extend.
use crate::{graph::Package, resolve::Resolver, storage::at, test_scope::TestScope};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::spanned::Spanned;
pub(crate) mod collect;
mod macros;
#[cfg(test)]
mod tests;

const MODULE: &str = "__rt_bulk";
const REEXPORT: &str = "pub(crate) use ::std::iter::Extend as Append;\n";

#[derive(Debug, Eq, PartialEq, Ord, PartialOrd, Clone)]
struct Site {
    file: PathBuf,
    start: usize,
    end: usize,
}
impl Site {
    fn new(src: &Path, a: &str, b: &str) -> Result<Self> {
        let (file, start) = at(src, a)?;
        let (to, end) = at(src, b)?;
        ensure!(file == to && start < end, "invalid collection span");
        Ok(Self { file: file.strip_prefix(src)?.to_path_buf(), start, end })
    }
}
#[derive(Debug, Eq, PartialEq, Ord, PartialOrd)]
struct Call {
    owner: String,
    kind: String,
    reference: bool,
    expanded: bool,
    binding: String,
}
type Plan = BTreeMap<Site, Vec<Call>>;

pub fn candidate(records: &str) -> bool {
    records.lines().any(|l| l.starts_with("bulk_extend\tstandard\t"))
}

fn plan(src: &Path, rows: &str, state: &str) -> Result<Plan> {
    let mut plan = Plan::new();
    for line in rows.lines().filter(|s| s.starts_with("bulk_extend\t")) {
        let parts = line.split('\t').collect::<Vec<_>>();
        let [_, mode, owner, kind, borrow, form, a, b, binding] = parts.as_slice() else {
            bail!("invalid collection record")
        };
        ensure!(
            *mode == state && matches!(*form, "macro" | "direct") && matches!(*borrow, "reference" | "value"),
            "unexpected collection dispatch"
        );
        let item = Call {
            owner: owner.to_string(),
            kind: kind.to_string(),
            reference: *borrow == "reference",
            expanded: *form == "macro",
            binding: binding.to_string(),
        };
        plan.entry(Site::new(src, a, b)?).or_default().push(item);
    }
    for v in plan.values_mut() {
        v.sort();
    }
    Ok(plan)
}

type Dispatch<'a> = (&'a str, &'a str, Option<(&'a str, bool)>);

fn inventory(plan: &Plan, identity: bool) -> Vec<Dispatch<'_>> {
    let mut all = plan
        .values()
        .flatten()
        .map(|c| (c.owner.as_str(), c.kind.as_str(), identity.then_some((c.binding.as_str(), c.reference))))
        .collect::<Vec<_>>();
    all.sort_unstable();
    all
}

fn helper(plan: &Plan) -> Result<String> {
    let mut code = include_str!("bulk/base.rs.in").to_string();
    for kind in plan.values().flatten().map(|c| c.kind.as_str()).collect::<BTreeSet<_>>() {
        code.push_str(match kind {
            "boxed" => include_str!("bulk/boxed.rs.in"),
            "os_cow" => include_str!("bulk/os_cow.rs.in"),
            "os_ref" => include_str!("bulk/os_ref.rs.in"),
            "os_string" => include_str!("bulk/os_string.rs.in"),
            "set" => include_str!("bulk/set.rs.in"),
            _ => bail!("unrecognized Extend implementation"),
        });
    }
    Ok(code)
}

type Edits = BTreeMap<Site, String>;
fn write(src: &Path, edits: Edits) -> Result<()> {
    let mut files = BTreeMap::new();
    for (site, replacement) in edits.into_iter().rev() {
        let path = src.join(&site.file);
        let (text, limit) = match files.entry(path) {
            std::collections::btree_map::Entry::Vacant(e) => {
                let text = fs::read_to_string(e.key())?;
                e.insert((text, usize::MAX))
            }
            std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
        };
        ensure!(site.end <= *limit && text.get(site.start..site.end).is_some(), "overlapping collection edits");
        text.replace_range(site.start..site.end, &replacement);
        *limit = site.start;
    }
    for (path, (text, _)) in files {
        syn::parse_file(&text)?;
        fs::write(path, text)?;
    }
    Ok(())
}

// Keep method syntax, including the implicit borrow and two-phase
// receiver evaluation. Inserting an explicit &mut creates a reborrow.
fn redirect(src: &Path, plan: &Plan, rename: bool) -> Result<Vec<Value>> {
    let mut sites = vec![];
    let mut edits = Edits::new();
    for (site, calls) in plan {
        let [c] = calls.as_slice() else { bail!("shared collection location after macro expansion") };
        ensure!(!c.expanded, "unexpanded collection receiver");
        let text = fs::read_to_string(src.join(&site.file))?;
        let raw = text.get(site.start..site.end).context("missing collection call")?;
        let call = syn::parse_str::<syn::ExprMethodCall>(raw)?;
        ensure!(
            call.method == "extend"
                && call.args.len() == 1
                && call.turbofish.is_none()
                && call.attrs.is_empty()
                && matches!(*call.receiver, syn::Expr::Path(_))
                && !raw.contains(['\n', '\r', '/']),
            "unsupported collection call syntax"
        );
        let receiver = &raw[call.receiver.span().byte_range()];
        if rename {
            let r = call.method.span().byte_range();
            let key = Site { file: site.file.clone(), start: site.start + r.start, end: site.start + r.end };
            edits.insert(key, "__rt_extend".into());
            continue;
        }
        edits.insert(site.clone(), format!("{{ use crate::{MODULE}::Append as _; {raw} }}"));
        sites.push(json!({"file":site.file,"start":site.start,"end":site.end,"owner":c.owner,
            "operation":c.kind,"rust_impl":c.binding,"receiver":receiver}));
    }
    write(src, edits)?;
    Ok(sites)
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, records: &str) -> Result<Value> {
    let initial = plan(src, records, "standard")?;
    let (other, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    ensure!(
        !initial.is_empty() && initial == plan(src, &other.context("Extend needs both configurations")?, "standard")?,
        "collection sites change under cfg(test)"
    );
    let file = src.join(format!("{MODULE}.rs"));
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    ensure!(!file.try_exists()? && !src.join(MODULE).try_exists()?, "collection module already exists");
    for path in files {
        let source = fs::read_to_string(path)?;
        ensure!(!source.contains(MODULE) && !source.contains("__rt_extend"), "collection module name collision");
    }
    let lib = r.forward(id, p, src, false)?;
    let tests = r.forward(id, p, src, true)?;
    let mir = [r.qualified_mir(id, p, src, false)?, r.qualified_mir(id, p, src, true)?];
    let (concrete, expanded) = macros::expose(src, id, p, r, &initial)?;
    let calls = concrete.as_ref().unwrap_or(&initial);
    let code = helper(calls)?;
    let sites = redirect(src, calls, false)?;
    let root = src.join("lib.rs");
    let main = fs::read_to_string(&root)?;
    let module = |body: &str| format!("\nmod {MODULE} {{\n{body}}}\n");
    fs::write(&root, format!("{main}{}", module(REEXPORT)))?;
    let mut hashes = vec![];
    let mut renumbered = vec![];
    for (test, before) in [false, true].into_iter().zip(mir) {
        let now = r.qualified_mir(id, p, src, test)?;
        renumbered.push(crate::mir_labels::compare(&before, &now).context("redirecting Extend changed Rust MIR")?);
        hashes.push(r.mir_digest(id, p, src, test, &now)?);
    }
    // The comparison above establishes argument evaluation, generic
    // choices and all surrounding code. Also check the actual bodies.
    let scoped = plan(src, &r.discover(id, p, src)?, "standard")?;
    ensure!(inventory(&scoped, true) == inventory(calls, true), "import changed collection dispatch");
    redirect(src, &scoped, true)?;
    let redirected = fs::read_to_string(&root)?;
    let body = redirected.strip_suffix(&module(REEXPORT)).context("lost standard collection re-export")?;
    fs::write(&root, format!("{body}{}", module(&code)))?;
    let mut after = vec![];
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        let translated = plan(src, &r.discover_mode(id, p, src, test)?, "translated")?;
        ensure!(
            translated.values().all(|v| v.len() == 1 && !v[0].expanded)
                && inventory(calls, false) == inventory(&translated, false)
                && calls.values().flatten().map(|c| c.reference).eq(translated.values().flatten().map(|c| c.reference)),
            "unexpected collection delegate"
        );
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &lib, Some(&tests), &after)?;
    Ok(json!({"rule":"standard collection extension","classification":"experimental","sites":sites,
        "expanded_blocks":expanded,"rust_mir_sha256":hashes,"tracked_references":tracked,
        "renumbered_allocations":renumbered,"helper_sha256":crate::reports::digest_bytes(code.as_bytes()),
        "verification":"Both Rust configurations matched MIR with the standard trait re-exported and resolved each final helper call.",
        "limit":"The inserted method implementations need separate behavioral checks."}))
}
