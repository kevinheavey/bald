//! Lift a public transparent byte slice to the same three checked
//! carriers as the private rule. Keep the original name for constructors.
//! Trait impls and explicit types need coordinated edits across modules.
use super::{
    BTreeMap, Context, Evidence, Package, Path, PathBuf, Resolver, Result, Value, at, bail, digest_bytes, ensure, fs,
    json,
};
use std::collections::BTreeSet;
use std::ops::Range;
use syn::{spanned::Spanned, visit::Visit};

mod companions;
mod comparisons;
mod consumer;
mod escapes;
mod imports;
mod macros;
pub(crate) mod overlay;
mod reborrow;
mod result_text;
#[cfg(test)]
mod tests;
mod traits;
mod vector;

#[derive(Default, Debug, Eq, PartialEq)]
struct File {
    // Spans of resolved type paths, not of their enclosing references.
    paths: BTreeSet<(usize, usize)>,
    wrappers: BTreeMap<(usize, usize), String>,
    impls: BTreeMap<usize, String>,
    macros: BTreeMap<usize, Vec<Expansion>>,
    targets: BTreeMap<usize, String>,
    copies: BTreeMap<usize, vector::SliceCopy>,
    escapes: BTreeMap<(usize, usize), (usize, usize)>,
    referents: BTreeMap<usize, String>,
    indices: BTreeMap<(usize, usize), String>,
    cows: BTreeSet<(usize, usize)>,
    arguments: BTreeMap<(usize, usize), String>,
}

#[derive(Debug, Eq, PartialEq)]
struct Expansion {
    tr: String,
    related: bool,
    signature: String,
    targets: String,
}

#[derive(Default, Debug, Eq, PartialEq)]
struct Inventory {
    vector: vector::Storage,
    path: String,
    files: BTreeMap<PathBuf, File>,
}

fn inventory(src: &Path, rows: &str) -> Result<(Evidence, Inventory)> {
    let mut inv = Inventory::default();
    let mut base = String::new();
    for row in rows.lines() {
        let fields = row.split('\t').collect::<Vec<_>>();
        match fields.as_slice() {
            ["public", path] => {
                ensure!(inv.path.is_empty(), "multiple exported owners");
                inv.path = path.to_string();
            }
            ["nominal" | "cow_from", path, lo, hi]
            | ["index" | "wrapper", path, lo, hi, _]
            | ["argument", path, lo, hi, _, _] => {
                ensure!(inv.path == *path, "unrelated byte view");
                let (file, start) = at(src, lo)?;
                let (other, end) = at(src, hi)?;
                ensure!(file == other && start < end, "invalid byte view extent");
                let file = inv.files.entry(file).or_default();
                if fields[0] == "nominal" {
                    file.paths.insert((start, end));
                } else if fields[0] == "cow_from" {
                    file.cows.insert((start, end));
                } else if fields[0] == "index" {
                    file.indices.insert((start, end), fields[4].into());
                } else if fields[0] == "wrapper" {
                    ensure!(matches!(fields[4], "owned" | "cow"), "unsupported byte wrapper");
                    ensure!(
                        file.wrappers.insert((start, end), fields[4].into()).is_none_or(|old| old == fields[4]),
                        "ambiguous byte wrapper"
                    );
                } else {
                    ensure!(
                        file.arguments.insert((start, end), fields[4].into()).is_none(),
                        "ambiguous byte view argument"
                    );
                }
            }
            ["vector_owner", site, name, field, "24", "8", owner] => {
                ensure!(inv.vector.name.is_empty(), "multiple byte vector owners");
                inv.vector.decl = at(src, site)?;
                inv.vector.name = (*name).to_string();
                inv.vector.field = (*field).to_string();
                inv.vector.loans.owner = (*owner).into();
            }
            ["vector_op", role, name, site] => {
                ensure!(
                    inv.vector.ops.insert(role.to_string(), (name.to_string(), at(src, site)?)).is_none(),
                    "ambiguous byte vector operation"
                );
            }
            ["owner_copy", kind @ ("field" | "slice"), site, lo, receiver, hi] => {
                let (file, start) = at(src, site)?;
                let (a, lo) = at(src, lo)?;
                let (b, receiver) = at(src, receiver)?;
                let (c, hi) = at(src, hi)?;
                ensure!(
                    file == a && file == b && file == c && start < lo && lo < receiver && receiver < hi,
                    "invalid byte owner copy span"
                );
                let copy = vector::SliceCopy { call: lo..hi, receiver, field: *kind == "field" };
                ensure!(
                    inv.files.entry(file).or_default().copies.insert(start, copy).is_none(),
                    "duplicate byte owner copy"
                );
            }
            ["cow_op", "required", _, _] => inv.vector.cow = true,
            ["debug_scalar", version, start, end, arg, finish] => {
                let (file, start) = at(src, start)?;
                let (a, end) = at(src, end)?;
                let (b, arg) = at(src, arg)?;
                let (c, finish) = at(src, finish)?;
                ensure!(*version == escapes::version(), "different Rust Unicode version");
                ensure!(
                    a == file && b == file && c == file && start < arg && arg < finish && finish < end,
                    "invalid scalar debug write"
                );
                ensure!(
                    inv.files.entry(file).or_default().escapes.insert((start, end), (arg, finish)).is_none(),
                    "ambiguous scalar debug write"
                );
            }
            ["cow_materialization", method, arms] => {
                ensure!(
                    inv.vector.materializations.insert(method.to_string(), arms.to_string()).is_none(),
                    "duplicate Cow materialization"
                );
            }
            ["owner_trait", name @ ("core::fmt::Debug" | "core::fmt::Display" | "core::default::Default")] => {
                ensure!(inv.vector.traits.insert(name.to_string()), "ambiguous byte owner trait");
            }
            ["cow_op", role, site, targets] => {
                ensure!(
                    inv.vector.conversions.insert(role.to_string(), (at(src, site)?, targets.to_string())).is_none(),
                    "ambiguous Cow operation"
                );
            }
            ["trait", pos, tr, related, expanded, signature, targets] => {
                let related = related.parse::<bool>()?;
                if !related && !matches!(*tr, "core::cmp::PartialEq" | "core::cmp::PartialOrd") {
                    continue;
                }
                let (file, start) = at(src, pos)?;
                let file = inv.files.entry(file).or_default();
                if expanded.parse::<bool>()? {
                    file.macros.entry(start).or_default().push(Expansion {
                        tr: tr.to_string(),
                        related,
                        signature: signature.to_string(),
                        targets: targets.to_string(),
                    });
                } else {
                    if matches!(*tr, "core::convert::AsRef" | "core::convert::AsMut") && !signature.is_empty() {
                        ensure!(matches!(*signature, "[u8]" | "str"), "unsupported unsized byte referent");
                        file.referents.insert(start, signature.to_string());
                    }
                    ensure!(file.targets.insert(start, targets.to_string()).is_none(), "ambiguous byte trait");
                    if related {
                        file.impls.insert(start, tr.to_string());
                    }
                }
            }
            _ => {
                base.push_str(row);
                base.push('\n');
            }
        }
    }
    let evidence = super::read(src, &base, false)?;
    ensure!(
        inv.files.values().any(|f| f.impls.values().any(|tr| tr == "alloc::borrow::ToOwned")),
        "externally visible owner without a resolved ToOwned implementation"
    );
    inv.vector.check()?;
    if !inv.vector.loans.is_empty() {
        let owner = inv.vector.decl.0.clone();
        ensure!(owner != evidence.sites.decl.0, "vector reborrow in the view declaration module");
        inv.files.entry(owner).or_default();
    }
    Ok((evidence, inv))
}

#[derive(Default)]
struct Changes(Vec<(Range<usize>, String)>);
impl Changes {
    fn set(&mut self, s: &impl Spanned, text: impl Into<String>) {
        self.0.push((s.span().byte_range(), text.into()));
    }
    fn render(mut self, text: &str, range: Range<usize>) -> Result<String> {
        self.0.sort_by_key(|(r, _)| (r.start, r.end));
        let mut out = String::new();
        let mut cursor = range.start;
        for (span, insert) in self.0 {
            ensure!(cursor <= span.start && span.end <= range.end, "overlapping byte view edits at {span:?}");
            out.push_str(text.get(cursor..span.start).context("invalid byte view coordinates")?);
            // A path after a tight type annotation ("x:&T") needs
            // separation. Otherwise the colon becomes part of "::".
            if out.ends_with(':') && insert.starts_with("::") {
                out.push(' ');
            }
            out.push_str(&insert);
            cursor = span.end;
        }
        out.push_str(&text[cursor..range.end]);
        Ok(out)
    }
}
fn part<'a>(text: &'a str, item: &impl Spanned) -> &'a str {
    &text[item.span().byte_range()]
}
fn coords(item: &impl Spanned) -> (usize, usize) {
    let r = item.span().byte_range();
    (r.start, r.end)
}
fn tokens(text: &str) -> Result<String> {
    text.parse::<proc_macro2::TokenStream>()
        .map(|t| t.to_string())
        .map_err(|_| anyhow::anyhow!("invalid byte view syntax"))
}

struct Family<'a> {
    name: &'a str,
    field: String,
    owner: String,
    vector: &'a vector::Storage,
    access: &'a str,
    shared: &'a str,
    unique: &'a str,
}
impl Family<'_> {
    fn carrier(&self, mode: &str) -> String {
        carrier("crate::", mode, self.name)
    }
    fn view(&self, unique: bool, life: &str) -> String {
        format!("{}<{life}>", self.carrier(if unique { "Unique" } else { "Shared" }))
    }
}

// Keep the companion traits out of the provider's method search and
// out of downstream glob imports. A standard as_ref() call on &[u8]
// can otherwise see two applicable methods, including in a macro.
fn carrier(prefix: &str, mode: &str, name: &str) -> String {
    let module = match mode {
        "AsRef" | "AsMut" | "Borrow" | "BorrowMut" => "__bald_borrows::",
        _ => "",
    };
    format!("{prefix}{module}__Bald{mode}{name}")
}

#[derive(Default)]
struct Items<'a> {
    impls: BTreeMap<usize, &'a syn::ItemImpl>,
    macros: BTreeMap<usize, &'a syn::ItemMacro>,
    references: Vec<&'a syn::TypeReference>,
}
impl<'a> Visit<'a> for Items<'a> {
    fn visit_item_impl(&mut self, item: &'a syn::ItemImpl) {
        self.impls.insert(item.impl_token.span.byte_range().start, item);
        syn::visit::visit_item_impl(self, item);
    }
    fn visit_item_macro(&mut self, item: &'a syn::ItemMacro) {
        self.macros.insert(item.mac.path.span().byte_range().start, item);
    }
    fn visit_type_reference(&mut self, t: &'a syn::TypeReference) {
        self.references.push(t);
        syn::visit::visit_type_reference(self, t);
    }
}

fn rewrite(src: &Path, ev: &Evidence, inv: &Inventory) -> Result<Value> {
    let decl = &ev.sites.decl.0;
    let original = fs::read_to_string(decl)?;
    let mut translated = super::syntax::translate(&original, &ev.sites)?;
    let (module, name) = inv
        .path
        .split_once("::")
        .context("missing byte module")?
        .1
        .rsplit_once("::")
        .context("expected a file-backed byte module")?;
    ensure!(!module.contains("::") && decl == &src.join(format!("{module}.rs")), "unsupported byte module layout");
    let parsed = syn::parse_file(&original)?;
    let field = parsed
        .items
        .iter()
        .find_map(|i| match i {
            syn::Item::Struct(s) if s.ident == name => s.fields.iter().next()?.ident.as_ref().map(ToString::to_string),
            _ => None,
        })
        .context("missing slice field")?;
    let mut family = Family {
        name,
        field,
        owner: String::new(),
        vector: &inv.vector,
        access: &ev.sites.methods["access"].0,
        shared: &ev.sites.methods["shared"].0,
        unique: &ev.sites.methods["unique"].0,
    };
    // The declaration's original module remains the only producer of
    // values. Publish the carriers through the root like the source type.
    let mut support = format!(
        "\n#[doc(hidden)]\npub use crate::{module}::{{__BaldShared{name},__BaldUnique{name},__BaldOwned{name}}};\n"
    );
    let mut rules = BTreeSet::new();
    for (file, sites) in &inv.files {
        if let Some((&start, _)) = sites.impls.iter().find(|(_, tr)| *tr == "alloc::borrow::ToOwned") {
            let text = fs::read_to_string(file)?;
            let parsed = syn::parse_file(&text)?;
            let mut items = Items::default();
            items.visit_file(&parsed);
            let i = items.impls.get(&start).context("missing ToOwned impl")?;
            let [syn::ImplItem::Type(ty), syn::ImplItem::Fn(_)] = i.items.as_slice() else {
                bail!("unexpected ToOwned members")
            };
            ensure!(family.owner.is_empty() && ty.ident == "Owned", "ambiguous owned type");
            family.owner = part(&text, &ty.ty).to_owned();
        }
    }
    ensure!(!family.owner.is_empty() && family.owner == inv.vector.name, "missing owned byte type");
    if family.vector.cow {
        let new = &ev.sites.methods.get("borrow").context("missing generic byte constructor")?.0;
        family.vector.check_cow(&family, new)?;
        let (file, start) = &family.vector.conversions["copy"].0;
        ensure!(
            inv.files.get(file).is_some_and(|sites| sites.copies.contains_key(start)),
            "missing exact Cow slice copy"
        );
    }
    let keys = family.vector.queries(family.access, inv)?;
    let mut files = Vec::new();
    let mut comparisons = 0;
    let mut slice_copies = 0;
    let mut owner_comparisons = BTreeSet::new();
    for (file, sites) in &inv.files {
        if file == decl {
            ensure!(
                sites.copies.is_empty() && sites.escapes.is_empty(),
                "byte operation in the view declaration module"
            );
            continue;
        }
        let text = fs::read_to_string(file)?;
        let parsed = syn::parse_file(&text)?;
        let mut items = Items::default();
        items.visit_file(&parsed);
        let mut changes = Changes::default();
        if file == &inv.vector.decl.0 {
            inv.vector.loans.expose_layout(&mut changes);
        }
        let mut covered = Vec::new();
        let mut paths = sites.paths.clone();
        for (start, copy) in &sites.copies {
            let item = items.impls.get(start).context("missing byte owner copy")?;
            if !sites.impls.contains_key(start) {
                copy.apply(&family, &text, item, &mut changes)?;
            }
            slice_copies += 1;
        }
        for (start, targets) in &sites.targets {
            if !sites.impls.contains_key(start) {
                let i = items.impls.get(start).context("expected direct owner comparison")?;
                comparisons::direct(i, targets, &mut changes)?;
            }
        }
        for (start, tr) in &sites.impls {
            let i = items.impls.get(start).context("expected direct byte trait implementation")?;
            let range = i.span().byte_range();
            let new = traits::convert(&family, &text, i, tr, sites, &mut rules)?;
            changes.set(*i, new);
            covered.push(range);
        }
        let (count, owners, text_loan) =
            comparisons::apply(&family, &text, file, &items, sites, &mut changes, &mut covered)?;
        if text_loan {
            rules.insert("core::cmp::str".into());
        }
        comparisons += count;
        owner_comparisons.extend(owners);
        paths.retain(|(lo, _)| !covered.iter().any(|r| r.contains(lo)));
        for t in items.references {
            if paths.remove(&coords(&*t.elem)) {
                let life = t.lifetime.as_ref().map_or("'_", |l| part(&text, l));
                changes.set(t, family.view(t.mutability.is_some(), life));
            }
        }
        ensure!(paths.is_empty(), "unhandled nominal byte types in {}: {paths:?}", file.display());
        for (&(lo, hi), target) in &sites.arguments {
            if covered.iter().any(|r| r.contains(&lo)) {
                continue;
            }
            if matches!(target.as_str(), "core::fmt::Display::fmt" | "core::fmt::Debug::fmt") {
                changes.0.push((lo..hi, format!("&({})", &text[lo..hi])));
            }
        }
        for &(lo, hi) in &sites.cows {
            ensure!(tokens(&text[lo..hi])? == tokens("Cow::from")?, "indirect byte cow constructor");
            changes.0.push((lo..hi, format!("{}::from", family.carrier("Cow"))));
        }
        if changes.0.is_empty() {
            continue;
        }
        let new = changes.render(&text, 0..text.len())?;
        syn::parse_file(&new)?;
        fs::write(file, &new)?;
        files.push(json!({"file":file.strip_prefix(src)?,"input":digest_bytes(text.as_bytes()),"output":digest_bytes(new.as_bytes())}));
    }
    traits::support(&family, &rules, &mut translated, &mut support)?;
    let debug_scalars = escapes::emit(&mut support, inv.files.values().map(|f| f.escapes.len()).sum())?;
    if slice_copies != 0 {
        support.push_str("\nextern crate alloc as __bald_byte_alloc;\n");
    }
    fs::write(decl, &translated)?;
    let root = src.join("lib.rs");
    let mut text = fs::read_to_string(&root)?;
    text.push_str(&support);
    fs::write(&root, &text)?;
    let traits = inv.files.values().map(|file| file.impls.len()).sum::<usize>();
    let input = rules.contains("core::convert::AsRef<[u8]>").then(|| family.carrier("Shared"));
    Ok(json!({"files":files,"family":inv.path,"support":rules,"comparisons":comparisons,"direct_traits":traits,
        "shared_input":input,"owner_comparisons":owner_comparisons,"exact_slice_copies":slice_copies,
        "vector_owner":inv.vector.name, "owner_traits":inv.vector.traits, "cow":inv.vector.cow, "layouts":ev.sites.layouts,
        "vector_loans":inv.vector.loans,
        "cow_materialization":inv.vector.materializations,
        "debug_scalars":debug_scalars,
        "query_key":keys.query_key, "ordered_key":keys.ordered_key,"boxed_bytes":keys.boxed_bytes,
        "declaration":digest_bytes(translated.as_bytes()),"exports":digest_bytes(support.as_bytes())}))
}

pub(super) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, name: &str) -> Result<Value> {
    let observe = |test| r.byte_strings(id, p, src, test, name);
    let (ordinary, inv) = inventory(src, &observe(false)?)?;
    let (tests, test_inv) = inventory(src, &observe(true)?)?;
    ensure!(ordinary.sites == tests.sites, "public slice constructors vary under cfg(test)");
    ensure!(inv.path == test_inv.path && inv.vector == test_inv.vector, "byte owner varies under cfg(test)");
    ensure!(
        inv.files.iter().all(|(file, sites)| test_inv.files.contains_key(file)
            || sites.targets.is_empty()
                && sites.macros.is_empty()
                && sites.copies.is_empty()
                && sites.escapes.is_empty()),
        "byte trait impls vary under cfg(test)"
    );
    let mut merged = inv;
    for (file, other) in test_inv.files {
        let entry = merged.files.entry(file).or_default();
        ensure!(entry.copies == other.copies, "byte owner copies vary under cfg(test)");
        ensure!(entry.escapes == other.escapes, "scalar debug writes vary under cfg(test)");
        ensure!(
            entry.impls == other.impls && entry.macros == other.macros && entry.targets == other.targets,
            "byte trait impls vary under cfg(test)"
        );
        entry.paths.extend(other.paths);
        entry.cows.extend(other.cows);
        entry.indices.extend(other.indices);
        entry.arguments.extend(other.arguments);
    }
    let details = rewrite(src, &ordinary, &merged)?;
    let mut checks = Vec::new();
    for (test, prior) in [false, true].into_iter().zip([ordinary, tests]) {
        r.check_lints(id, p, src, test)?;
        let sites = vector::verify_copies(src, &merged, &observe(test)?)?;
        let after = super::read(src, &sites, true)?;
        let mut check = prior.verify(after)?;
        check["exact_slice_copies"] = details["exact_slice_copies"].clone();
        checks.push(check);
    }
    Ok(json!({"rule":"public byte slice carriers","classification":"experimental","details":details,"checks":checks,
        "verification":"Checked Rust library and test configurations, carrier layouts and constructor calls including both Global box transfers.",
        "limit":"Public signatures and trait implementations use explicit carriers. All consumers must be translated."}))
}
