//! A standard slice Cow can store a vector-backed byte owner when
//! construction and extraction merely move the unique Vec field. Check
//! both directions as well as the original exclusive vector projection.
use super::{Family, part, tokens};
use anyhow::{Context, Result, bail, ensure};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::{FnArg, ImplItem, Item, Pat};

const SLICE_COPY: &str = "<crate::__bald_byte_alloc::boxed::Box<[u8]> as ::core::convert::From<&[u8]>>::from(";

pub(super) fn verify_copies(src: &Path, inv: &super::Inventory, rows: &str) -> Result<String> {
    let mut calls = BTreeSet::new();
    let mut rest = String::new();
    for row in rows.lines() {
        if let Some(site) = row.strip_prefix("checked_copy\t") {
            ensure!(calls.insert(super::at(src, site)?), "ambiguous byte copy dispatch");
        } else {
            rest.push_str(row);
            rest.push('\n');
        }
    }
    for (path, file) in &inv.files {
        if file.copies.is_empty() {
            continue;
        }
        let text = fs::read_to_string(path)?;
        let mut count = 0;
        for (offset, _) in text.match_indices(SLICE_COPY) {
            ensure!(calls.remove(&(path.clone(), offset)), "unverified boxed slice transfer in {}", path.display());
            count += 1;
        }
        ensure!(count == file.copies.len(), "unexpected number of boxed slice transfers");
    }
    Ok(rest)
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct SliceCopy {
    pub(super) call: std::ops::Range<usize>,
    pub(super) receiver: usize,
    pub(super) field: bool,
}

impl SliceCopy {
    // The Rust Copy specialization of <[u8]>::to_vec allocates len bytes.
    // Rattle's ToVec starts with Vec::new and grows to at least eight.
    // Both standard Box conversions allocate len at the copy and transfer
    // that allocation unchanged to Vec. Keep the original outer call.
    pub(super) fn apply(
        &self,
        family: &Family<'_>,
        text: &str,
        item: &syn::ItemImpl,
        changes: &mut super::Changes,
    ) -> Result<()> {
        use syn::spanned::Spanned;
        let [ImplItem::Fn(method)] = item.items.as_slice() else { bail!("unexpected byte copy members") };
        let [syn::Stmt::Expr(syn::Expr::Call(call), None)] = method.block.stmts.as_slice() else {
            bail!("non-delegating byte copy")
        };
        let Some(syn::Expr::MethodCall(copy)) = call.args.first() else { bail!("missing slice copy") };
        let receiver = copy.receiver.span().byte_range();
        ensure!(
            call.args.len() == 1
                && copy.method == "to_vec"
                && copy.args.is_empty()
                && copy.attrs.is_empty()
                && copy.turbofish.is_none()
                && copy.span().byte_range() == self.call
                && receiver == (self.call.start..self.receiver),
            "unexpected slice copy syntax"
        );
        if self.field {
            ensure!(
                matches!(&*copy.receiver, syn::Expr::Field(f) if matches!(&f.member,
                syn::Member::Named(id) if *id == family.field)),
                "copy of a different view field"
            );
        }
        let bytes = &text[receiver];
        changes.set(copy, format!("{SLICE_COPY}{bytes}).into_vec()"));
        Ok(())
    }
}

// The evidence for looking up a borrowed key in a hash table does
// not establish the order used for a search in a tree, or vice versa.
#[derive(Clone, Default, PartialEq, Eq, serde::Deserialize)]
pub(super) struct Queries {
    pub(super) query_key: Option<String>,
    pub(super) ordered_key: Option<String>,
    #[serde(default)]
    pub(super) boxed_bytes: bool,
    #[serde(default)]
    pub(super) owner_comparisons: BTreeSet<String>,
    #[serde(default)]
    pub(super) text_receiver: Option<(String, String)>,
}

impl Queries {
    pub(super) fn select_receiver(&mut self, edits: &[serde_json::Value]) -> Result<()> {
        for edit in edits.iter().filter(|v| v["rule"] == "borrowed text receiver") {
            let method = edit["method"].as_str().context("missing borrowed method")?;
            let extension = edit["extension"].as_str().context("missing borrowed extension")?;
            ensure!(
                self.text_receiver.replace((method.to_owned(), extension.to_owned())).is_none(),
                "multiple sealed text conversions"
            );
        }
        Ok(())
    }
}

#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct Storage {
    pub(super) name: String,
    pub(super) loans: super::reborrow::Loans,
    pub(super) field: String,
    pub(super) decl: (PathBuf, usize),
    pub(super) ops: BTreeMap<String, (String, (PathBuf, usize))>,
    pub(super) cow: bool,
    pub(super) materializations: BTreeMap<String, String>,
    pub(super) traits: BTreeSet<String>,
    pub(super) conversions: BTreeMap<String, ((PathBuf, usize), String)>,
}

impl Storage {
    pub(super) fn op(&self, mode: &str) -> &str {
        &self.ops[mode].0
    }

    pub(super) fn check(&mut self) -> Result<()> {
        let (file, offset) = &self.decl;
        let name = &self.name;
        let field = &self.field;
        if self.cow {
            ensure!(
                self.materializations.len() == 4
                    && self.materializations.get("clone").map(String::as_str)
                        == Some("Borrowed:copy,Owned:borrow.to_owned")
                    && self.materializations.get("clone_from").map(String::as_str)
                        == Some("Owned+Owned:borrow.clone_into,other:replace(clone),default:replace(clone)")
                    && self.materializations.get("to_mut").map(String::as_str)
                        == Some("Borrowed:replace(to_owned),Owned:mut")
                    && self.materializations.get("into_owned").map(String::as_str)
                        == Some("Borrowed:to_owned,Owned:move"),
                "unverified Cow materialization"
            );
        } else {
            ensure!(self.materializations.is_empty(), "unexpected Cow materialization");
        }
        ensure!(
            self.ops.keys().all(|k| matches!(k.as_str(), "wrap" | "unwrap" | "mutable" | "shared" | "view" | "bytes")),
            "unknown byte vector operation"
        );
        let text = fs::read_to_string(file)?;
        let parsed = syn::parse_file(&text)?;
        ensure!(
            parsed
                .items
                .iter()
                .any(|i| matches!(i,Item::Struct(s) if s.ident==name && s.ident.span().byte_range().start==*offset)),
            "missing vector-backed byte owner"
        );
        for role in ["wrap", "unwrap", "mutable", "shared"] {
            // Only the Cow carrier projects a loan of the Vec field
            // back into a loan of the owner. Check any such method if
            // present, and require both whenever Cow is used.
            if matches!(role, "mutable" | "shared") && !self.cow && !self.ops.contains_key(role) {
                continue;
            }
            let (ident, (path, start)) = self.ops.get(role).context("missing byte vector conversion")?;
            ensure!(path == file, "nonlocal byte vector projection");
            let member = parsed
                .items
                .iter()
                .find_map(|i| {
                    let Item::Impl(i) = i else { return None };
                    i.items.iter().find_map(|m| {
                        let ImplItem::Fn(m) = m else { return None };
                        (m.sig.ident == ident && m.sig.ident.span().byte_range().start == *start).then_some(m)
                    })
                })
                .context("missing direct byte vector method")?;
            let sig = &member.sig;
            ensure!(
                sig.generics.params.is_empty() && sig.unsafety.is_none() && sig.abi.is_none() && sig.inputs.len() == 1,
                "unsupported byte vector signature"
            );
            let body = match (role, &sig.inputs[0]) {
                ("unwrap", FnArg::Receiver(_)) => format!("{{self.{field}}}"),
                (_, FnArg::Typed(a))
                    if let Pat::Ident(p) = &*a.pat
                        && p.subpat.is_none()
                        && p.by_ref.is_none() =>
                {
                    let arg = &p.ident;
                    if role == "wrap" {
                        if arg == field {
                            format!("{{{name} {{ {field} }} }}")
                        } else {
                            format!("{{{name} {{ {field}: {arg} }} }}")
                        }
                    } else if role == "shared" {
                        format!("{{unsafe {{ &*({arg} as *const Vec<u8> as *const {name}) }} }}")
                    } else {
                        format!("{{unsafe {{ &mut *({arg} as *mut Vec<u8> as *mut {name}) }} }}")
                    }
                }
                _ => bail!("invalid byte vector receiver"),
            };
            ensure!(tokens(part(&text, &member.block))? == tokens(&body)?, "nontrivial byte vector {role}");
            if matches!(role, "mutable" | "shared") {
                self.loans.record(role, name, member)?;
            }
        }
        Ok(())
    }

    // A collection can use its existing Borrow<[u8]> only when both
    // Borrow impls expose the complete vector and the original unsized
    // key delegates the relevant operations to those bytes.
    pub(super) fn queries(&self, access: &str, inv: &super::Inventory) -> Result<Queries> {
        let mut keys = Queries::default();
        let Some(((file, start), target)) = self.conversions.get("key") else { return Ok(keys) };
        let Some((bytes, (path, offset))) = self.ops.get("bytes") else { return Ok(keys) };
        if !self.cow {
            return Ok(keys);
        }
        let Some(key) = target.strip_suffix(&format!("::{bytes}")) else { return Ok(keys) };
        if !key.ends_with(&format!("::{}", self.name)) {
            return Ok(keys);
        }
        let text = fs::read_to_string(path)?;
        let parsed = syn::parse_file(&text)?;
        let mut items = super::Items::default();
        syn::visit::Visit::visit_file(&mut items, &parsed);
        let method = items
            .impls
            .values()
            .flat_map(|i| i.items.iter())
            .find_map(|m| {
                let ImplItem::Fn(m) = m else { return None };
                (m.sig.ident.span().byte_range().start == *offset).then_some(m)
            })
            .context("missing byte vector accessor")?;
        if tokens(part(&text, &method.block))? != tokens(&format!("{{ &self.{} }}", self.field))? {
            return Ok(keys);
        }
        let mut borrow = false;
        let mut hash = false;
        let mut equal = false;
        let mut partial = false;
        let mut total = false;
        let accessor = format!("{}::{}", inv.path, access);
        for (path, sites) in &inv.files {
            let text = fs::read_to_string(path)?;
            let parsed = syn::parse_file(&text)?;
            let mut items = super::Items::default();
            syn::visit::Visit::visit_file(&mut items, &parsed);
            for (pos, item) in items.impls {
                let [ImplItem::Fn(m)] = item.items.as_slice() else { continue };
                let body = tokens(part(&text, &m.block))?;
                if path == file && pos == *start {
                    borrow = body == tokens(&format!("{{self.{bytes}()}}"))?;
                }
                if !sites.paths.contains(&super::coords(&*item.self_ty)) {
                    continue;
                }
                let Some(targets) = sites.targets.get(&pos) else { continue };
                let Some((_, trait_path, _)) = &item.trait_ else { continue };
                let args = &trait_path.segments.last().unwrap().arguments;
                let same_type = args.is_none()
                    || matches!(args, syn::PathArguments::AngleBracketed(a) if a.args.len() == 1
                        && matches!(&a.args[0], syn::GenericArgument::Type(t) if sites.paths.contains(&super::coords(t))));
                match sites.impls[&pos].as_str() {
                    // Box<View> borrows the original view directly. The
                    // projected box gets its Borrow<[u8]> from the view,
                    // independently of the vector-backed owner.
                    "core::borrow::Borrow" if !args.is_none() && tokens(part(&text, args))? == tokens("<[u8]>")? => {
                        keys.boxed_bytes = *targets == accessor && body == tokens(&format!("{{self.{}()}}", access))?;
                    }
                    "core::hash::Hash" => {
                        hash = targets == &format!("core::hash::Hash::hash,{accessor}")
                            && body == tokens(&format!("{{self.{}().hash(state);}}", access))?;
                    }
                    "core::cmp::PartialEq" if same_type && targets == &format!("{accessor},{accessor}") => {
                        equal = body == tokens(&format!("{{self.{0}()==other.{0}()}}", access))?;
                    }
                    "core::cmp::PartialOrd"
                        if same_type
                            && targets
                                == &format!("core::cmp::PartialOrd::partial_cmp<[u8]>,{accessor},{accessor}") =>
                    {
                        partial =
                            body == tokens(&format!("{{PartialOrd::partial_cmp(self.{0}(),other.{0}())}}", access))?;
                    }
                    "core::cmp::Ord" => {
                        total = targets == "core::option::Option::unwrap,core::cmp::PartialOrd::partial_cmp"
                            && body == tokens("{self.partial_cmp(other).unwrap()}")?;
                    }
                    _ => {}
                }
            }
        }
        keys.query_key = (borrow && hash && equal).then(|| key.to_owned());
        keys.ordered_key = (borrow && partial && total).then(|| key.to_owned());
        Ok(keys)
    }

    pub(super) fn check_cow(&self, f: &Family<'_>, new: &str) -> Result<()> {
        // Follow the entire ToOwned -> From<&View> -> From<Vec<u8>> ->
        // vector constructor path. The last constructor was checked by
        // check(). Check the reverse borrow used by Cow::deref as well.
        let (name, (path, offset)) = self.ops.get("view").context("missing Cow view projection")?;
        let text = fs::read_to_string(path)?;
        let parsed = syn::parse_file(&text)?;
        let projection = parsed
            .items
            .iter()
            .find_map(|i| {
                let Item::Impl(i) = i else { return None };
                i.items.iter().find_map(|m| {
                    let ImplItem::Fn(m) = m else { return None };
                    (m.sig.ident == name && m.sig.ident.span().byte_range().start == *offset).then_some(m)
                })
            })
            .context("missing direct Cow view projection")?;
        ensure!(
            tokens(part(&text, &projection.block))? == tokens(&format!("{{{}::{new}(&self.{})}}", f.name, self.field))?,
            "nontrivial Cow view projection"
        );
        let owner = &self.name;
        let wrap = self.op("wrap");
        for role in ["copy", "from_vec", "borrow"] {
            let ((file, start), targets) = self.conversions.get(role).context("missing Cow conversion")?;
            let text = fs::read_to_string(file)?;
            let parsed = syn::parse_file(&text)?;
            let mut items = super::Items::default();
            syn::visit::Visit::visit_file(&mut items, &parsed);
            let imp = items.impls.get(start).context("missing direct Cow conversion")?;
            let [ImplItem::Fn(m)] = imp.items.as_slice() else { bail!("unexpected Cow conversion members") };
            let expected = if role == "borrow" {
                ensure!(targets.ends_with(&format!("::{owner}::{name}")), "unexpected Cow borrow target");
                format!("{{ self.{name}() }}")
            } else {
                let Some(FnArg::Typed(arg)) = m.sig.inputs.first() else { bail!("invalid Cow conversion") };
                let Pat::Ident(arg) = &*arg.pat else { bail!("indirect Cow conversion") };
                let value = &arg.ident;
                if role == "from_vec" {
                    ensure!(targets.ends_with(&format!("::{owner}::{wrap}")), "unexpected Cow vector constructor");
                    format!("{{ {owner}::{wrap}({value}) }}")
                } else {
                    ensure!(
                        targets.starts_with("core::convert::From::from,alloc::slice::")
                            && targets.ends_with("::to_vec"),
                        "unexpected Cow copy target"
                    );
                    format!("{{ {owner}::from({value}.{}.to_vec()) }}", f.field)
                }
            };
            ensure!(tokens(part(&text, &m.block))? == tokens(&expected)?, "nontrivial Cow {role} conversion");
        }
        Ok(())
    }
}
