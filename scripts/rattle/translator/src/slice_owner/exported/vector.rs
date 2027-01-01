//! A standard slice Cow can store a vector-backed byte owner when
//! construction and extraction merely move the unique Vec field. Check
//! both directions as well as the original exclusive vector projection.
use super::{Family, part, tokens};
use anyhow::{Context, Result, bail, ensure};
use std::{collections::BTreeMap, fs, path::PathBuf};
use syn::{FnArg, ImplItem, Item, Pat};

#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct Storage {
    pub(super) name: String,
    pub(super) field: String,
    pub(super) decl: (PathBuf, usize),
    pub(super) ops: BTreeMap<String, (String, (PathBuf, usize))>,
    pub(super) cow: bool,
    pub(super) conversions: BTreeMap<String, ((PathBuf, usize), String)>,
}

impl Storage {
    pub(super) fn op(&self, mode: &str) -> &str {
        &self.ops[mode].0
    }

    pub(super) fn check(&self) -> Result<()> {
        let (file, offset) = &self.decl;
        let name = &self.name;
        let field = &self.field;
        ensure!(self.ops.len() == 3 + usize::from(self.ops.contains_key("view")), "incomplete byte vector operations");
        let text = fs::read_to_string(file)?;
        let parsed = syn::parse_file(&text)?;
        ensure!(
            parsed
                .items
                .iter()
                .any(|i| matches!(i,Item::Struct(s) if s.ident==name && s.ident.span().byte_range().start==*offset)),
            "missing vector-backed byte owner"
        );
        for role in ["wrap", "unwrap", "mutable"] {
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
                    } else {
                        format!("{{unsafe {{ &mut *({arg} as *mut Vec<u8> as *mut {name}) }} }}")
                    }
                }
                _ => bail!("invalid byte vector receiver"),
            };
            ensure!(tokens(part(&text, &member.block))? == tokens(&body)?, "nontrivial byte vector {role}");
        }
        Ok(())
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
