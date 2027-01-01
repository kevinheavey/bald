//! Proofs for the two reborrows of a vector as its transparent owner.
//! The compiler resolves the owner and both ends of the loan. Storage
//! checks the *entire* method body before we attach a proof to it.
use super::Changes;
use anyhow::{Result, ensure};
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, fs, io::Write, path::Path};

const COMMON: &str = include_str!("reborrow/ByteOwner.antt");
const SHARED: &str = include_str!("reborrow/Shared.antt");
const UNIQUE: &str = include_str!("reborrow/Unique.antt");
const LICENSE: &str = include_str!("../../callbacks/LICENSE");
const LAYOUT: &str = "__bald_vector_wrapper_layout";

#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
struct Method {
    name: String,
    public: bool,
    start: usize,
}

#[derive(Default, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(super) struct Loans {
    pub(super) owner: String,
    methods: BTreeMap<String, Method>,
}

fn identifier(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

impl Loans {
    pub(super) fn is_empty(&self) -> bool {
        self.methods.is_empty()
    }

    pub(super) fn record(&mut self, role: &str, owner: &str, method: &syn::ImplItemFn) -> Result<()> {
        ensure!(
            self.owner.split("::").all(identifier) && self.owner.rsplit("::").next() == Some(owner),
            "invalid vector owner path"
        );
        let name = method.sig.ident.to_string();
        ensure!(identifier(&name), "invalid vector reborrow name");
        ensure!(
            !method.sig.inputs.iter().any(|arg| {
                matches!(arg, syn::FnArg::Typed(ty) if matches!(&*ty.pat, syn::Pat::Ident(p) if p.ident == LAYOUT))
            }),
            "reserved vector layout binding"
        );
        let site = Method {
            name,
            public: matches!(method.vis, syn::Visibility::Public(_)),
            start: method.block.brace_token.span.open().byte_range().end,
        };
        ensure!(self.methods.insert(role.into(), site).is_none(), "duplicate vector reborrow");
        Ok(())
    }

    pub(super) fn expose_layout(&self, changes: &mut Changes) {
        // Stock Rattle supplies HasLayout for MIR locals, but a raw cast
        // between pointers otherwise requires no layout for its target.
        // A declaration with no initializer exposes that fact without
        // constructing, touching or dropping a value. It adds no check
        // or call and leaves the original cast in place.
        for site in self.methods.values() {
            let at = site.start;
            changes.0.push((at..at, format!(" let {LAYOUT}: Self;")));
        }
    }

    fn render(&self, id: &str) -> Result<String> {
        let mut path = self.owner.split("::");
        ensure!(path.next() == Some(id) && self.owner.split("::").all(identifier), "wrong vector crate");
        let mut items: Vec<_> = path.collect();
        let Some(owner) = items.pop() else { anyhow::bail!("missing vector type") };
        let module = items.into_iter().map(|item| format!("{item}-")).collect::<String>();
        let mut result = COMMON.replace("@CRATE@", id);
        for (role, method) in &self.methods {
            ensure!(identifier(&method.name), "invalid vector method");
            let function = match role.as_str() {
                "shared" => SHARED,
                "mutable" => UNIQUE,
                _ => anyhow::bail!("unknown vector loan"),
            };
            let api = if method.public { "contracts" } else { "private" };
            let goal = format!("{module}impl-{owner}-{}", method.name);
            result.push('\n');
            result.push_str(
                &function.replace("@TYPE@", &format!("{module}{owner}")).replace("@GOAL@", &goal).replace("@API@", api),
            );
        }
        Ok(result)
    }

    pub(super) fn publish(&self, stage: &Path, id: &str) -> Result<()> {
        if self.is_empty() {
            return Ok(());
        }
        let text = self.render(id)?;
        let proofs = stage.join("proofs");
        fs::create_dir_all(&proofs)?;
        fs::File::create_new(proofs.join("ByteOwner.antt"))?.write_all(text.as_bytes())?;
        fs::File::create_new(stage.join("LICENSE.byte-owner"))?.write_all(LICENSE.as_bytes())?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{Changes, LAYOUT, Loans};
    use anyhow::Result;
    use std::fs;

    #[test]
    fn named_private_loan_and_public_loan_use_different_contracts() -> Result<()> {
        let mut loans = Loans { owner: "framing::record::Data".into(), ..Loans::default() };
        let source = "pub(crate) fn view(v: &Vec<u8>) -> &Data {unsafe { &*(v as *const Vec<u8> as *const Data) }}";
        loans.record("shared", "Data", &syn::parse_str(source)?)?;
        let mut changes = Changes::default();
        loans.expose_layout(&mut changes);
        let new = changes.render(source, 0..source.len())?;
        assert_eq!(new.replace(&format!(" let {LAYOUT}: Self;"), ""), source);
        let text = loans.render("framing")?;
        assert!(text.contains("goal_contract private.record-impl-Data-view-contract"));
        assert!(!text.contains("-edit-contract"));
        assert!(!text.contains('@'));
        assert!(loans.render("other").is_err());
        let edit = "pub fn change(v: &mut Vec<u8>) -> &mut Data {unsafe { &mut *(v as *mut Vec<u8> as *mut Data) }}";
        loans.record("mutable", "Data", &syn::parse_str(edit)?)?;
        let text = loans.render("framing")?;
        assert!(text.contains("goal_contract contracts.record-impl-Data-change-contract"));
        assert!(text.contains("goal_contract private.record-impl-Data-view-contract"));
        let output = tempfile::tempdir()?;
        loans.publish(output.path(), "framing")?;
        let module = output.path().join("proofs/ByteOwner.antt");
        assert_eq!(fs::read_to_string(&module)?, text);
        fs::write(&module, "user proof")?;
        assert!(loans.publish(output.path(), "framing").is_err());
        assert_eq!(fs::read_to_string(&module)?, "user proof");
        Ok(())
    }

    #[test]
    fn skip_absent_loans_and_reject_wrong_names_or_shadowing() -> Result<()> {
        let mut loans = Loans { owner: "wire::Buffer".into(), ..Loans::default() };
        let output = tempfile::tempdir()?;
        loans.publish(output.path(), "wire")?;
        assert!(!output.path().join("proofs").try_exists()?);
        let sig = syn::parse_str("fn view(v: &Vec<u8>) -> &Buffer {}")?;
        assert!(loans.record("shared", "Octets", &sig).is_err());
        let collision = syn::parse_str(&format!("fn view({LAYOUT}: &Vec<u8>) -> &Buffer {{}}"))?;
        assert!(loans.record("shared", "Buffer", &collision).is_err());
        loans.owner = "wire::not-a-module::Buffer".into();
        assert!(loans.record("shared", "Buffer", &sig).is_err());
        assert!(loans.is_empty());
        Ok(())
    }
}
