//! Supply the missing mutable Vec view for closed generic bounds.
//! Keep the original algorithms, signatures of exported items, and
//! direct calls on concrete vectors. No allocation or representation
//! changes are needed.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

#[cfg(test)]
mod tests;

const QUALIFIED: &str = "crate::__rt_vec_mut::AsMut";
const HELPER: &str = r#"
mod __rt_vec_mut {
    extern crate alloc;
    use self::alloc::vec::Vec;

    pub(crate) trait AsMut<T> {
        fn as_mut(&mut self) -> &mut T;
    }
    impl<T> AsMut<Vec<T>> for Vec<T> {
        #[inline]
        fn as_mut(&mut self) -> &mut Vec<T> { self }
    }
    impl<T, V: AsMut<T>> AsMut<T> for &mut V {
        #[inline]
        fn as_mut(&mut self) -> &mut T { AsMut::as_mut(*self) }
    }
}
"#;

type Sites = BTreeMap<PathBuf, BTreeMap<usize, (String, usize)>>;
struct Evidence {
    bounds: Sites,
    calls: Vec<String>,
    instantiations: Vec<String>,
    conversions: usize,
}

fn read(src: &Path, rows: &str, after: bool) -> Result<Evidence> {
    let mut bounds = Sites::new();
    let mut calls = vec![];
    let mut instantiations = vec![];
    let mut conversions = 0;
    let mut helpers = 0;
    let mut implementations = vec![];
    let mut complete = false;
    for row in rows.lines() {
        ensure!(!complete, "repeated vector bound evidence");
        let fields = row.split('\t').collect::<Vec<_>>();
        match fields.as_slice() {
            ["bound", stage, position, owner, index] => {
                ensure!(stage.parse::<bool>()? == after, "unexpected vector trait");
                let (path, offset) = at(src, position)?;
                let id = (owner.to_string(), index.parse()?);
                ensure!(bounds.entry(path).or_default().insert(offset, id).is_none(), "overlapping vector bounds");
            }
            ["call", _, _, _] => calls.push(row.into()),
            ["instantiation", _, _, _] => instantiations.push(row.into()),
            ["vector_call", stage, owner, index, ty] => {
                ensure!(stage.parse::<bool>()? == after, "unaccounted standard vector conversion");
                calls.push(format!("vector\t{owner}\t{index}\t{ty}"));
                conversions += 1;
            }
            ["helper"] => helpers += 1,
            ["implementation", path] => implementations.push(*path),
            ["complete"] => complete = true,
            ["unsupported", reason, loc] => bail!("mutable vector conversion needs review at {loc}: {reason}"),
            _ => bail!("invalid vector bound evidence"),
        }
    }
    ensure!(complete && !bounds.is_empty(), "missing mutable vector bounds");
    ensure!(
        if after {
            helpers == 2 && implementations == ["::__rt_vec_mut::{impl#0}", "::__rt_vec_mut::{impl#1}"]
        } else {
            helpers == 0 && implementations.is_empty()
        },
        "unexpected mutable vector implementation"
    );
    Ok(Evidence { bounds, calls, conversions, instantiations })
}

impl Evidence {
    fn compare(&self, new: &Self) -> Result<Value> {
        ensure!(self.calls == new.calls, "mutable vector rewrite changed a call target or receiver");
        ensure!(self.instantiations == new.instantiations, "mutable vector rewrite changed concrete arguments");
        ensure!(self.bounds.len() == new.bounds.len(), "changed vector bound sources");
        for (path, old) in &self.bounds {
            let found = new.bounds.get(path).context("lost vector bounds")?;
            ensure!(old.len() == found.len(), "changed vector bound count");
            for (i, (offset, identity)) in old.iter().enumerate() {
                let expected = offset + i * (QUALIFIED.len() - "AsMut".len());
                ensure!(found.get(&expected) == Some(identity), "rebound private vector parameter");
            }
        }
        Ok(json!({"calls":self.calls.len(),"conversions":self.conversions,
            "sha256":digest_bytes(self.calls.join("\n").as_bytes()),
            "concrete":self.instantiations.len(),"concrete_sha256":digest_bytes(self.instantiations.join("\n").as_bytes())}))
    }
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<Value> {
    ensure!(p.edition != "2015", "private vector bounds require Rust 2018 paths");
    let inspect = |test, after| read(src, &r.vec_mut(id, p, src, test)?, after);
    let before = [inspect(false, false)?, inspect(true, false)?];
    ensure!(before[0].bounds == before[1].bounds, "mutable vector bounds differ under cfg(test)");
    ensure!(before[0].conversions > 0, "no direct parameter conversion for mutable vector bounds");
    ensure!(!before[0].instantiations.is_empty(), "no concrete vector use for mutable vector bounds");
    let tracking = [r.forward(id, p, src, false)?, r.forward(id, p, src, true)?];
    let mut sites = Vec::new();
    for (path, positions) in &before[0].bounds {
        let mut text = fs::read_to_string(path)?;
        for (&start, (owner, index)) in positions.iter().rev() {
            let span = start..start + "AsMut".len();
            ensure!(text.get(span.clone()) == Some("AsMut"), "expected a direct AsMut bound");
            text.replace_range(span, QUALIFIED);
            sites.push(json!({"file":path.strip_prefix(src)?,"byte":start,"owner":owner,"parameter":index}));
        }
        fs::write(path, text)?;
    }
    let root = src.join("lib.rs");
    let mut text = fs::read_to_string(&root)?;
    text.push_str(HELPER);
    fs::write(&root, text)?;
    let mut changes = Vec::new();
    let mut checked = Vec::new();
    for (test, original) in [false, true].into_iter().zip(&before) {
        r.check_lints(id, p, src, test)?;
        changes.push(original.compare(&inspect(test, true)?)?);
        checked.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &tracking[0], Some(&tracking[1]), &checked)?;
    Ok(json!({"rule":"private mutable vector bounds","classification":"experimental","sites":sites,
        "library":changes[0],"test":changes[1],"tracked_references":tracked,
        "helper_sha256":digest_bytes(HELPER.as_bytes()),
        "verification":"Rust resolved the same call targets, result types, private parameters and concrete vector arguments in both builds. Type hashes erase regions.",
        "limit":"Only owned standard vectors and mutable reborrows. Public or custom implementations need independent support."}))
}
