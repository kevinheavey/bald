//! Some published packages disable a function with a default feature but
//! leave an unconditional call in a unit test. Keep the selected failure
//! visible and identical. Independently compile every test in the package's
//! own locked graph with that feature, both before and after translation.
//! This never supplies a new dependency or feature to a generated library.
use super::{Edges, Graph, Inputs, Package, TARGET, array, capture_graph, ident};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs, ops::Range, path::Path};
use syn::{Item, Meta, spanned::Spanned};

#[cfg(test)]
mod tests;

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Gate {
    pub(super) provider: String,
    pub(super) feature: String,
    diagnostic: Value,
}

pub(crate) fn eligible(p: &Package) -> bool {
    p.registry_dependency()
        && !p.test
        && p.dev_names.is_empty()
        && p.test_deps.is_empty()
        && p.deps.len() == 1
        && p.procedures.is_empty()
        && p.cargo_source.is_none()
        && p.script.as_ref().is_none_or(|s| s.report() == json!({"cfgs":[],"env_keys":[]}))
}

fn site(span: &Value, file: &Path) -> Option<Range<usize>> {
    if span["file_name"] != json!(file) || span["expansion"] != Value::Null || span["line_start"] != span["line_end"] {
        return None;
    }
    let offset = |k: &str| usize::try_from(span[k].as_u64()?).ok();
    Some(offset("byte_start")?..offset("byte_end")?)
}

fn evidence(src: &Path, errors: &[Value]) -> Option<(String, Value)> {
    let [e] = errors else { return None };
    let [primary] = e["spans"].as_array()?.as_slice() else { return None };
    let [note] = e["children"].as_array()?.as_slice() else { return None };
    let [cfg, decl] = note["spans"].as_array()?.as_slice() else { return None };
    if e["code"]["code"] != "E0425"
        || !e["message"].as_str()?.starts_with("cannot find function `")
        || note["message"] != "found an item that was configured out"
        || primary["is_primary"] != true
        || cfg["is_primary"] != false
        || decl["is_primary"] != true
    {
        return None;
    }
    let feature = cfg["label"].as_str()?.strip_prefix("the item is gated behind the `")?.strip_suffix("` feature")?;
    if feature.is_empty() || !feature.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-')) {
        return None;
    }
    let lib = src.join("lib.rs");
    let gate = site(cfg, &lib)?;
    let definition = site(decl, &lib)?;
    let source = fs::read_to_string(&lib).ok()?;
    let file = syn::parse_file(&source).ok()?;
    let function = file.items.iter().find_map(|i| match i {
        Item::Fn(f) if f.sig.ident.span().byte_range() == definition => Some(f),
        _ => None,
    })?;
    // A cfg! expression, macro expansion, negation, disjunction or a
    // same-named function from another module cannot grant a retry.
    if !function.attrs.iter().any(|a|a.path().is_ident("cfg")
        && matches!(a.parse_args::<Meta>(),Ok(Meta::NameValue(ref nv)) if nv.path.is_ident("feature")
            && nv.span().byte_range()==gate && matches!(&nv.value,syn::Expr::Lit(l) if matches!(&l.lit,syn::Lit::Str(v) if v.value()==feature)))) {
        return None
    }
    let path = Path::new(primary["file_name"].as_str()?);
    let name = path.strip_prefix(src).ok()?;
    let call = site(primary, path)?;
    if !file.items.iter().any(|i|matches!(i,Item::Mod(m) if m.content.is_none()
        && matches!(m.vis,syn::Visibility::Inherited)
        && name==Path::new(&format!("{}.rs",m.ident))
        && matches!(m.attrs.as_slice(),[a] if a.path().is_ident("cfg")&&a.parse_args::<syn::Ident>().is_ok_and(|v|v=="test")))) {
        return None
    }
    let tests = fs::read_to_string(path).ok()?;
    if tests.get(call.clone())? != source.get(definition)? {
        return None;
    }
    let item = syn::parse_file(&tests).ok()?.items.iter().find_map(|i| match i {
        Item::Fn(f)
            if f.attrs.iter().any(|a| matches!(&a.meta,Meta::Path(p)if p.is_ident("test")))
                && f.block.span().byte_range().contains(&call.start)
                && f.block.span().byte_range().contains(&call.end) =>
        {
            Some(f.sig.ident.to_string())
        }
        _ => None,
    })?;
    let normalized = |s: &Value| {
        json!({"line":s["line_start"],"column":s["column_start"],"end":s["column_end"],
        "text":s["text"],"label":s["label"]})
    };
    Some((
        feature.to_owned(),
        json!({"code":"E0425","message":e["message"],"file":name,"test":item,
        "call":normalized(primary),"gate":normalized(cfg),"definition":normalized(decl)}),
    ))
}

impl Gate {
    pub(crate) fn recheck(&self, src: &Path, errors: &[Value]) -> Result<()> {
        ensure!(
            evidence(src, errors).is_some_and(|(feature, diag)| feature == self.feature && diag == self.diagnostic),
            "selected upstream test failure changed after translation"
        );
        Ok(())
    }
    pub(super) fn edges<'g>(
        &self,
        id: &str,
        p: &Package,
        local_id: &str,
        package: &Value,
        graph: &'g Value,
        selected: &Graph,
    ) -> Result<Edges<'g>> {
        let supplier = &selected[&self.provider];
        let feature = &self.feature;
        let dependency = supplier.cargo_env.get("CARGO_PKG_NAME").context("missing provider name")?;
        ensure!(
            array(&package["features"]["default"])?.iter().any(|f| f == feature)
                && package["features"][feature] == json!([format!("{dependency}/{feature}")]),
            "test feature must be a default that only forwards to the existing dependency"
        );
        let mut features = supplier.features.clone();
        ensure!(!features.contains(feature), "feature already selected on provider");
        features.push(feature.clone());
        features.sort();
        let units = array(&graph["units"])?;
        ensure!(graph["version"] == 1, "unknown Cargo test graph");
        // Cargo may emit identical check units for the library and its
        // harness. The actual check must emit one test artifact below.
        let mut owner = None;
        for index in array(&graph["roots"])? {
            let i = usize::try_from(index.as_u64().context("invalid test root")?)?;
            let unit = units.get(i).context("missing test root")?;
            ensure!(
                unit["pkg_id"] == local_id
                    && unit["mode"] == "check"
                    && unit["platform"] == TARGET
                    && unit["target"]["name"] == id
                    && unit["target"]["kind"] == json!(["lib"])
                    && unit["features"] == json!(p.features)
                    && unit["target"]["src_path"] == json!(p.src.join("lib.rs"))
                    && owner.replace(unit).is_none_or(|old| old == unit),
                "unexpected supplemental test target"
            );
        }
        let mut provider = None;
        for edge in array(&owner.context("missing supplemental test root")?["dependencies"])? {
            let i = usize::try_from(edge["index"].as_u64().context("missing supplemental edge")?)?;
            let unit = units.get(i).context("missing supplemental dependency")?;
            if unit["mode"] == "run-custom-build" && unit["pkg_id"] == local_id && p.script.is_some() {
                continue;
            }
            let key = ident(&self.provider);
            ensure!(
                edge["extern_crate_name"] == key
                    && unit["mode"] == "check"
                    && unit["platform"] == TARGET
                    && unit["target"]["name"] == key
                    && unit["target"]["kind"] == json!(["lib"])
                    && unit["pkg_id"] == supplier.package_id
                    && unit["target"]["src_path"] == json!(supplier.src.join("lib.rs"))
                    && unit["features"] == json!(features)
                    && provider.replace(unit).is_none(),
                "unexpected supplemental test dependency"
            );
        }
        ensure!(provider.is_some(), "missing supplemental test provider");
        Ok(Edges { roots: BTreeMap::new(), provider })
    }
}

pub(crate) fn capture(
    id: &str,
    p: &Package,
    selected: &Graph,
    build: &Path,
    sysroot: &Path,
    errors: &[Value],
) -> Result<Option<Inputs>> {
    let Some((feature, diagnostic)) = evidence(&p.src, errors) else { return Ok(None) };
    if !eligible(p) || p.features.contains(&feature) {
        return Ok(None);
    }
    let provider = p.deps.first().unwrap().clone();
    let supplier = &selected[&provider];
    if !supplier.registry_dependency() || supplier.cargo_source.is_some() || !supplier.deps.is_empty() {
        return Ok(None);
    }
    let mut alternate = p.clone();
    alternate.features.push(feature.clone());
    alternate.features.sort();
    let gate = Gate { provider, feature, diagnostic };
    let Some(mut inputs) = capture_graph(id, &alternate, selected, build, sysroot, Some(&gate.provider), Some(&gate))?
    else {
        return Ok(None);
    };
    inputs.evidence["features"] = json!(p.features);
    inputs.evidence["supplemental_feature"] = json!({"feature":gate.feature,"test_features":alternate.features,
        "selected_test_status":"blocked","diagnostic":gate.diagnostic,
        "scope":"Separate locked upstream test metadata only. The selected release features and native archive stay unchanged."});
    inputs.gate = Some(gate);
    inputs.verify(p)?;
    Ok(Some(inputs))
}
