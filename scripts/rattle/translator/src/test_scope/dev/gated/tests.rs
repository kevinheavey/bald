use super::*;
use std::process::Command;

const ROOT: &str = r#"#[cfg(test)]
mod sample;
#[cfg(feature = "convert")]
pub fn convert(value: u8) -> u16 { value.into() }
"#;
const TEST: &str = "#[test]\nfn from_sample() { assert_eq!(super::convert(11),11); }\n";

fn diagnostics(root: &Path, source: &str, test: &str) -> Result<Vec<Value>> {
    fs::write(root.join("lib.rs"), source)?;
    fs::write(root.join("sample.rs"), test)?;
    let out = Command::new("rustc")
        .args(["--test", "--edition=2024", "--emit=metadata", "--error-format=json"])
        .arg(root.join("lib.rs"))
        .arg("-o")
        .arg(root.join("checked.rmeta"))
        .output()?;
    assert_eq!(out.status.code(), Some(1));
    Ok(std::str::from_utf8(&out.stderr)?
        .lines()
        .map(serde_json::from_str)
        .collect::<serde_json::Result<Vec<Value>>>()?
        .into_iter()
        .filter(|d| d["code"]["code"].is_string() && d["level"] == "error")
        .collect())
}

#[test]
fn only_original_test_code_and_a_direct_feature_gate() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let path = tmp.path();
    let errors = diagnostics(path, ROOT, TEST)?;
    let (feature, diagnostic) = evidence(path, &errors).context("missing original test diagnostic")?;
    let gate = Gate { provider: "dep".into(), feature, diagnostic };
    assert_eq!(gate.feature, "convert");
    gate.recheck(path, &errors)?;
    assert!(gate.recheck(path, &[]).is_err());
    let mut changed = errors.clone();
    changed[0]["spans"][0]["column_start"] = json!(900);
    assert!(gate.recheck(path, &changed).is_err());
    let changed = diagnostics(path, ROOT, &TEST.replace("11", "9"))?;
    assert!(gate.recheck(path, &changed).is_err());
    for (lib, test) in [
        (ROOT.replace("#[cfg(test)]", ""), TEST.into()),
        (ROOT.replace("feature = \"convert\"", "any(feature = \"convert\",feature = \"copy\")"), TEST.into()),
        (ROOT.to_owned(), TEST.replace("#[test]", "")),
        (ROOT.to_owned(), format!("{TEST}fn invalid(){{ super::missing(); }}")),
    ] {
        let errors = diagnostics(path, &lib, &test)?;
        assert!(evidence(path, &errors).is_none());
    }
    Ok(())
}

#[test]
fn check_only_the_exact_direct_dependency_graph() -> Result<()> {
    let mut selected = Graph::new();
    let supplier = Package {
        src: "/src/dep".into(),
        features: vec!["io".into()],
        package_id: "registry+test#dep@2.0.0".into(),
        cargo_env: BTreeMap::from([("CARGO_PKG_NAME".into(), "dep".into())]),
        ..Default::default()
    };
    let p = Package {
        external: true,
        src: "/src/application".into(),
        deps: ["dep".into()].into(),
        features: vec!["convert".into(), "io".into()],
        package_id: "registry+test#application@1.0.0".into(),
        ..Default::default()
    };
    assert!(eligible(&p));
    assert!(!eligible(&Package { test: true, ..p.clone() }));
    assert!(!eligible(&Package { external: false, ..p.clone() }));
    let gate = Gate { provider: "dep".into(), feature: "convert".into(), diagnostic: Value::Null };
    let package = json!({"features":{"default":["convert"],"convert":["dep/convert"]}});
    let units = json!({"version":1,"roots":[0],"units":[
        {"target":{"kind":["lib"],"name":"application","src_path":"/src/application/lib.rs"},"features":p.features,
         "pkg_id":"local","platform":TARGET,"mode":"check","dependencies":[{"index":1,"extern_crate_name":"dep"}]},
        {"target":{"kind":["lib"],"name":"dep","src_path":"/src/dep/lib.rs"},"features":p.features,
         "pkg_id":supplier.package_id,"platform":TARGET,"mode":"check","dependencies":[]}]});
    selected.insert("dep".into(), supplier);
    let valid = |g: &Value, pkg: &Value| gate.edges("application", &p, "local", pkg, g, &selected).is_ok();
    assert!(valid(&units, &package));
    for (index, field, value) in [
        (0, "features", json!(["io"])),
        (1, "features", json!(["io"])),
        (1, "features", json!(["convert", "io", "more"])),
        (1, "pkg_id", json!("registry+test#dep@3.0.0")),
        (0, "dependencies", json!([])),
        (1, "mode", json!("build")),
        (0, "dependencies", json!([{"index":1,"extern_crate_name":"no"}])),
    ] {
        let mut changed = units.clone();
        changed["units"][index][field] = value;
        assert!(!valid(&changed, &package));
    }
    for features in [
        json!({"default":[],"convert":["dep/convert"]}),
        json!({"default":["convert"],"convert":["dep/convert","dep/more"]}),
    ] {
        assert!(!valid(&units, &json!({"features":features})));
    }
    Ok(())
}
