//! A test helper that imports a regular dependency can itself include
//! generated source. Only accept the same target script inputs as in
//! the selected Cargo graph. Never infer a build script's effects.
use super::*;

pub(super) struct Inputs {
    script: PathBuf,
    source: String,
    outputs: Value,
}

impl Inputs {
    pub(super) fn matches(&self, package: &Package) -> bool {
        digest(&self.script).is_ok_and(|hash| hash == self.source)
            && crate::script::build_inputs(package).is_ok_and(|inputs| inputs == self.outputs)
    }

    pub(super) fn evidence(&self) -> Value {
        json!({"script_sha256":self.source,"inputs":self.outputs})
    }
}

pub(super) fn attach(builder: &Builder<'_>, helper: &mut Package, run: &Value) -> Result<Inputs> {
    let mut candidates = builder.graph.values().filter(|p| p.package_id == helper.package_id);
    let selected = candidates.next().context("shared helper build script outside selected graph")?;
    let script = helper.src.parent().context("missing helper manifest directory")?.join("build.rs");
    ensure!(
        candidates.next().is_none()
            && origin(selected) == helper.src
            && selected.features == helper.features
            && selected.edition == helper.edition
            && selected.procedures.is_empty()
            && ["name", "debug_assertions", "overflow_checks", "panic", "opt_level"]
                .iter()
                .all(|k| selected.profile[*k] == helper.profile[*k])
            && run["pkg_id"] == helper.package_id
            && run["platform"] == TARGET
            && run["target"]["kind"] == json!(["custom-build"])
            && run["target"]["src_path"] == json!(script)
            && run["features"] == json!(helper.features)
            && script.canonicalize()? == script,
        "different shared helper script selection"
    );
    let [edge] = array(&run["dependencies"])? else { anyhow::bail!("additional shared helper build inputs") };
    let ix = usize::try_from(edge["index"].as_u64().context("missing host script index")?)?;
    let host = builder.units.get(ix).context("missing shared helper build unit")?;
    ensure!(
        host["mode"] == "build"
            && host["platform"].is_null()
            && host["pkg_id"] == run["pkg_id"]
            && host["target"] == run["target"]
            && host["features"] == run["features"]
            && array(&host["dependencies"])?.is_empty(),
        "unsupported shared helper host inputs"
    );
    let mut messages = builder.scripts.iter().filter(|m| m["package_id"] == helper.package_id);
    let event = messages.next().context("missing private helper build output")?;
    ensure!(messages.next().is_none(), "ambiguous private helper build output");
    let output = selected.script.as_ref().context("missing selected shared helper script")?;
    let checked = crate::script::test_script_inputs(event, output)?;
    helper.script = Some(output.clone());
    let outputs = crate::script::build_inputs(helper)?;
    ensure!(outputs["build_script"] == checked, "stale shared helper build output");
    Ok(Inputs { source: digest(&script)?, script, outputs })
}

#[test]
fn helper_uses_checked_generated_sources_with_the_regular_dependency() -> Result<()> {
    use crate::{graph, resolve::Resolver};
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    fs::write(root.join("Cargo.toml"), "[workspace]\nresolver='3'\nmembers=['reader','types','fixture']\n")?;
    for (name, deps, body) in [
        (
            "reader",
            "[dependencies]\ntypes={path='../types'}\n[dev-dependencies]\nfixture={path='../fixture'}",
            "pub fn value(t:types::Key)->u8{t.0} #[test] fn caller(){assert_eq!(value(fixture::make()),83)}",
        ),
        ("types", "", "pub struct Key(pub u8);"),
        ("fixture", "[dependencies]\ntypes={path='../types'}", r#"include!(concat!(env!("OUT_DIR"),"/value.rs"));"#),
    ] {
        let dir = root.join(name);
        fs::create_dir_all(dir.join("src"))?;
        fs::write(
            dir.join("Cargo.toml"),
            format!("[package]\nname='{name}'\nversion='0.1.0'\nedition='2024'\n{deps}\n"),
        )?;
        fs::write(dir.join("src/lib.rs"), body)?;
    }
    let source = root.join("fixture/build.rs");
    let body = r##"fn main(){
        let file=std::path::PathBuf::from(std::env::var_os("OUT_DIR").unwrap()).join("value.rs");
        println!("cargo:rustc-env=BYTE=83");
        println!("cargo:rustc-cfg=generated");
        std::fs::write(file,"#[cfg(generated)] pub fn make()->types::Key{types::Key(env!(\"BYTE\").parse().unwrap())}").unwrap();
    }"##;
    fs::write(&source, body)?;
    ensure!(Command::new("cargo").current_dir(root).args(["generate-lockfile", "--offline"]).status()?.success());
    let roots = ["reader".into(), "fixture".into()];
    let flags = ["--release".into()];
    let mut g = graph::load(root, &roots, false, &flags)?;
    ensure!(crate::script::collect(root, &mut g, &roots, false, &flags)?["successful"] == true);
    let p = &g["reader"];
    let r = Resolver::new(&g)?;
    ensure!(r.supply_tests("reader", p)?);
    r.check_lints("reader", p, &p.src, true)?;
    let evidence = r.test_evidence(p)?.unwrap();
    let shared = &evidence["supplemental_test_dependencies"]["fixture"]["shared"];
    assert_eq!(shared["regular"]["types"], "types");
    assert_eq!(shared["generated"]["inputs"], crate::script::build_inputs(&g["fixture"])?);
    fs::write(&source, body.replace("BYTE=83", "BYTE=81"))?;
    assert!(r.test_evidence(p).is_err());
    let replay = Resolver::new(&g)?.supply_tests("reader", p).unwrap_err();
    ensure!(replay.to_string().contains("different shared test build outputs"), "{replay:#}");
    fs::write(&source, body)?;
    r.check_lints("reader", p, &p.src, true)?;
    let mut missing = g.clone();
    missing.remove("fixture");
    let replay = Resolver::new(&missing)?.supply_tests("reader", p).unwrap_err();
    ensure!(replay.to_string().contains("outside selected graph"), "{replay:#}");
    Ok(())
}
