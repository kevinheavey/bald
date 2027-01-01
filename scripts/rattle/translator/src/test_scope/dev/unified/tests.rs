use super::*;
use std::fs;

#[test]
fn script_order_preserves_all_edges_and_host_inputs() -> Result<()> {
    let build = |feature: &str| json!({"mode":"build","platform":null,"target":{"kind":["custom-build"]},"pkg_id":"both","features":[feature],"dependencies":[]});
    let run = |platform: Value, index: usize| json!({"mode":"run-custom-build","platform":platform,"pkg_id":"both","dependencies":[{"index":index,"name":"script","public":false}]});
    let graph = |a, b| json!({"units":[a,b,run(json!(TARGET),0),run(Value::Null,1)],"roots":[2,3]});
    let first = graph(build("wide"), build("host"));
    let mut next = graph(build("host"), build("wide"));
    assert!(!scripts::equivalent(&first, &next)?);
    next["units"][2]["dependencies"][0]["index"] = json!(1);
    next["units"][3]["dependencies"][0]["index"] = json!(0);
    assert!(scripts::equivalent(&first, &next)?);
    for (pointer, value) in [
        ("/units/2/dependencies/0/public", json!(true)),
        ("/units/3/dependencies/0/index", json!(1)),
        ("/units/1/features", json!(["other"])),
        ("/units/0/pkg_id", json!("unrelated")),
        ("/units/0/target/kind", json!(["lib"])),
        ("/roots/0", json!(0)),
    ] {
        let mut different = next.clone();
        *different.pointer_mut(pointer).unwrap() = value;
        assert!(!scripts::equivalent(&first, &different)?, "{pointer}");
    }
    Ok(())
}

#[test]
fn match_every_host_and_target_script_in_the_private_check() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    // Even the parent path can contain a target triple.
    let dir = tmp.path().join(TARGET).join("private");
    let id = "path+file:///dependency#1.0.0";
    let lib = json!({"pkg_id":id,"features":["extra"]});
    let unit = |p: Value| json!({"pkg_id":id,"mode":"run-custom-build","target":{"kind":["custom-build"]},"platform":p,"features":["extra"]});
    let graph = json!({"units":[unit(Value::Null),unit(json!(TARGET))]});
    let event = |base: &Path, tag: &str| -> Result<Value> {
        let path = base.join("release/build/dependency").join(tag).join("out");
        fs::create_dir_all(&path)?;
        Ok(json!({"reason":"build-script-executed","package_id":id,"out_dir":path}))
    };
    let host = event(&dir, "host")?;
    let target = event(&dir.join(TARGET), "target")?;
    let read = |g: &Value, events: &[&Value]| {
        let bytes = events.iter().map(|v| v.to_string()).collect::<Vec<_>>().join("\n");
        scripts::select(g, &lib, &dir, bytes.as_bytes())
    };
    assert_eq!(read(&graph, &[&host, &target])?, (target.clone(), 1));
    assert_eq!(read(&graph, &[&target, &host])?, (target.clone(), 1));
    let single = json!({"units":[unit(json!(TARGET))]});
    assert_eq!(read(&single, &[&target])?, (target.clone(), 0));
    assert!(read(&single, &[&target, &host]).is_err());
    assert!(read(&graph, &[&target]).is_err());
    assert!(read(&graph, &[&host]).is_err());
    assert!(read(&graph, &[&target, &target]).is_err());
    assert!(read(&graph, &[&target, &event(&dir.join(TARGET), "duplicate")?]).is_err());
    assert!(read(&graph, &[&target, &event(&dir.join("other-triple"), "wrong")?]).is_err());
    assert!(read(&graph, &[&target, &event(tmp.path(), "foreign")?]).is_err());
    assert!(read(&json!({"units":[unit(json!(TARGET)),unit(json!(TARGET))]}), &[&target]).is_err());
    Ok(())
}

#[test]
fn workspace_must_reproduce_only_the_required_feature_changes() -> Result<()> {
    use crate::resolve::Resolver;
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    fs::write(
        root.join("Cargo.toml"),
        "[workspace]\nresolver='3'\nmembers=['app','common','fixture','user','support','via']\n",
    )?;
    for (name, manifest, lib) in [
        (
            "app",
            "[dependencies]\ncommon={path='../common'}\nvia={path='../via'}\n[dev-dependencies]\nfixture={path='../fixture'}",
            "pub fn value(v:common::Value)->u32{v.0} #[test] fn verify(){assert_eq!(value(fixture::give()),2)}",
        ),
        (
            "common",
            "[features]\nwide=[]\nmore=[]",
            "pub struct Value(pub u32); #[cfg(feature=\"wide\")] pub const CHOICE:u32=2; #[cfg(not(feature=\"wide\"))] pub const CHOICE:u32=1;",
        ),
        (
            "fixture",
            "[dependencies]\ncommon={path='../common'}\nsupport={path='../support'}",
            "pub fn give()->common::Value{common::Value(common::CHOICE+support::ZERO)}",
        ),
        ("support", "[features]\nother=[]", "pub const ZERO:u32=0;"),
        ("via", "", ""),
        ("user", "[dependencies]\napp={path='../app'}\ncommon={path='../common',features=['wide']}", "pub fn run(){}"),
    ] {
        let dir = root.join(name);
        fs::create_dir_all(dir.join("src"))?;
        fs::write(
            dir.join("Cargo.toml"),
            format!("[package]\nname='{name}'\nversion='1.0.0'\nedition='2024'\n{manifest}\n"),
        )?;
        fs::write(dir.join("src/lib.rs"), lib)?;
    }
    let lock = || -> Result<()> {
        ensure!(Command::new("cargo").current_dir(root).args(["generate-lockfile", "--offline"]).status()?.success());
        Ok(())
    };
    lock()?;
    let load = |name: &str| crate::graph::load(root, &[name.to_owned()], false, &["--release".into()]);
    let narrow = load("app")?;
    let base = Resolver::new(&narrow)?;
    assert!(base.supply_tests("app", &narrow["app"])?);
    assert!(base.test_evidence(&narrow["app"])?.unwrap().get("workspace_unification").is_none());
    let full = load("user")?;
    assert_eq!(full["common"].features, ["wide"]);
    let resolve = Resolver::new(&full)?;
    let p = &full["app"];
    assert!(resolve.supply_tests("app", p)?);
    resolve.check_lints("app", p, &p.src, true)?;
    let evidence = resolve.test_evidence(p)?.unwrap();
    let record = &evidence["workspace_unification"];
    assert_eq!(record["checked"], json!(["isolated", "workspace"]));
    let common = &record["shared"]["common"];
    assert_eq!(common["isolated_features"], json!([]));
    assert_eq!(common["features"], json!(["wide"]));
    assert_ne!(common["metadata_sha256"], common["isolated_metadata_sha256"]);
    let mut invented = full.clone();
    invented.get_mut("common").unwrap().features.push("more".into());
    let err = Resolver::new(&invented)?.supply_tests("app", &invented["app"]).unwrap_err();
    ensure!(format!("{err:#}").contains("different inputs"), "{err:#}");
    // Enabling even one unrelated dev-only feature makes the workspace
    // graph unsuitable, although the feature on common still matches.
    let user = root.join("user/Cargo.toml");
    fs::write(&user, fs::read_to_string(&user)? + "support={path='../support',features=['other']}\n")?;
    lock()?;
    let unrelated = load("user")?;
    // Workspace selection for this app is too broad. A direct request
    // must activate exactly the shared feature and no unrelated ones.
    let resolve = Resolver::new(&unrelated)?;
    assert!(resolve.supply_tests("app", &unrelated["app"])?);
    resolve.check_lints("app", &unrelated["app"], &unrelated["app"].src, true)?;
    let evidence = resolve.test_evidence(&unrelated["app"])?.unwrap();
    let direct = &evidence["workspace_unification"];
    assert_eq!(direct["checked"], json!(["isolated", "direct"]));
    assert_eq!(direct["direct_features"], "common/wide");
    assert_eq!(direct["shared"].as_object().unwrap().len(), 1);

    // Each build-script unit must track only the library to which it
    // belongs. Check the actual target outputs too.
    let script = root.join("common/build.rs");
    fs::write(
        &script,
        r#"fn main() {
        println!("cargo:rustc-check-cfg=cfg(wider)");
        if std::env::var_os("CARGO_FEATURE_WIDE").is_some() {
            println!("cargo:rustc-cfg=wider");
        }
    }"#,
    )?;
    let mut scripts = load("user")?;
    let no_outputs = Resolver::new(&scripts)?.supply_tests("app", &scripts["app"]).unwrap_err();
    ensure!(format!("{no_outputs:#}").contains("unverified shared build script"), "{no_outputs:#}");
    let build = crate::script::collect(
        root,
        &mut scripts,
        &["user".into()],
        false,
        &["--release".into(), "--target-dir".into(), root.join("selected").to_str().unwrap().to_owned()],
    )?;
    assert_eq!(build["successful"], true);
    let resolve = Resolver::new(&scripts)?;
    assert!(resolve.supply_tests("app", &scripts["app"])?);
    let evidence = resolve.test_evidence(&scripts["app"])?.unwrap();
    let captured = &evidence["workspace_unification"]["shared"]["common"]["build_script"];
    assert_eq!(captured["cfgs"], json!(["wider"]));
    assert_eq!(captured, &crate::script::build_inputs(&scripts["common"])?["build_script"]);
    assert_eq!(evidence["workspace_unification"]["shared"]["common"]["host_script_outputs"], 0);
    let as_host = |package: &str| -> Result<Graph> {
        let manifest = root.join(package).join("Cargo.toml");
        let original = fs::read_to_string(&manifest)?;
        fs::write(
            &manifest,
            format!("{original}\n[build-dependencies]\ncommon={{path='../common',features=['more']}}\n"),
        )?;
        fs::write(root.join(package).join("build.rs"), "fn main(){assert_eq!(common::CHOICE,1);}")?;
        lock()?;
        let mut selected = load("user")?;
        let build = crate::script::collect(
            root,
            &mut selected,
            &["user".into()],
            false,
            &[
                "--release".into(),
                "--target-dir".into(),
                root.join(format!("dual-{package}")).to_str().unwrap().to_owned(),
            ],
        )?;
        assert_eq!(build["successful"], true);
        Ok(selected)
    };
    let reset = |package: &str| -> Result<()> {
        let manifest = root.join(package).join("Cargo.toml");
        let updated = fs::read_to_string(&manifest)?;
        fs::write(&manifest, updated.split_once("\n[build-dependencies]").unwrap().0)?;
        fs::remove_file(root.join(package).join("build.rs"))?;
        lock()
    };
    // A direct common/wide request on a package with both dependency
    // kinds would also widen the host. The check must still refuse it.
    let direct = as_host("app")?;
    let err = Resolver::new(&direct)?.supply_tests("app", &direct["app"]).unwrap_err();
    ensure!(format!("{err:#}").contains("different inputs after direct feature selection"), "{err:#}");
    reset("app")?;
    // With an indirect host edge, Cargo leaves the host alone and
    // permutes the two build-script compiler units.
    let selected = as_host("via")?;
    let dual = Resolver::new(&selected)?;
    assert!(dual.supply_tests("app", &selected["app"])?);
    dual.check_lints("app", &selected["app"], &selected["app"].src, true)?;
    let both = dual.test_evidence(&selected["app"])?.unwrap();
    let matched = &both["workspace_unification"]["shared"]["common"];
    assert_eq!(matched["host_script_outputs"], 1);
    assert_eq!(matched["build_script"], *captured);
    reset("via")?;
    let mut stale = scripts.clone();
    stale.get_mut("common").unwrap().script.as_mut().unwrap().cfgs.clear();
    let err = Resolver::new(&stale)?.supply_tests("app", &stale["app"]).unwrap_err();
    ensure!(format!("{err:#}").contains("different shared test build outputs"), "{err:#}");

    // If even the direct request also changes a downstream unit, the
    // resulting graph is still ineligible.
    fs::remove_file(&script)?;
    let helper = root.join("downstream");
    fs::create_dir_all(helper.join("src"))?;
    fs::write(helper.join("src/lib.rs"), "pub fn run(){}")?;
    fs::write(
        helper.join("Cargo.toml"),
        "[package]\nname='downstream'\nversion='1.0.0'\nedition='2024'\n[features]\nother=[]\n",
    )?;
    let manifest = root.join("common/Cargo.toml");
    fs::write(
        &manifest,
        fs::read_to_string(&manifest)?.replace("wide=[]", "wide=['downstream/other']")
            + "[dependencies]\ndownstream={path='../downstream'}\n",
    )?;
    lock()?;
    let changed = load("user")?;
    let err = Resolver::new(&changed)?.supply_tests("app", &changed["app"]).unwrap_err();
    ensure!(format!("{err:#}").contains("different inputs after direct feature selection"), "{err:#}");
    Ok(())
}

#[test]
fn only_the_already_selected_helper_can_supply_an_indirect_feature() -> Result<()> {
    use crate::resolve::Resolver;
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    fs::write(
        root.join("Cargo.toml"),
        "[workspace]\nresolver='3'\nmembers=['app','common','middle','fixture','user','support','additional']\n",
    )?;
    for (name, deps, src) in [
        ("common", "[features]\nwide=[]", "pub struct Token(pub u32);"),
        ("support", "[features]\nother=[]", "pub const ZERO:u32=0;"),
        ("additional", "", "pub fn extra(){}"),
        ("middle", "[dependencies]\ncommon={path='../common'}", "pub fn read(t:common::Token)->u32{t.0}"),
        (
            "fixture",
            "[dependencies]\ncommon={path='../common'}\nsupport={path='../support'}",
            "pub fn token()->common::Token{common::Token(support::ZERO+5)}",
        ),
        (
            "app",
            "[dependencies]\nmiddle={path='../middle'}\n[dev-dependencies]\nfixture={path='../fixture'}",
            "#[test] fn uses_same_type(){assert_eq!(middle::read(fixture::token()),5)}",
        ),
        (
            "user",
            "[dependencies]\napp={path='../app'}\ncommon={path='../common',features=['wide']}\nsupport={path='../support',features=['other']}",
            "pub fn run(){}",
        ),
    ] {
        let dir = root.join(name);
        fs::create_dir_all(dir.join("src"))?;
        fs::write(
            dir.join("Cargo.toml"),
            format!("[package]\nname='{name}'\nversion='1.0.0'\nedition='2024'\n{deps}\n"),
        )?;
        fs::write(dir.join("src/lib.rs"), src)?;
    }
    let load = || -> Result<Graph> {
        ensure!(Command::new("cargo").current_dir(root).args(["generate-lockfile", "--offline"]).status()?.success());
        crate::graph::load(root, &["user".into()], false, &["--release".into()])
    };
    let graph = load()?;
    let app = &graph["app"];
    assert!(!app.deps.contains("common"));
    let r = Resolver::new(&graph)?;
    assert!(r.supply_tests("app", app)?);
    r.check_lints("app", app, &app.src, true)?;
    let record = r.test_evidence(app)?.unwrap();
    let ev = &record["workspace_unification"];
    assert_eq!(ev["checked"], json!(["isolated", "helper"]));
    assert_eq!(ev["helper"]["checked"], json!(["library", "test"]));
    assert_eq!(ev["helper"]["features"], "common/wide");
    assert_eq!(ev["helper"]["unit"]["target"]["name"], "fixture");
    assert_eq!(ev["shared"]["common"]["features"], json!(["wide"]));
    assert_eq!(ev["shared"]["common"]["isolated_features"], json!([]));
    // Activating a test-only dependency of the helper itself changes
    // the graph. Its metadata cannot be evidence for the consumer.
    let file = root.join("fixture/Cargo.toml");
    fs::write(&file, fs::read_to_string(&file)? + "[dev-dependencies]\nadditional={path='../additional'}\n")?;
    let altered = load()?;
    let err = Resolver::new(&altered)?.supply_tests("app", &altered["app"]).unwrap_err();
    ensure!(format!("{err:#}").contains("shared test helper changed another unit"), "{err:#}");
    Ok(())
}
