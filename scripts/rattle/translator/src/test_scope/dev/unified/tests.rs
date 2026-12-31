use super::*;
use std::fs;
#[test]
fn workspace_must_reproduce_only_the_required_feature_changes() -> Result<()> {
    use crate::resolve::Resolver;
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    fs::write(
        root.join("Cargo.toml"),
        "[workspace]\nresolver='3'\nmembers=['app','common','fixture','user','support']\n",
    )?;
    for (name, manifest, lib) in [
        (
            "app",
            "[dependencies]\ncommon={path='../common'}\n[dev-dependencies]\nfixture={path='../fixture'}",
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
