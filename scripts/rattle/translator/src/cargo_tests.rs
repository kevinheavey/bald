//! Exercise the pinned Cargo end to end with a fresh, offline path-only tree.
use crate::{emit, graph, resolve::Resolver, script};
use anyhow::Result;
use std::{collections::BTreeMap, fs, process::Command};

// Different fixtures deliberately use the same package names, but their
// build scripts emit conflicting directives. Keep each workspace's stdout
// and OUT_DIR private even when the outer test sets CARGO_TARGET_DIR.
const CACHE: &str = "--target-dir=target";

fn fixture() -> Result<tempfile::TempDir> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    for dir in ["src", "dual/src", "extra/src", ".cargo"] {
        fs::create_dir_all(root.join(dir))?;
    }
    fs::write(
        root.join("Cargo.toml"),
        r#"
[workspace]
resolver="3"
[package]
name="app"
version="0.1.0"
edition="2024"
[dependencies]
dual={path="dual"}
[build-dependencies]
dual={path="dual",features=["host"]}
[dev-dependencies]
extra={path="extra"}
[features]
default=["fast"]
fast=["dual/fast"]
[profile.dev.build-override]
debug-assertions=false
[profile.dev.package.dual]
opt-level=1
"#,
    )?;
    fs::write(
        root.join("dual/Cargo.toml"),
        r#"
[package]
name="dual"
version="0.1.0"
edition="2024"
[features]
host=[]
fast=[]
"#,
    )?;
    fs::write(root.join("extra/Cargo.toml"), "[package]\nname='extra'\nversion='0.1.0'\nedition='2024'\n")?;
    fs::write(root.join("extra/src/lib.rs"), "pub const X:u8=3;")?;
    fs::write(
        root.join("dual/build.rs"),
        r#"
fn main(){
    let role=if cfg!(feature="host") {"host"} else if cfg!(feature="fast") {"fast"} else {"base"};
    let dir=std::path::PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
    let count=dir.join("runs");
    let runs=std::fs::read_to_string(&count).unwrap_or_default();
    std::fs::write(count,runs+"x").unwrap();
    std::fs::write(dir.join("value.rs"),format!("pub const ROLE:&str={role:?};")).unwrap();
    println!("cargo::rustc-env=ROLE={role}");
}
"#,
    )?;
    fs::write(
        root.join("dual/src/lib.rs"),
        r#"
include!(concat!(env!("OUT_DIR"),"/value.rs"));
pub const CHECK:&str=env!("ROLE");
"#,
    )?;
    fs::write(
        root.join("build.rs"),
        r#"
fn main(){
    assert_eq!(dual::ROLE,"host");
    println!("cargo::rustc-env=BUILD_DEBUG={}",cfg!(debug_assertions));
}
"#,
    )?;
    fs::write(
        root.join("src/lib.rs"),
        r#"
pub const DEBUG:&str=env!("BUILD_DEBUG");
pub const ROLE:&str=dual::ROLE;
#[test]
fn values(){
    assert_eq!(extra::X,3);
    assert_eq!(ROLE,dual::CHECK);
    assert_eq!(dual::ROLE,if cfg!(feature="fast"){"fast"}else{"base"});
    assert_eq!(DEBUG,"false");
}
"#,
    )?;
    assert!(Command::new("cargo").current_dir(root).args(["generate-lockfile", "--offline"]).status()?.success());
    Ok(tmp)
}

#[test]
fn binary_application_keeps_target_closure_and_native_evidence() -> Result<()> {
    let tmp = fixture()?;
    let repo = tmp.path();
    let roots = ["app".into()];
    let flags = ["--release".into(), CACHE.into()];
    fs::remove_file(repo.join("src/lib.rs"))?;
    fs::write(repo.join("src/main.rs"), r#"fn main(){assert_eq!(dual::ROLE,"fast");}"#)?;
    fs::write(
        repo.join("build.rs"),
        r#"
fn main(){
    assert_eq!(dual::ROLE, "host");
    println!("cargo:rustc-link-arg-bin=app=-Wl,--as-needed");
    println!("cargo::rustc-env=EXAMPLE_VALUE=keep_this_out_of_the_report");
}
"#,
    )?;
    let mut prior = None;
    for _ in 0..2 {
        let (mut graph, inventory) = graph::resolve(repo, &roots, false, &flags)?;
        assert_eq!(inventory["roots"].as_array().unwrap().len(), 1);
        assert_eq!(graph::closure(&graph, &roots)?, ["app".to_owned(), "dual".to_owned()].into());
        assert_eq!(graph["dual"].features, ["fast"]);
        assert_eq!(graph["app"].binaries, [repo.join("src/main.rs")].into());
        let capture = script::collect(repo, &mut graph, &roots, false, &flags)?;
        assert_eq!(capture["successful"], true);
        assert!(!capture.to_string().contains("keep_this_out_of_the_report"));
        assert_eq!(capture["scripts"].as_array().unwrap().iter().filter(|s| s["target"] == true).count(), 2);
        assert!(capture.to_string().contains("rustc-link-arg-bin=app=-Wl,--as-needed"));
        assert!(graph["app"].blockers.iter().any(|s| s.contains("binary entry point")));
        assert!(graph["app"].blockers.iter().any(|s| s.contains("rustc-link-arg-bin")));
        assert_eq!(graph::order(&graph), ["dual"]);
        if let Some(first) = prior.replace(capture.clone()) {
            assert_eq!(first, capture);
        }
    }
    // If a package has both entry points the library remains the ordinary
    // translation target. Record both units in the original Cargo inventory.
    fs::write(repo.join("src/lib.rs"), "pub fn independent() {}")?;
    let (both, inventory) = graph::resolve(repo, &roots, false, &flags)?;
    assert!(both["app"].binaries.is_empty());
    assert_eq!(inventory["roots"].as_array().unwrap().len(), 2);
    Ok(())
}

#[test]
fn cargo_host_target_profiles_features_and_cache() -> Result<()> {
    let tmp = fixture()?;
    let repo = tmp.path();
    let roots = ["app".into()];
    let output = tempfile::tempdir()?;
    let run = |test: bool, flags: &[String], expected: &str| -> Result<_> {
        let mut flags = flags.to_vec();
        flags.push(CACHE.into());
        let mut graph = graph::load(repo, &roots, test, &flags)?;
        script::collect(repo, &mut graph, &roots, test, &flags)?;
        for name in ["dual", "app"] {
            assert!(graph[name].blockers.is_empty(), "{name}: {:?}", graph[name].blockers);
        }
        let app = &graph["app"];
        assert_eq!(app.test, test);
        assert_eq!(app.test_deps.contains("extra"), test);
        assert_eq!(app.deps.contains("extra"), test);
        assert_eq!(app.script.as_ref().unwrap().env["BUILD_DEBUG"], "false");
        let dual = &graph["dual"];
        assert!(!dual.test);
        assert_eq!(dual.features.contains(&"fast".into()), expected == "fast");
        assert!(!dual.features.contains(&"host".into()));
        assert_eq!(dual.script.as_ref().unwrap().env["ROLE"], expected);
        let release = flags.iter().any(|f| f == "--release");
        assert_eq!(dual.profile["opt_level"], if release { "3" } else { "1" });
        assert_eq!(dual.profile["debug_assertions"], !release);
        let resolver = Resolver::new(&graph)?;
        let mut labels = BTreeMap::new();
        let mut edits = BTreeMap::new();
        for name in graph::order(&graph) {
            let (label, changes) = emit::generate(output.path(), &name, &graph[&name], &labels, &resolver)?;
            edits.insert(name.clone(), changes);
            labels.insert(name, label);
        }
        let generated = output.path().join(labels["dual"].trim_start_matches("//"));
        let text = fs::read_to_string(generated.join("src/lib.rs"))?;
        let vars = script::environment(dual).collect::<BTreeMap<_, _>>();
        let out = std::path::Path::new(vars["OUT_DIR"]);
        assert!(out.starts_with(repo.join("target")), "shared fixture output {}", out.display());
        let original = fs::read_to_string(out.join("value.rs"))?;
        assert_eq!(fs::read_to_string(out.join("runs"))?, "x");
        assert!(text.contains(&original));
        assert!(original.contains(expected));
        assert_eq!(fs::read_to_string(generated.join("BUILD.bazel"))?.contains("debug_assertions = False"), release);
        Ok((labels, edits))
    };
    let cold = run(false, &[], "fast")?;
    assert_eq!(cold, run(false, &[], "fast")?);
    let disabled = ["--no-default-features".into()];
    assert_ne!(cold, run(false, &disabled, "base")?);
    run(true, &["--no-default-features".into(), "--features=fast".into()], "fast")?;
    run(false, &["--release".into(), "--all-features".into()], "fast")?;
    assert!(
        Command::new("cargo")
            .current_dir(repo)
            .args(["test", "--locked", CACHE, "--lib", "-p", "app", "--target", graph::TARGET])
            .status()?
            .success()
    );
    Ok(())
}

#[test]
fn cargo_rejects_target_overrides() -> Result<()> {
    let tmp = fixture()?;
    let repo = tmp.path();
    for flags in ["-Ctarget-feature=+avx2", "-Ctarget-cpu=x86-64-v3"] {
        fs::write(repo.join(".cargo/config.toml"), format!("[target.{}]\nrustflags=['{flags}']\n", graph::TARGET))?;
        let err = graph::load(repo, &["app".into()], false, &[]).unwrap_err();
        assert!(err.to_string().contains("unsupported Cargo target cfg override"), "{err}");
    }
    Ok(())
}

#[test]
fn cargo_artifacts_must_match_and_native_links_stay_blocked() -> Result<()> {
    let tmp = fixture()?;
    let repo = tmp.path();
    let roots = ["app".into()];
    // Supply a successful normal check to a request for a test unit. Its
    // package ID and features coincide but its test harness was never built.
    let mut graph = graph::load(repo, &roots, true, &[])?;
    script::collect(repo, &mut graph, &roots, false, &[CACHE.into()])?;
    assert!(graph["app"].blockers.iter().any(|s| s.contains("selected mode")));
    let mut graph = graph::load(repo, &roots, false, &[])?;
    graph.get_mut("dual").unwrap().profile["opt_level"] = serde_json::json!("2");
    graph.get_mut("app").unwrap().features.clear();
    script::collect(repo, &mut graph, &roots, false, &[CACHE.into()])?;
    assert!(graph["dual"].blockers.iter().any(|s| s.contains("mismatched target profile")));
    assert!(graph["app"].blockers.iter().any(|s| s.contains("mismatched target build features")));
    for (directive, reason) in [
        ("rustc-link-lib=m", "native link requirements"),
        ("rustc-link-search=native=.", "native link requirements"),
        ("rustc-link-arg=-s", "unsupported Cargo directive"),
    ] {
        fs::write(
            repo.join("build.rs"),
            format!(
                r#"fn main(){{assert_eq!(dual::ROLE,"host");println!("cargo::rustc-env=BUILD_DEBUG=false");println!("cargo::{directive}");}}"#
            ),
        )?;
        for _ in 0..2 {
            let mut graph = graph::load(repo, &roots, false, &[])?;
            script::collect(repo, &mut graph, &roots, false, &[CACHE.into()])?;
            let app = &graph["app"];
            assert!(app.script.is_none());
            assert!(app.blockers.iter().any(|s| s.contains(reason)), "{directive}: {:?}", app.blockers);
        }
    }
    Ok(())
}
