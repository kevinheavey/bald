//! A binary has no downstream library metadata. It must still take part
//! in the direct declaration trials and the closed re-export replay.
use super::tests::package;
use super::*;
use crate::{entry, graph};

const API: &str = "platform_bits";

fn graph(root: &Path) -> Result<Graph> {
    let mut graph = Graph::new();
    graph.insert(
        API.into(),
        package(
            root,
            API,
            r#"
pub use core::ffi::c_long;
unsafe extern "C" {
    pub fn getpid()->i32;
    pub fn getppid()->i32;
    pub fn getuid()->u32;
    pub fn printf(f:*const i8,...)->i32;
}
pub fn arbitrary()->i32 { 47 }
"#,
            true,
        )?,
    );
    graph.insert(
        "middle".into(),
        package(
            root,
            "middle",
            r#"
pub use platform_bits as api;
pub fn pid()->i32 { unsafe { api::getpid() } }
"#,
            false,
        )?,
    );
    for (name, deps, body) in [
        (
            "direct",
            vec![API, "middle"],
            r#"
fn main() {
    let wide:platform_bits::c_long = middle::pid().into();
    assert!(wide>0);
}
"#,
        ),
        (
            "indirect",
            vec!["middle"],
            r#"
fn main(){assert!(unsafe{middle::api::getppid()}>=0);}
#[cfg(test)] fn uid()->u32 { unsafe{middle::api::getuid()} }
"#,
        ),
        (
            "foreign_only",
            vec![API],
            r#"
fn main(){assert!(unsafe{platform_bits::getpid()}>0);}
"#,
        ),
        (
            "print_pid",
            vec![API, "middle"],
            r#"
fn main(){
    unsafe{
        platform_bits::printf(c"pid=".as_ptr());
        platform_bits::printf(c"%d".as_ptr(),middle::api::getpid());
    }
}
"#,
        ),
        (
            "reject_direct",
            vec![API],
            r#"
fn main(){assert!(unsafe{platform_bits::getpid()}>0);}
#[cfg(test)] fn bad()->i32{platform_bits::arbitrary()}
"#,
        ),
        (
            "reject_indirect",
            vec!["middle"],
            r#"
fn main(){assert!(middle::pid()>0);}
#[cfg(test)] fn bad()->i32{middle::api::arbitrary()}
"#,
        ),
        ("unselected", vec![API], "fn main(){unsafe{platform_bits::getuid()};}"),
    ] {
        let mut p = package(root, name, body, false)?;
        p.deps = deps.into_iter().map(str::to_owned).collect();
        let main = p.src.join("main.rs");
        fs::rename(p.src.join("lib.rs"), &main)?;
        p.binaries.insert(main);
        p.cargo_env.insert("CARGO_BIN_NAME".into(), name.into());
        p.cargo_env.insert("CARGO_CRATE_NAME".into(), name.into());
        p.blockers.insert(graph::BINARY_HOST.to_owned());
        graph.insert(name.into(), p);
    }
    for (id, p) in &mut graph {
        p.package_id = format!("executable-check-{id}");
    }
    Ok(graph)
}

#[test]
fn check_selected_binaries_and_refuse_unreviewed_test_uses() -> Result<()> {
    let t = tempfile::tempdir()?;
    let root = t.path();
    let graph = graph(root)?;
    let r = Resolver::new(&graph)?;
    let units = graph.iter().map(|(k, p)| (k.clone(), json!({"package_id":p.package_id}))).collect::<BTreeMap<_, _>>();
    let scope = json!({"validated":true,"application":"direct","scope":"selected application only",
            "expected_units":units,"target":graph::TARGET});
    let libs = graph::order(&graph);
    assert_eq!(libs, [API, "middle"]);
    let order = entry::binding_order(&graph, &libs, |n| n != "unselected");
    assert_eq!(order.len(), graph.len() - 1);
    let projected = project_in(root, &graph, &order, &r, API, Some(&scope))?.context("missing provider")?;
    let direct = &projected.report["bindings"]["consumers"]["direct"];
    assert_eq!(direct["uses"], json!(["c_long"]), "{:?}", projected.refused);
    assert_eq!(direct["checks"]["mir_sha256"].as_array().unwrap().len(), 2);
    assert!(projected.allowed.contains("foreign_only"));
    let checks = &projected.report["bindings"]["consumers"]["print_pid"]["checks"];
    assert_eq!(checks["shared_modules"]["facades"], json!(["middle"]), "{:?}", projected.refused);
    assert_eq!(checks["shared_modules"]["via"], json!(["middle"]));
    assert!(checks.get("shared_records").is_none());
    assert!(!projected.allowed.contains("unselected"));
    assert!(projected.refused["reject_direct"].contains("arbitrary"));
    assert_eq!(projected.report["direct_refusals"], json!(projected.refused));
    assert!(projected.report["bindings"]["consumers"].get("reject_direct").is_none());
    assert!(projected.report["forwarded_refusals"]["reject_indirect"].is_string());
    assert_eq!(projected.report["bindings"]["forwarded_consumers"]["indirect"]["uses"], json!(["getppid", "getuid"]));
    let mut labels = BTreeMap::from([(API.into(), projected.label.clone())]);
    let mut bindings = BTreeMap::from([(API.to_owned(), projected)]);
    let mut edits = BTreeMap::new();
    let input = crate::emit::Inputs { contracts: None, bindings: &bindings };
    let (middle, changes) =
        crate::emit::generate_checked(root, "middle", &graph["middle"], &labels, &r, input, &mut vec![])?;
    labels.insert("middle".into(), middle);
    edits.insert("middle".into(), changes);
    for key in ["unselected", "reject_direct"] {
        let error = entry::generate(root, key, &graph, &labels, &r, &bindings).unwrap_err();
        assert!(format!("{error:#}").contains("unapproved executable binding"), "{error:#}");
    }
    assert!(entry::generate(root, "direct", &graph, &labels, &r, &BTreeMap::new()).is_err());
    for key in ["direct", "indirect", "foreign_only", "print_pid", "reject_indirect"] {
        let (label, changes) =
            entry::generate(root, key, &graph, &labels, &r, &bindings)?.context("missing executable")?;
        let dir = root.join(label.trim_start_matches("//"));
        let build = fs::read_to_string(dir.join("BUILD.bazel"))?;
        assert!(
            build.contains("proved = False") && build.contains("fallback = False") && build.contains("cc_deps = []")
        );
        let recorded = changes.iter().find(|c| c["rule"] == "executable C bindings").unwrap();
        assert_eq!(recorded["providers"][API]["label"], labels[API]);
        assert_eq!(recorded["providers"][API]["direct"], graph[key].deps.contains(API));
        assert_eq!(changes.iter().any(|c| c["rule"] == CALL_RULE), key == "print_pid");
        if key == "print_pid" {
            let calls = changes.iter().find(|c| c["rule"] == CALL_RULE).unwrap();
            assert_eq!(calls["shared_modules"]["dependencies"]["middle"], labels["middle"]);
            assert_eq!(calls["consumer_label"], label);
        }
        labels.insert(key.into(), label);
        edits.insert(key.into(), changes);
    }
    let p = bindings.get_mut(API).unwrap();
    let refusals = p.review(root, &graph, &order, &labels, &r, API)?;
    assert_eq!(refusals.keys().collect::<Vec<_>>(), ["reject_indirect"], "{refusals:?}");
    for (n, v) in &p.downstream {
        edits.get_mut(n).unwrap().push(v.clone());
    }
    assert!(p.downstream.contains_key("direct") && p.downstream.contains_key("indirect"));
    assert!(p.verify(root, &graph, &labels, &edits, &r, API).is_err());
    labels.remove("reject_indirect");
    p.verify(root, &graph, &labels, &edits, &r, API)?;
    let mut stale = edits.clone();
    let calls = stale.get_mut("print_pid").unwrap().iter_mut().find(|c| c["rule"] == CALL_RULE).unwrap();
    calls["shared_modules"]["dependencies"]["middle"] = json!(labels[API]);
    assert!(p.verify(root, &graph, &labels, &stale, &r, API).is_err());
    edits.get_mut("indirect").unwrap().pop();
    assert!(p.verify(root, &graph, &labels, &edits, &r, API).is_err());
    Ok(())
}

#[test]
fn a_program_can_be_the_only_runtime_user() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let graph = graph(tmp.path())?;
    let r = Resolver::new(&graph)?;
    let libs = vec![API.into()];
    let order = entry::binding_order(&graph, &libs, |n| n == "foreign_only" || n == "direct");
    assert_eq!(order, [API, "foreign_only"]);
    let provider = project(tmp.path(), &graph, &order, &r, API)?.context("missing binary runtime binding")?;
    assert_eq!(provider.allowed, ["foreign_only".to_owned()].into());
    let labels = BTreeMap::from([(API.into(), provider.label.clone())]);
    let bindings = BTreeMap::from([(API.to_owned(), provider)]);
    let result = entry::generate(tmp.path(), "foreign_only", &graph, &labels, &r, &bindings)?;
    assert!(result.is_some());
    Ok(())
}
