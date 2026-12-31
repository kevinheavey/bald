use super::*;
use crate::graph::Package;
fn survey() -> (Value, Value, Value, Value, Value) {
    (
        json!({"status":"failed","args":["reach","app","--release"]}),
        json!({"application":"app","scope":"selected application only","flags":["--release","--bin","app"],
            "comparison":{"units":3},"labels":{"reader-api":"a","word":"b"},
            "expected_units":{"app":{"package_id":"app"},"reader_api":{"package_id":"reader-api"},"word":{"package_id":"word"}}}),
        json!({"reader-api":{"stage":"passed MIR"},"word":{"stage":"passed MIR"}}),
        json!({"workspace":{"passed MIR":2}}),
        json!({"action":"reach","target":graph::TARGET,"roots":["app"],"cargo_flags":["--release","--bin","app"],
            "scope":{"application":"app","report":"report.json","reusable_libraries":false},"packages":{
            "reader-api":{"package_id":"reader-api","label":"a","features":[],"eligible":true,"external":false,
                "dependencies":["word"],"blocked_by":[],"blockers":[]},
            "word":{"package_id":"word","label":"b","features":[],"eligible":true,"external":false,
                "dependencies":[],"blocked_by":[],"blockers":[]},
            "app":{"package_id":"app","eligible":false}}}),
    )
}

#[test]
fn supplemental_edges_do_not_expand_the_release_closure() -> Result<()> {
    let (_, report, mut probes, _, mut plan) = survey();
    let mut graph = Graph::new();
    let mut app = Package { package_id: "reader-api".into(), ..Default::default() };
    app.dev_names.insert("word".into());
    graph.insert("reader-api".into(), app);
    graph.insert("word".into(), Package { package_id: "word".into(), ..Default::default() });
    let selected = BTreeSet::from(["reader-api".to_owned()]);
    plan["packages"]["reader-api"]["dependencies"] = json!([]);
    plan["packages"]["reader-api"]["transformations"] = json!([{"test_graph":{
        "supplemental_test_dependencies":{"word":{"package_id":"word","features":[]}},
        "rattle_test_dependencies":{"word":"b"}
    }}]);
    let check =
        |graph: &Graph, plan: &Value, probes: &Value| test_labels(graph, plan, probes, &report["labels"], &selected);
    assert_eq!(check(&graph, &plan, &probes)?, BTreeMap::from([("word".into(), "b".into())]));
    assert_eq!(graph::closure(&graph, &["reader-api".into()])?, selected);
    for update in [json!({"word":"changed"}), json!({"ty":"b"}), json!({})] {
        let mut changed = plan.clone();
        changed["packages"]["reader-api"]["transformations"][0]["test_graph"]["rattle_test_dependencies"] = update;
        assert!(check(&graph, &changed, &probes).is_err());
    }
    probes["word"]["stage"] = json!("blocked");
    assert!(check(&graph, &plan, &probes).is_err());
    probes["word"]["stage"] = json!("passed MIR");
    graph.get_mut("reader-api").unwrap().dev_names.clear();
    assert!(check(&graph, &plan, &probes).is_err());
    Ok(())
}

#[test]
fn require_matching_complete_counts() -> Result<()> {
    let (manifest, report, probes, summary, plan) = survey();
    validate(&manifest, &report, &probes, &summary, &plan)?;
    for (key, value) in [("roots", json!(["reader-api"])), ("scope", Value::Null), ("action", json!("generate"))] {
        let mut bad = plan.clone();
        bad[key] = value;
        assert!(validate(&manifest, &report, &probes, &summary, &bad).is_err());
    }
    assert!(validate(&manifest, &report, &probes, &Value::Null, &plan).is_err());
    let mut partial = probes.clone();
    partial.as_object_mut().unwrap().remove("reader-api");
    assert!(validate(&manifest, &report, &partial, &summary, &plan).is_err());
    Ok(())
}

#[test]
fn real_paths_and_the_entire_transitive_closure() -> Result<()> {
    let (_, report, probes, _, plan) = survey();
    let mut g = Graph::new();
    for key in ["app", "reader-api", "word"] {
        g.insert(key.into(), Package { package_id: key.into(), ..Default::default() });
    }
    g.get_mut("reader-api").unwrap().deps.insert("word".into());
    let roots = |body: &str, p: &Value, q: &Value| -> Result<Value> {
        let mut labels = serde_json::from_value(report["labels"].clone())?;
        let result = select(&g, p, q, &mut labels, body.as_bytes())?;
        ensure!(labels.len() == 2, "missing transitive dependency");
        Ok(result)
    };
    for text in ["use {reader_api::R as C}; fn app(){}", "extern crate reader_api as r;", "fn main(){reader_api::f()}"]
    {
        let note = roots(text, &plan, &probes)?;
        assert_eq!(note["roots"], json!(["reader-api"]));
        assert_eq!(note["packages"], json!(["reader-api", "word"]));
        assert_eq!(note["application_status"], "failed");
    }
    for text in ["fn reader_api(){}", "use app::thing;", "fn f(){ /* reader_api::foo */ }"] {
        assert!(roots(text, &plan, &probes).is_err());
    }
    let mut bad = probes;
    for stage in ["blocked", "native declarations", "partial bindings", "mir", "interface"] {
        bad["word"]["stage"] = json!(stage);
        assert!(roots("use reader_api::R;", &plan, &bad).is_err());
    }
    bad["word"]["stage"] = json!("passed MIR");
    for (field, value) in [
        ("label", json!("other")),
        ("features", json!(["fast"])),
        ("dependencies", json!([])),
        ("dependency_aliases", json!({"word":"swapped"})),
        ("dependency_aliases", Value::Null),
    ] {
        let mut stale = plan.clone();
        stale["packages"]["reader-api"][field] = value;
        assert!(roots("use reader_api::R;", &stale, &bad).is_err());
    }
    Ok(())
}

#[test]
fn providers_require_evidence_and_never_count_as_complete() -> Result<()> {
    for (stage, field) in
        [(crate::bindings::PARTIAL, "partial_bindings"), (crate::bindings::STAGE, "native_declarations")]
    {
        let (manifest, report, mut probes, _, mut plan) = survey();
        plan["packages"]["word"]["external"] = json!(true);
        plan["packages"]["word"]["classification"] = json!(stage);
        plan[field] = json!(1);
        let summary = json!({"workspace":{"passed MIR":1},"external":{(stage):1}});
        probes["word"] = json!({"stage":stage,"label":"b","mir":true});
        validate(&manifest, &report, &probes, &summary, &plan)?;
        for bad in [json!(0), json!(true), json!(-1)] {
            let mut forged = plan.clone();
            forged[field] = bad;
            assert!(validate(&manifest, &report, &probes, &summary, &forged).is_err());
        }
        for (key, val) in [("label", json!("a")), ("mir", json!(false))] {
            let mut bad = probes.clone();
            bad["word"][key] = val;
            assert!(validate(&manifest, &report, &bad, &summary, &plan).is_err());
        }
        probes["word"] = json!({"stage":"passed MIR"});
        let forged = json!({"workspace":{"passed MIR":1},"external":{"passed MIR":1}});
        assert!(validate(&manifest, &report, &probes, &forged, &plan).is_err());
    }
    Ok(())
}
