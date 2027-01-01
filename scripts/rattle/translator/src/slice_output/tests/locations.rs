use super::*;

const ACCESS: &str = r#"
use arrays::Rows;
#[track_caller]
fn observe(n:u32)->u32 { n }
use observe as value;
pub fn first(rows:&Rows<u32>)->u32 {
    let n=rows[0][0];
    value(n)
}
"#;

fn translate_consumer(source: &str) -> Result<Value> {
    let d = tempfile::tempdir()?;
    let root = d.path();
    let graph = Graph::from([
        ("arrays".into(), package(root, "arrays", LIB, &[])?),
        ("client".into(), package(root, "client", source, &["arrays"])?),
    ]);
    let r = Resolver::new(&graph)?;
    let (label, _) = emit::generate(root, "arrays", &graph["arrays"], &BTreeMap::new(), &r)?;
    let labels = BTreeMap::from([("arrays".into(), label)]);
    let (_, changes) = emit::generate(root, "client", &graph["client"], &labels, &r)?;
    changes.into_iter().find(|item| item["rule"] == "slice-valued indexing").context("missing slice evidence")
}

#[test]
fn checks_aliased_calls_in_both_configurations() -> Result<()> {
    let changes = translate_consumer(ACCESS)?;
    // Both the function path and the call are observed in both builds.
    assert_eq!(changes["tracked_references"], 4);
    for mode in changes["evidence"].as_array().unwrap() {
        assert_eq!(mode["uses"], 1);
    }
    Ok(())
}

#[test]
fn rejects_a_shifted_observation_or_declaration() -> Result<()> {
    for (source, reason) in [
        (ACCESS.replace(";\n    value", "; value"), "moved a #[track_caller] reference in test=false"),
        (
            format!("{ACCESS}\n#[cfg(test)] fn extra(r:&Rows<u32>){{ let n=r[0][1]; value(n); }}"),
            "moved a #[track_caller] reference in test=true",
        ),
        (ACCESS.replace("pub fn first", "#[track_caller] pub fn first"), "changed tracked method first"),
        (format!("{ACCESS}\nconst LINE:u32=line!();"), "location-dependent source"),
    ] {
        let e = translate_consumer(&source).unwrap_err();
        ensure!(format!("{e:#}").contains(reason), "expected {reason}: {e:#}");
    }
    Ok(())
}
