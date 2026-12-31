//! Validate the Mach-O text stub parser and its locked dependencies. Rebuild the original libraries independently
//! for the Rust comparison, including the provider's build-script output.
use super::*;
use crate::compare::fixture::{native_c_client, rust_graph_client};

const APP: &str = "bald-macho-tbd-json-schema";
const SYNTAX: &str = "bald-macho-tbd-syntax";
const SCHEMA: &str = include_str!("../../../fixtures/reach/tbd_schema.rs");
const SCHEMA_OUTPUT: &str = r#"invalid abi section
invalid abi section
invalid umbrella section
invalid umbrella section
invalid current_versions version "2.256"
invalid min_deployment section
invalid global section
"#;
const CLIENT: &str = "text_stub_operations";
const PARSER: &str = include_str!("../../../fixtures/reach/text_stubs.rs");
const PARSER_OUTPUT: &str = include_str!("../../../fixtures/reach/text_stubs.stdout");
const SOURCE: &str = include_str!("../../../fixtures/reach/json_operations.rs");
const EXPECTED: &str = r#"{"note":"π\u0000\t","bytes":[3,4,255]}
{"bytes":[3,30,255],"note":"π\u0000\t"}
{"a":[1,true,null,"π\nq"],"b":{"k":7,"names":["a","b"]}}
EOF while parsing an object at line 1 column 1
checked string and byte borrows, errors, and insertion
"#;

fn check_translations(plan: &Value) -> Result<()> {
    let edits = |unit: &str| plan["packages"][unit]["transformations"].as_array().context("missing JSON translations");
    let client = edits("serde_json")?;
    for rule in [
        "concrete string key calls",
        "guarded boxed variant",
        "promoted enum borrow",
        "shared reference delegates",
        "two borrowed enum variants",
        "borrow through a trait delegate",
    ] {
        let op = client.iter().find(|m| m["rule"] == rule).with_context(|| format!("missing {rule}"))?;
        if rule == "borrow through a trait delegate" {
            let sites = op["sites"].as_array().context("missing concrete calls")?;
            assert_eq!(sites.len(), 2);
            for call in sites {
                let route = call["dispatch"].as_array().context("missing selected methods")?;
                assert_eq!(route.len(), 3);
                assert_eq!(route[0], "serde_core::ser::SerializeMap::serialize_entry");
                assert_eq!(route[2], "serde_core::ser::Serialize::serialize");
            }
        }
    }
    let supplied =
        client.iter().find(|m| m["rule"] == "public string key delegates").context("missing public key delegates")?;
    let remove = supplied["copies"]
        .as_array()
        .context("missing public methods")?
        .iter()
        .find(|c| c["source"] == "remove")
        .context("missing text removal")?;
    let parser = edits(SYNTAX)?;
    let imports =
        parser.iter().find(|m| m["rule"] == "imported string key calls").context("missing client specialization")?;
    let calls = imports["sites"].as_array().context("missing downstream calls")?;
    assert_eq!(calls.len(), 2);
    for call in calls {
        assert_eq!(call["source"], "remove");
        assert_eq!(call["identity"], remove["identity"]);
        assert_eq!(call["generated"], remove["generated"]);
        assert_eq!(call["label"], plan["packages"]["serde_json"]["label"]);
    }
    let schema =
        edits(APP)?.iter().find(|m| m["rule"] == "imported string key calls").context("missing validation lookups")?;
    assert_eq!(schema["checked_macro_sites"], 2);
    let lookups = schema["sites"].as_array().context("missing validation calls")?;
    assert_eq!(lookups.len(), 9);
    for lookup in lookups {
        assert_eq!(lookup["source"], "get");
        assert_eq!(lookup["label"], plan["packages"]["serde_json"]["label"]);
        assert!(supplied["copies"].as_array().unwrap().iter().any(|item| item["source"] == "get"
            && item["identity"] == lookup["identity"]
            && item["generated"] == lookup["generated"]));
    }
    let core = edits("serde_core")?;
    let item =
        core.iter().find(|m| m["rule"] == "shared reference delegates").context("missing serializer delegates")?;
    let impls = item["implementations"].as_array().context("missing concrete receiver types")?;
    for kind in ["str", "slice"] {
        assert!(
            impls.iter().any(|x| x["pointee"] == kind
                && x["trait"] == "::ser::Serialize"
                && x["methods"] == json!(["serialize"]))
        );
    }
    Ok(())
}

fn compare_locked(scratch: &Path, output: &Path, mut graph: Graph, selected: &BTreeSet<String>) -> Result<()> {
    let report = json_file(output, "report.json")?;
    let probes = json_file(output, "probes.json")?;
    let plan = json_file(output, "plan.json")?;
    ensure!(report["validated"] == true, "incomplete source comparison");
    let labels: BTreeMap<String, String> = serde_json::from_value(report["labels"].clone())?;
    ensure!(selected.iter().eq(labels.keys()), "incomplete parser dependency graph");
    let (root, _) = staging::workspace()?;
    script::import(&mut graph, fs::File::open(scratch.join("original/cargo.jsonl"))?)?;
    for (name, label) in &labels {
        let p = &graph[name];
        let id = ident(name);
        let unit = &report["expected_units"][&id];
        verify_source(unit, &p.src)?;
        assert_eq!(unit["features"], json!(p.features));
        assert_eq!(unit["profile"], p.profile);
        assert_eq!(unit["package_id"], p.package_id);
        assert_eq!(unit["build_inputs"], script::build_inputs(p)?);
        crate::support::checked_package(&root, label, &id)?;
        assert_eq!(probes[name]["stage"], "passed MIR", "{name}");
        assert_eq!(plan["packages"][name]["label"], label.as_str());
    }
    check_translations(&plan)?;
    let driver = tempfile::tempdir()?;
    let src = driver.path().join("src");
    fs::create_dir(&src)?;
    fs::write(
        src.join("lib.rs"),
        "mod objects; mod stubs; mod schema; pub fn run(){objects::run(); stubs::run(); schema::run();}",
    )?;
    fs::write(src.join("objects.rs"), SOURCE)?;
    fs::write(src.join("stubs.rs"), PARSER)?;
    fs::write(src.join("schema.rs"), SCHEMA)?;
    let p = graph::Package {
        src,
        edition: "2024".into(),
        deps: BTreeSet::from(["serde_json".into(), "serde_core".into(), SYNTAX.into(), APP.into()]),
        ..Default::default()
    };
    assert!(graph.insert(CLIENT.into(), p).is_none());
    let r = resolve::Resolver::new(&graph)?;
    let caller = "fn main(){text_stub_operations::run()}";
    let expected = format!("{EXPECTED}{PARSER_OUTPUT}{SCHEMA_OUTPUT}");
    rust_graph_client(&graph, &r, CLIENT, caller, expected.as_bytes())?;
    // Reconstruct the Rust dispatch metadata from the captured projection.
    // Replay also requires the entire regenerated provider label to match.
    let order = graph::order(&graph).into_iter().filter(|name| selected.contains(name)).collect::<Vec<_>>();
    ensure!(order.len() == labels.len(), "missing JSON dependency during replay");
    replay_libraries(&root, &graph, &order, &report, &labels, &r)?;
    let (label, _) = emit::generate(&root, CLIENT, &graph[CLIENT], &labels, &r)?;
    native_c_client(&root, &label, caller, expected.as_bytes())
}

#[test]
#[ignore = "locked Mach-O parser and dependencies, Rattle, Bazel and an unproved native client"]
fn json_and_macho_text_stubs() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let scratch = tmp.path();
    let output = scratch.join("reports");
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let flags = ["--release".to_owned()];
    let graph = graph::reach(repo, &[APP.into()], &flags)?.0;
    let targets = [APP.to_owned()];
    let selected = graph::closure(&graph, &targets)?;
    super::super::check_target(repo, scratch, APP, &targets, &flags, &output)?;
    compare_locked(scratch, &output, graph, &selected)
}
