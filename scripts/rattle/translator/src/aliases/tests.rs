use super::*;
use crate::{emit, graph::Graph};

const LIB: &str = r#"
pub struct Value(pub u32);
pub fn successor(x:Value)->u32{x.0+1}
"#;
const USES: &str = r#"
pub use shapes;
pub mod nested {
    use shapes::Value;
    pub fn plus(x:u32)->u32 { ::shapes::successor(Value(x)) }
}
pub fn through(x:u32)->u32 { nested::plus(spare::predecessor(x)) }
pub const LITERAL:&str="pub use shapes; ::spare";
#[cfg(test)]
mod tests {
    use shapes::Value;
    #[test] fn in_both_crates(){assert_eq!(::shapes::successor(Value(6)),super::through(7));}
}
"#;
fn example(root: &Path) -> Result<Graph> {
    let mut g = Graph::new();
    for (name, text) in [("box-item", LIB), ("arithmetic_step", "pub fn predecessor(x:u32)->u32{x-1}"), ("both", USES)]
    {
        let src = root.join(name).join("src");
        fs::create_dir_all(&src)?;
        fs::write(src.join("lib.rs"), text)?;
        g.insert(name.into(), Package { src, edition: "2024".into(), ..Default::default() });
    }
    let both = g.get_mut("both").unwrap();
    both.deps = BTreeSet::from(["box-item".into(), "arithmetic_step".into()]);
    both.aliases = BTreeMap::from([("box-item".into(), "shapes".into()), ("arithmetic_step".into(), "spare".into())]);
    Ok(g)
}

#[test]
fn uses_typed_edges_and_preserves_the_reexport() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let g = example(dir.path())?;
    let p = &g["both"];
    let r = Resolver::new(&g)?;
    let original = p.src.join("lib.rs");
    let staged = dir.path().join("staged");
    emit::copy(&p.src, &staged)?;
    let claim = apply(&staged, "both", p, &r)?;
    let text = fs::read_to_string(staged.join("lib.rs"))?;
    let expected = format!(
        "{}extern crate arithmetic_step as spare;\n",
        USES.replacen("pub use shapes;", "pub extern crate box_item as shapes;", 1)
    );
    assert_eq!(text, expected);
    assert_eq!(fs::read_to_string(original)?, USES);
    assert_eq!(
        claim["declarations"],
        json!([
            {"target":"arithmetic_step","alias":"spare","reexport":false},
            {"target":"box_item","alias":"shapes","reexport":true}
        ])
    );
    for mode in ["library", "test"] {
        assert_eq!(claim["checked"][mode]["input_count"], 1);
        assert_eq!(claim["checked"][mode]["namespaces_sha256"].as_str().unwrap().len(), 64);
    }
    Ok(())
}

#[test]
fn reject_ambiguous_edges_and_unchecked_expansions() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let g = example(dir.path())?;
    let p = &g["both"];
    for bad in [
        "#[cfg(test)] pub use shapes;",
        "use shapes;",
        "pub use ::shapes;",
        "pub use shapes;pub use shapes;",
        "pub use /* doc */ shapes;",
    ] {
        assert!(plan(bad, "both", p).is_err(), "{bad}");
    }
    for bad in ["core", "_", "bad text", "shapes", "box_item", "both", "rt_command", "r#other"] {
        let mut u = p.clone();
        u.aliases.insert("arithmetic_step".into(), bad.into());
        assert!(plan(USES, "both", &u).is_err(), "{bad}");
    }
    let d = plan(USES, "both", p)?;
    let expanded = "pub extern crate box_item as shapes;\nextern crate arithmetic_step as spare;\n";
    assert_eq!(restore(expanded.to_string(), &d)?, "pub use shapes;\n");
    assert!(restore(expanded.repeat(2), &d).is_err());
    assert!(restore(expanded.replace("box_item", "elsewhere"), &d).is_err());
    let before = "dependency\tbox_item\tbox\ndependency\tarithmetic_step\tstep\nroot\tshapes\tpub\tbox_item\tbox\nbindings-complete\n";
    let after = before.replace("bindings-complete", "root\tspare\tcrate\tarithmetic_step\tstep\nbindings-complete");
    assert_eq!(bindings(before, &d, false)?, bindings(&after, &d, true)?);
    for wrong in [
        after.replace("pub", "crate"),
        after.replace("shapes", "types"),
        after.replace("step\nbindings", "bad\nbindings"),
        after.replace("root\tshapes", "dependency\tbox_item\tother\nroot\tshapes"),
        after.replace("bindings-complete", ""),
    ] {
        assert!(bindings(&wrong, &d, true).is_err(), "{wrong}");
    }
    assert!(bindings(&after, &d, false).is_err());
    assert!(bindings(before, &d, true).is_err());
    Ok(())
}

#[test]
#[ignore = "uses the pinned Rattle workspace and Bazel"]
fn consumer_uses_both_dependency_spellings() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let g = example(dir.path())?;
    let r = Resolver::new(&g)?;
    let (root, _) = crate::staging::workspace()?;
    let names = ["box-item", "arithmetic_step", "both"];
    let mut labels = BTreeMap::new();
    for name in names {
        let (label, edits) = emit::generate(&root, name, &g[name], &labels, &r)?;
        if name == "both" {
            assert!(edits.iter().any(|e| e["rule"] == "dependency aliases"));
        }
        labels.insert(name.to_owned(), label);
    }
    let driver = dir.path().join("consumer.rs");
    fs::write(
        &driver,
        r#"fn main(){
        let x=both::shapes::Value(41);
        assert_eq!(both::shapes::successor(x),42);
        assert_eq!(both::through(42),42);
        assert_eq!(both::LITERAL,"pub use shapes; ::spare");
        println!("{}",both::nested::plus(41));
    }"#,
    )?;
    let units = names.map(|n| (ident(n), &g[n], labels[n].as_str()));
    crate::compare::run_units(&root, &units, &driver, Default::default(), dir.path(), &r)?;
    Ok(())
}

#[test]
#[ignore = "checks Cargo's renamed public re-export using the locked release dependency graph"]
fn locked_renamed_dependency() -> Result<()> {
    use crate::graph;
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let flags = ["--release", "--lib"].map(String::from);
    let roots = [String::from("digest")];
    let mut g = graph::load(repo, &roots, false, &flags)?;
    let selected = graph::closure(&g, &roots)?;
    g.retain(|k, _| selected.contains(k));
    let id = "digest";
    let p = &g[id];
    assert!(p.blockers.is_empty(), "{:?}", p.blockers);
    assert_eq!(p.aliases, BTreeMap::from([("crypto_common".into(), "common".into())]));
    assert!(p.deps.contains("crypto_common") && !p.deps.contains("common"));
    let temp = tempfile::tempdir()?;
    let src = temp.path().join("src");
    let r = Resolver::new(&g)?;
    emit::prepare(&src, id, p, &r)?;
    let original = fs::read_to_string(src.join("lib.rs"))?;
    let report = apply(&src, id, p, &r)?;
    assert_eq!(report["declarations"], json!([{"target":"crypto_common","alias":"common","reexport":true}]));
    let after = fs::read_to_string(src.join("lib.rs"))?;
    assert!(after.contains("pub extern crate crypto_common as common;"));
    assert_eq!(original, after.replace("pub extern crate crypto_common as common;", "pub use common;"));
    Ok(())
}
