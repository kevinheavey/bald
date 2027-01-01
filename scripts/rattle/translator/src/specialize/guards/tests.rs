use super::*;
use crate::{
    emit,
    graph::{self, Graph},
};

const SOURCE: &str = r#"
#![deny(warnings)]
fn guarded<const PART:bool, const KIND:bool>(big:u64) -> u64 {
    const { assert!(!PART || KIND) }
    if PART { 1 } else if KIND { big } else { u64::from(big as u32) }
}
pub fn regular<const K:bool>(v:u64) -> u64 { guarded::<false,K>(v) }
pub fn special(v:u64) -> u64 { guarded::<true,true>(v) }
#[cfg(test)]
pub fn other(v:u64) -> u64 { guarded::<false,true>(v) }
"#;

fn package(root: &Path, code: &str) -> Result<Package> {
    let src = root.join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), code)?;
    Ok(Package { src, edition: "2024".into(), ..Default::default() })
}

#[test]
fn forwarded_kinds_and_test_only_calls() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let p = package(dir.path(), SOURCE)?;
    let (label, edits) = emit::generate(dir.path(), "policy", &p, &BTreeMap::new(), &r)?;
    let proof = &edits.iter().find(|e| e["rule"] == "closed Boolean assertions").context("no assertions")?["edits"][0];
    assert_eq!(proof["satisfying"], json!([0, 2, 3]));
    assert_eq!(proof["library"].as_array().unwrap().len(), 2);
    assert_eq!(proof["test"].as_array().unwrap().len(), 3);
    let after = fs::read_to_string(dir.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert_eq!(after, SOURCE.replace("const { assert!(!PART || KIND) }", "        assert!(!PART || KIND) ;"));
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, SOURCE);
    Ok(())
}

#[test]
fn fail_closed_for_false_unknown_aliased_or_shadowed_guards() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    for (code, reason) in [
        (SOURCE.replace("false,K", "true,K"), "unproved Boolean guard"),
        (SOURCE.replace("false,true", "true,false"), "unproved Boolean guard"),
        (SOURCE.replace("guarded::<true,true>(v)", "{let call=guarded::<true,true>;call(v)}"), "unsupported call"),
        (SOURCE.replace("#![deny(warnings)]", "macro_rules! assert { ($e:expr) => { () } }"), "standard assertion"),
    ] {
        let p = package(dir.path(), &code)?;
        let file = p.src.join("lib.rs");
        let error = apply(&p.src, std::slice::from_ref(&file), "policy", &p, &r).unwrap_err();
        ensure!(format!("{error:#}").contains(reason), "wrong failure: {error:#}");
        assert_eq!(fs::read_to_string(&file)?, code);
    }
    Ok(())
}

#[test]
#[ignore = "checks the locked application helper with both rustc modes"]
fn locked_script_phdr_guard() -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let name = "bald-layout-script-phdr-expr";
    let flags = ["--release".into()];
    // The helper's dev-only parser shares generated dependencies with
    // Bald. Resolve them in the same selected graph as the release survey.
    let roots = ["bald".into()];
    let (mut g, _) = graph::reach(repo, &roots, &flags)?;
    ensure!(crate::script::collect(repo, &mut g, &roots, false, &flags)?["successful"] == true);
    let p = &g[&graph::root_key(&g, name)?];
    let id = graph::ident(name);
    let r = Resolver::new(&g)?;
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    emit::copy(&p.src, &src)?;
    let edits = crate::specialize::apply(&src, &id, p, &r)?;
    assert_eq!(edits.len(), 1);
    let guard = &edits[0]["edits"][0];
    assert_eq!(guard["helper"], "evaluate_for");
    assert_eq!(guard["satisfying"], json!([0, 2, 3]));
    let before = fs::read_to_string(p.src.join("lib.rs"))?;
    let after = fs::read_to_string(src.join("lib.rs"))?;
    assert_eq!(after, before.replace("const { assert!(!PARTIAL || FLAGS) }", "        assert!(!PARTIAL || FLAGS) ;"));
    Ok(())
}

#[test]
#[ignore = "requires a stock Rattle executable verdict"]
fn strict_boolean_guards() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let p = package(tmp.path(), SOURCE)?;
    let (label, _) = emit::generate(&root, "policy", &p, &BTreeMap::new(), &r)?;
    let client = tmp.path().join("main.rs");
    fs::write(
        &client,
        r#"
fn main() {
    for n in [0, 3, 0x100000005, u64::MAX] {
        let a=policy::regular::<false>(n);
        let b=policy::regular::<true>(n);
        let c=policy::special(n);
        assert_eq!(a,n & 0xffffffff);
        assert_eq!(b,n);
        assert_eq!(c,1);
        println!("{a} {b} {c}");
    }
}
"#,
    )?;
    crate::compare::run_units(&root, &[("policy".into(), &p, &label)], &client, Default::default(), tmp.path(), &r)?;
    let report: Value = serde_json::from_slice(&fs::read(tmp.path().join("comparison.json"))?)?;
    let site = report["client_label"].as_str().context("missing guard client")?;
    let exe = root.join("bazel-bin").join(site.trim_start_matches("//")).join("driver_compare");
    ensure!(
        report["matched"] == true
            && !exe.with_extension("unproved").try_exists()?
            && report["executables"]["rattle"]["sha256"] == crate::reports::digest(&exe.with_extension("verdict"))?,
        "missing strict Boolean guard verdict"
    );
    Ok(())
}
