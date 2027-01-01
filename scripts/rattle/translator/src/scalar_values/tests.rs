//! Exercise a renamed, finite domain, a transitive reader and unrelated
//! constants with the same spelling. No fixture names participate in selection.
use super::*;
use crate::{emit, graph::Graph};
const PROVIDER: &str = r#"
mod inner {
    pub trait Weight {
        const TOTAL: u16;
        const CHANGE: i8;
        fn value() -> u16;
    }
    pub struct End;
    pub struct Step<L>(L);
    impl Weight for End {
        const TOTAL: u16 = 3;
        const CHANGE: i8 = 255_u8 as i8;
        fn value() -> u16 { Self::TOTAL }
    }
    impl<L: Weight> Weight for Step<L> {
        const TOTAL: u16 = (L::TOTAL << 1) | 1;
        const CHANGE: i8 = L::CHANGE << 1;
        fn value() -> u16 { Self::TOTAL }
    }
    pub type Small = Step<End>;
    pub type Large = Step<Small>;
}
pub use inner::{Weight,Small,Large};
#[test] fn own(){ assert_eq!(Small::TOTAL,7); }
"#;
const DOMAIN: &str = r#"
use weights::{Small,Weight,Large};
pub trait Fixed: weights::Weight {}
macro_rules! implement {
    ($($ty:ident),+) => {
        $(impl Fixed for $ty {})+
        #[test]
        fn concrete(){
            use weights::Weight;
            assert_eq!(Small::TOTAL, 7);
            assert_eq!(Large::CHANGE, -4);
        }
    }
}
implement!(Small,Large);
pub const fn sum<S:Fixed>() -> u16 { S::TOTAL + Large::TOTAL }
pub const SIGN:i8 = Small::CHANGE;
pub struct Other;
impl Other { pub const TOTAL:u16 = 401; }
pub fn unchanged() -> u16 { Other::TOTAL }
"#;
const READER: &str = r#"
pub const fn inspect<X:bounds::Fixed>() -> (u16,i8) {
    (bounds::sum::<X>(), X::CHANGE)
}
"#;
const DRIVER: &str = r#"
fn main(){
    use weights::{Small,Large,Weight};
    const PAIR:(u16,i8)=reporter::inspect::<Large>();
    assert_eq!(PAIR,(30,-4));
    assert_eq!(bounds::SIGN,-2);
    assert_eq!(bounds::unchanged(),401);
    const DIRECT:u16=Small::TOTAL;
    assert_eq!(DIRECT,7);
    assert_eq!(Small::value(),7);
    assert_eq!(Large::value(),15);
    println!("{} {}",PAIR.0,PAIR.1);
}
"#;

fn graph(dir: &Path) -> Result<Graph> {
    let mut g = Graph::new();
    for (name, body, dep) in
        [("weights", PROVIDER, None), ("bounds", DOMAIN, Some("weights")), ("reporter", READER, Some("bounds"))]
    {
        let src = dir.join(name);
        fs::create_dir(&src)?;
        fs::write(src.join("lib.rs"), body)?;
        g.insert(
            name.into(),
            Package {
                src,
                edition: "2024".into(),
                deps: dep.into_iter().map(str::to_owned).collect(),
                profile: json!({"debug_assertions":false,"overflow_checks":false}),
                ..Default::default()
            },
        );
    }
    Ok(g)
}
fn packages(g: &Graph, root: &Path, r: &Resolver<'_>) -> Result<BTreeMap<String, String>> {
    let mut labels = BTreeMap::new();
    for name in ["weights", "bounds", "reporter"] {
        let (label, changes) = emit::generate(root, name, &g[name], &labels, r)?;
        let v =
            changes.iter().find(|v| v["rule"] == "recursive integer constants").context("missing integer evidence")?;
        let text = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
        match name {
            "weights" => {
                assert_eq!(v["fields"].as_object().unwrap().len(), 2);
                assert!(text.contains("#[inline(always)] fn __bald_integer_"));
                assert!(text.contains("#[test] fn own()"));
                assert_eq!(fs::read_to_string(g[name].src.join("lib.rs"))?, PROVIDER);
            }
            "bounds" => {
                assert_eq!(v["client_checks"], json!({"cells":4,"library_reads":3,"test_reads":5}));
                assert!(text.contains("pub const SIGN:i8 = Small::CHANGE;"));
                assert!(text.contains("pub const TOTAL:u16 = 401;"));
                assert!(text.contains("const CHANGE: i8 = -4_i8;"));
                assert!(!text.contains("use weights::Weight;"));
                assert_eq!(fs::read_to_string(g[name].src.join("lib.rs"))?, DOMAIN);
            }
            _ => {
                assert_eq!(v["client_checks"], json!({"cells":0,"library_reads":1,"test_reads":1}));
                assert_eq!(text, READER);
            }
        }
        labels.insert(name.to_owned(), label);
    }
    Ok(labels)
}
#[test]
fn finite_values_and_reader_identity() -> Result<()> {
    let d = tempfile::tempdir()?;
    let g = graph(d.path())?;
    let r = Resolver::new(&g)?;
    packages(&g, d.path(), &r)?;
    Ok(())
}

#[test]
fn reject_open_or_test_dependent_domains() -> Result<()> {
    for (body, reason) in [
        ("pub fn read<X:weights::Weight>() -> u16 { X::TOTAL }", "no finite integer domain"),
        (
            "pub trait Fixed:weights::Weight {} impl Fixed for weights::Small {} #[cfg(test)] impl Fixed for weights::Large {} pub fn read<X:Fixed>() -> u16{X::TOTAL}",
            "integer domains differ",
        ),
        (
            "pub trait Fixed:weights::Weight {} impl<T:weights::Weight> Fixed for T {} pub fn read<X:Fixed>() -> u16{X::TOTAL}",
            "no finite integer domain",
        ),
    ] {
        let d = tempfile::tempdir()?;
        let g = graph(d.path())?;
        fs::write(g["bounds"].src.join("lib.rs"), body)?;
        let r = Resolver::new(&g)?;
        let (label, _) = emit::generate(d.path(), "weights", &g["weights"], &BTreeMap::new(), &r)?;
        let labels = BTreeMap::from([("weights".to_owned(), label)]);
        let e = emit::generate(d.path(), "bounds", &g["bounds"], &labels, &r).unwrap_err();
        ensure!(format!("{e:#}").contains(reason), "{e:#}");
        assert_eq!(fs::read_to_string(g["bounds"].src.join("lib.rs"))?, body);
    }
    Ok(())
}

#[test]
fn refuse_unchecked_formula_and_production_expression() -> Result<()> {
    for (body, reason) in [
        (
            PROVIDER.replace("const TOTAL: u16 = 3;", "const TOTAL: u16 = u16::from_be(3);"),
            "unsupported integer calculation",
        ),
        (format!("{PROVIDER}\npub fn extra() -> u16 {{ 1 + Small::TOTAL }}"), "expected an integer formula"),
        (
            PROVIDER
                .replace("const TOTAL: u16 = 3;", "const TOTAL: u16 = Self::CHANGE as u16;")
                .replace("L::CHANGE << 1;", "Self::TOTAL as i8;"),
            "cyclic integer calculation",
        ),
    ] {
        let d = tempfile::tempdir()?;
        let g = graph(d.path())?;
        let p = &g["weights"];
        fs::write(p.src.join("lib.rs"), &body)?;
        let r = Resolver::new(&g)?;
        let a = r.discover_mode("weights", p, &p.src, false)?;
        let b = r.discover_mode("weights", p, &p.src, true)?;
        let err = provider::plan(&p.src, &a, &b, &mut Edits::default()).unwrap_err();
        ensure!(format!("{err:#}").contains(reason), "{err:#}");
        assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, body);
    }
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn linked_integer_provider_domain_and_reader() -> Result<()> {
    let d = tempfile::tempdir()?;
    let mut g = graph(d.path())?;
    for name in ["weights", "bounds"] {
        g.get_mut(name).unwrap().test = true;
    }
    let r = Resolver::new(&g)?;
    let (root, _) = crate::staging::workspace()?;
    let labels = packages(&g, &root, &r)?;
    let client = d.path().join("client.rs");
    fs::write(&client, DRIVER)?;
    let units = ["weights", "bounds", "reporter"].map(|n| (n.to_string(), &g[n], labels[n].as_str()));
    let options = crate::compare::Options { application: Some(d.path().to_owned()), ..Default::default() };
    crate::compare::run_units(&root, &units, &client, options, d.path(), &r)?;
    let report: Value = serde_json::from_slice(&fs::read(d.path().join("comparison.json"))?)?;
    assert_eq!(report["scalar_values"]["checked"]["library_reads"], 1);
    let status = std::process::Command::new("bazel")
        .current_dir(&root)
        .args(["test", "--jobs=2", &format!("{}:check", labels["bounds"]), &format!("{}:check", labels["weights"])])
        .status()?;
    ensure!(status.success(), "finite domain tests failed");
    for (name, case) in [("weights", "own"), ("bounds", "concrete")] {
        let log = fs::read_to_string(
            root.join("bazel-testlogs").join(labels[name].trim_start_matches("//")).join("check/test.log"),
        )?;
        ensure!(log.contains(case) && log.contains("1 passed, 0 failed"), "missing {case} in {log}");
    }
    Ok(())
}
