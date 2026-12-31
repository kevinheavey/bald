use super::*;
use crate::{emit, graph::Graph};

const SOURCE: &str = r#"
mod params {
    trait Base { const LIMBS:u32; }
    trait Spec: Base {
        const OFFSET:i32 = Self::LIMBS as i32 - 2;
        const BITS:i32 = 1 << Self::OFFSET;
        const SIGNED:i32 = -Self::BITS;
    }
    struct Narrow;
    struct Wide;
    impl Narrow { const LIMBS:u32 = 9; const BITS:i32=42; }
    impl Base for Narrow { const LIMBS:u32 = 4; }
    impl Base for Wide { const LIMBS:u32 = 6; }
    impl Spec for Narrow {}
    impl Spec for Wide { const BITS:i32 = 14; }
    pub fn values() -> (i32,i32,i32,i32) {
        (<Narrow as Spec>::SIGNED,<Wide as Spec>::SIGNED,Narrow::BITS,Narrow::LIMBS as i32)
    }
}
pub fn read() -> (i32,i32,i32,i32) { params::values() }
"#;

fn input(root: &Path) -> Result<Package> {
    let src = root.join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), SOURCE)?;
    Ok(Package { src, edition: "2021".into(), ..Default::default() })
}

#[test]
fn shadowed_constants_and_explicit_overrides() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = input(tmp.path())?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let (label, changes) = emit::generate(tmp.path(), "numbers", &p, &BTreeMap::new(), &r)?;
    let evidence = changes.iter().find(|v| v["rule"] == "private integer defaults").context("no integer defaults")?;
    let sites = evidence["sites"].as_array().unwrap();
    assert_eq!(sites.len(), 3);
    assert_eq!(sites[0]["expression"], "<Self as crate::params::Base>::LIMBS as i32 - 2");
    assert_eq!(sites[2]["expression"], "-<Self as crate::params::Spec>::BITS");
    let bits = sites[1]["instances"].as_array().unwrap();
    assert_eq!(bits.len(), 2);
    assert!(bits.iter().any(|v| v["value_bits"] == "14" && v["inherited"] == false));
    assert!(bits.iter().any(|v| v["value_bits"] == "4" && v["inherited"] == true));
    let text = fs::read_to_string(tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert_eq!(text.matches("const BITS:i32 = 14;").count(), 1);
    assert_eq!(text.matches("const SIGNED: i32 = -<Self as crate::params::Spec>::BITS;").count(), 2);
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, SOURCE);
    Ok(())
}

#[test]
fn public_and_open_or_conditional_impl_sets() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = input(tmp.path())?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let s = "trait P{ const X:i32; const Y:i32=Self::X+1; }";
    for code in [
        format!("pub {s} impl P for i32{{const X:i32 = 5;}}"),
        format!("{s} impl<T> P for T{{const X:i32 = 5;}}"),
        format!("{s} impl P for u32{{const X:i32 = 5;const Y:i32=9;}}"),
    ] {
        fs::write(p.src.join("lib.rs"), code)?;
        let rows = r.discover("numbers", &p, &p.src)?;
        assert!(plan(&p.src, &rows)?.is_empty());
    }
    let conditional = format!("{s} impl P for i32{{const X:i32=5;}} #[cfg(test)] impl P for u32{{const X:i32=6;}}");
    fs::write(p.src.join("lib.rs"), &conditional)?;
    let rows = r.discover("numbers", &p, &p.src)?;
    let err = apply(&p.src, "numbers", &p, &r, &rows).unwrap_err();
    ensure!(format!("{err:#}").contains("different integer implementations"), "{err:#}");
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, conditional);
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn strict_shadowed_defaults() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = input(tmp.path())?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let (root, _) = crate::staging::workspace()?;
    let (label, _) = emit::generate(&root, "numbers", &p, &BTreeMap::new(), &r)?;
    let client = tmp.path().join("client.rs");
    fs::write(
        &client,
        r#"fn main(){
        let (a,b,c,d)=numbers::read();
        assert_eq!((a,b,c,d),(-4,-14,42,9));
        println!("{a} {b} {c} {d}");
    }"#,
    )?;
    crate::compare::run_units(&root, &[("numbers".into(), &p, &label)], &client, Default::default(), tmp.path(), &r)
}
