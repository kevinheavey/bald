use super::*;
use crate::{emit, graph::Graph};

const TEMPLATE: &str = r#"
trait Width { const CELL:usize; }
struct Tiny;
struct Large;
impl Width for Tiny { const CELL:usize=2; }
impl Width for Large { const CELL:usize=31; }
struct Block<T>(T);
impl<T:Width> Block<T>{
    /// Amount consumed at each step.
    const ADVANCE_BY: usize = 3 * T::CELL;
    fn fits(n:usize)->bool {
        n >= Self::ADVANCE_BY
    }
}
pub fn fit(n:usize)->(bool,bool){ (Block::<Tiny>::fits(n),Block::<Large>::fits(n)) }
"#;

fn setup(root: &Path) -> Result<Package> {
    let src = root.join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), TEMPLATE)?;
    Ok(Package {
        src,
        edition: "2024".into(),
        profile: json!({"debug_assertions":false,"overflow_checks":false}),
        ..Default::default()
    })
}

#[test]
fn rechecks_comparisons_and_pointer_steps() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let p = setup(root)?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let extra =
        "unsafe fn skip(cur:*const u8)->*const u8 { unsafe { cur.add(Self::ADVANCE_BY).sub(Self::ADVANCE_BY) } }";
    let input = TEMPLATE.replace("    fn fits", &format!("    {extra}\n    fn fits"));
    fs::write(p.src.join("lib.rs"), &input)?;
    let (label, changes) = emit::generate(root, "chunks", &p, &BTreeMap::new(), &r)?;
    let report = changes.iter().find(|r| r["rule"] == "scaled generic widths").context("expected scaled width")?;
    let site = &report["sites"][0];
    assert_eq!(site["factor"], 3);
    assert_eq!(site["calls"].as_array().unwrap().len(), 3);
    let text = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(text.contains("#[inline(always)] const fn __sc0() -> usize { 3 * T::CELL }"));
    assert_eq!(text.matches("Self::__sc0()").count(), 3);
    assert_eq!(text.lines().count(), input.lines().count());
    Ok(())
}

#[test]
fn no_changes_when_the_product_or_uses_are_not_closed() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let p = setup(root)?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let generate = |input: &str| {
        fs::write(p.src.join("lib.rs"), input)?;
        emit::generate(root, "chunks", &p, &BTreeMap::new(), &r)
    };
    for input in [
        TEMPLATE.replace("trait Width", "pub trait Width"),
        TEMPLATE.replace("n >= Self::ADVANCE_BY", "&n >= &Self::ADVANCE_BY"),
        TEMPLATE.replace("    const ADVANCE_BY", "    pub const ADVANCE_BY"),
        TEMPLATE.replace(
            "struct Block",
            "struct Excess;\nimpl Width for Excess {const CELL:usize=usize::MAX;}\nstruct Block",
        ),
        TEMPLATE.replace(
            "struct Block",
            "struct Extra<U>(U);\nimpl<U> Width for Extra<U>{const CELL:usize=10;}\nstruct Block",
        ),
    ] {
        let (label, changes) = generate(&input)?;
        assert!(!changes.iter().any(|e| e["rule"] == "scaled generic widths"));
        assert_eq!(fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?, input);
    }
    let more = "struct New;\n#[cfg(test)] impl Width for New {const CELL:usize=11;}";
    for (code, message) in [
        (format!("{TEMPLATE}\n{more}"), "cfg(test)"),
        (format!("{TEMPLATE}\nfn __sc0() {{}}"), "collision"),
        (TEMPLATE.replace("3 * T::CELL", "3 /* keep */ * T::CELL"), "observable"),
    ] {
        let err = generate(&code).unwrap_err();
        assert!(format!("{err:#}").contains(message), "{err:#}");
    }
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn concrete_thresholds_on_both_compilers() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = setup(tmp.path())?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let (root, _) = crate::staging::workspace()?;
    let (label, changes) = emit::generate(&root, "chunks", &p, &BTreeMap::new(), &r)?;
    assert!(changes.iter().any(|e| e["rule"] == "scaled generic widths"));
    let main = tmp.path().join("client.rs");
    fs::write(
        &main,
        r#"
fn main(){
    for n in 0..101usize {
        let (a,b)=chunks::fit(n);
        assert_eq!(a,n>=6);
        assert_eq!(b,n>=93);
    }
    println!("101 widths");
}"#,
    )?;
    crate::compare::run_units(&root, &[("chunks".into(), &p, &label)], &main, Default::default(), tmp.path(), &r)
}
