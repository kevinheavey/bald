use super::*;
use crate::{emit, graph::Graph};

const SOURCE: &str = r#"
use std::marker::PhantomData;
trait Groups<X>: Sized {
    fn blocks(self, keep:&impl Fn(&X,&X)->bool)->impl Iterator<Item=Self>;
    fn marker(&self)->usize{7}
}
impl<Y> Groups<Y> for &[Y] {
    fn blocks(self, keep:&impl Fn(&Y,&Y)->bool)->impl Iterator<Item=Self>{self.chunk_by(keep)}
}
impl<Z> Groups<Z> for &mut [Z] {
    fn blocks(self, keep:&impl Fn(&Z,&Z)->bool)->impl Iterator<Item=Self>{self.chunk_by_mut(keep)}
}
struct Work<'a,E,S,F>{slice:S,pred:&'a F, t:PhantomData<fn(&E)>}
trait Count {fn run(self)->usize;}
impl<E,S,F> Count for Work<'_,E,S,F> where S:Groups<E>, F:Fn(&E,&E)->bool {
    fn run(self)->usize{
        let marker=self.slice.marker();
        marker+self.slice.blocks(self.pred).count()
    }
}
fn same(a:&u32,b:&u32)->bool{a==b}
pub fn groups(a:&[u32])->usize{Work::<u32,_,_>{slice:a,pred:&same,t:PhantomData}.run()}
pub fn groups_mut(a:&mut [u32])->usize{Work::<u32,_,_>{slice:a,pred:&same,t:PhantomData}.run()}
"#;

fn make(d: &Path, code: &str) -> Result<Graph> {
    let src = d.join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), code)?;
    Ok(Graph::from([("grouping".into(), Package { src, edition: "2024".into(), ..Default::default() })]))
}

fn exercise(root: &Path, strict: bool) -> Result<()> {
    let d = tempfile::tempdir()?;
    let g = make(d.path(), SOURCE)?;
    let r = Resolver::new(&g)?;
    let p = &g["grouping"];
    let (label, changes) = emit::generate(root, "grouping", p, &BTreeMap::new(), &r)?;
    let report = changes.iter().find(|c| c["rule"] == "private iterator predicate").context("missing predicate")?;
    assert_eq!(report["sites"][0]["trait"], "::Groups");
    assert_eq!(report["sites"][0]["arity"], 2);
    assert_eq!(report["sites"][0]["implementations"].as_object().unwrap().len(), 2);
    assert_eq!(report["sites"][0]["consumers"][0]["predicate"], "F");
    assert_eq!(report["rust_mir_sha256"].as_array().unwrap().len(), 2);
    let transformed = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert_eq!(transformed.matches("keep:&__RtPredicate").count(), 3);
    assert!(transformed.contains("impl<Z, __RtPredicate: Fn(&Z,&Z)->bool> Groups<Z, __RtPredicate>"));
    assert!(transformed.contains("where S:Groups<E, F>, F:Fn(&E,&E)->bool"));
    assert!(transformed.contains("marker+self.slice.blocks(self.pred).count()"));
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, SOURCE);
    if strict {
        let driver = d.path().join("main.rs");
        fs::write(
            &driver,
            r#"
use grouping::{groups,groups_mut};
fn main(){
    let mut input=[5u32,5,8,5,5,6,6];
    assert_eq!(groups(&[]),7);
    assert_eq!(groups(&input[..2]),8);
    assert_eq!(groups(&input),11);
    assert_eq!(groups_mut(&mut input),11);
    println!("{} {}",groups(&input[3..]),groups_mut(&mut input[..4]));
}"#,
        )?;
        crate::compare::run_units(root, &[("grouping".into(), p, &label)], &driver, Default::default(), d.path(), &r)?;
    }
    Ok(())
}

#[test]
fn keeps_the_iterator_and_both_slice_bodies() -> Result<()> {
    exercise(tempfile::tempdir()?.path(), false)
}

#[test]
#[ignore = "requires installed Rattle and Bazel"]
fn strict_iterator() -> Result<()> {
    exercise(&crate::staging::workspace()?.0, true)
}

#[test]
fn ambiguous_or_hidden_uses_are_blocked() -> Result<()> {
    for (source, why) in [
        (format!("{SOURCE}\npub struct __RtPredicate;\n"), "name already in use"),
        (SOURCE.replace(".blocks(self.pred)", ".blocks(&|_,_|true)"), "unsupported consumer"),
        (
            SOURCE.replace("self.slice.blocks(self.pred)", "Groups::blocks(self.slice,self.pred)"),
            "unsupported consumer",
        ),
        (
            SOURCE
                .replace("impl<Z>", "#[cfg(not(test))] impl<Z>")
                .replace("pub fn groups_mut", "#[cfg(not(test))] pub fn groups_mut"),
            "changes under cfg(test)",
        ),
    ] {
        let d = tempfile::tempdir()?;
        let g = make(d.path(), &source)?;
        let r = Resolver::new(&g)?;
        let p = &g["grouping"];
        let err = emit::generate(d.path(), "grouping", p, &BTreeMap::new(), &r).unwrap_err();
        ensure!(format!("{err:#}").contains(why), "{why}: {err:#}");
        assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, source);
    }
    Ok(())
}

#[test]
fn skips_public_traits() -> Result<()> {
    let d = tempfile::tempdir()?;
    let g = make(d.path(), &SOURCE.replace("trait Groups", "pub trait Groups"))?;
    let r = Resolver::new(&g)?;
    let p = &g["grouping"];
    assert!(!candidate(&r.discover_mode("grouping", p, &p.src, false)?));
    Ok(())
}

#[test]
fn different_calls_or_side_effects_do_not_compare_equal() -> Result<()> {
    let d = tempfile::tempdir()?;
    let g = make(d.path(), SOURCE)?;
    let r = Resolver::new(&g)?;
    let p = &g["grouping"];
    let mir = || r.qualified_mir("grouping", p, &p.src, false);
    let before = mir()?;
    let facts = plan(&p.src, &r.discover_mode("grouping", p, &p.src, false)?, false)?;
    let (_, types) = syntax::stage(&p.src, &facts)?;
    let after = mir()?;
    verify::compare(&before, &after, &facts, &types)?;
    for (original, other) in
        [("::marker(", "::different("), ("::blocks(", "::other("), ("const 7_usize", "const 9_usize")]
    {
        let bad = after.replace(original, other);
        assert!(bad != after, "missing test term {original}");
        assert!(verify::compare(&before, &bad, &facts, &types).is_err());
    }
    Ok(())
}
