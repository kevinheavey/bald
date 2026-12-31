use super::*;
use crate::{emit, graph::Graph};

const LIB: &str = r#"pub trait Judge<T> { type Key; }
pub trait Pick<T, K> { type Output; fn pick(self, other:T)->Self::Output; }
pub trait Join<T> { type Result; fn join(self, right:T)->Self::Result;
    fn second(self, right:T)->Self::Result;
    fn explicit(self, right:T)->Self::Result; }
pub struct Holder<X>(pub X);
pub struct Left;
pub struct Right;
pub type Order<A, B> = <A as Judge<B>>::Key;
pub type Picked<A,B,K> = <A as Pick<B,K>>::Output;
impl<X,T> Join<T> for Holder<X> where
    Holder<X>: Judge<T> + Pick<T,Order<Holder<X>,T>> {
    type Result = Picked<Holder<X>, T, Order<Holder<X>,T>>;
    fn join(self, right:T)->Self::Result {
        self.pick(right)
    }
    fn second(self, right:T)->Self::Result {
        self.pick(right,)
    }
    fn explicit(self, right:T)->Self::Result {
        <Self as Pick<T,Order<Holder<X>,T>>>::pick(self, right)
    }
}
impl Judge<u32> for Holder<u32> { type Key=Right; }
impl Judge<u16> for Holder<u32> { type Key=Left; }
impl<X,T> Pick<T,Left> for Holder<X> {
    type Output=X;
    fn pick(self,_:T)->X{ self.0 }
}
impl<X,T> Pick<T,Right> for Holder<X> {
    type Output=T;
    fn pick(self,b:T)->T{ b }
}
pub fn run(a:u32,b:u32)->u32{Holder(a).join(b)}
pub fn swap(a:u32,b:u16)->u32{Holder(a).second(b)}
"#;

fn setup(dir: &Path, code: &str) -> Result<Graph> {
    let src = dir.join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), code)?;
    Ok(Graph::from([("choice".into(), Package { src, edition: "2024".into(), ..Default::default() })]))
}
fn exercise(root: &Path, native: bool) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = setup(tmp.path(), LIB)?;
    let p = &g["choice"];
    let r = Resolver::new(&g)?;
    let (label, edits) = emit::generate(root, "choice", p, &BTreeMap::new(), &r)?;
    let edit = edits
        .iter()
        .find(|e| e["rule"] == "explicit projected trait arguments")
        .context("expected two projected calls")?;
    assert_eq!(edit["sites"].as_array().unwrap().len(), 2);
    assert_eq!(edit["rust_mir_sha256"].as_array().unwrap().len(), 2);
    let file = root.join(label.trim_start_matches("//")).join("src/lib.rs");
    let src = fs::read_to_string(file)?;
    assert_eq!(src.matches("<Self as Pick<T,Order<Holder<X>,T>>>::pick(self, right)").count(), 3);
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, LIB);
    if native {
        let main = tmp.path().join("main.rs");
        fs::write(
            &main,
            r#"
use choice::{Holder,Join};
fn main(){
    assert_eq!(choice::run(17,3),3);
    assert_eq!(choice::swap(17,3),17);
    assert_eq!(Holder(5u32).second(29u32),29);
    assert_eq!(Holder(5u32).join(29u16),5);
    assert_eq!(Holder(7u32).explicit(11u16),7);
    println!("{} {}",choice::run(1,23),choice::swap(37,2));
}
"#,
        )?;
        crate::compare::run_units(root, &[("choice".into(), p, &label)], &main, Default::default(), tmp.path(), &r)?;
    }
    Ok(())
}

#[test]
fn projected_argument_and_existing_qualification() -> Result<()> {
    exercise(tempfile::tempdir()?.path(), false)
}
#[test]
#[ignore = "requires Rattle and Bazel"]
fn both_implementations() -> Result<()> {
    exercise(&crate::staging::workspace()?.0, true)
}

#[test]
fn reject_wrong_target_missing_call_and_different_cfg() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = setup(tmp.path(), LIB)?;
    let p = &g["choice"];
    let r = Resolver::new(&g)?;
    let copied = tempfile::tempdir()?;
    let src = copied.path();
    fs::write(src.join("lib.rs"), LIB)?;
    let lib = calls(src, &r.discover_mode("choice", p, src, false)?, "inferred")?;
    let mut tests = calls(src, &r.discover_mode("choice", p, src, true)?, "inferred")?;
    assert_eq!(lib.len(), 2);
    let key = lib.keys().next().unwrap().clone();
    tests.get_mut(&key).unwrap().declarations[1].1 += 1;
    assert!(stage(src, &lib, &tests).is_err());
    assert_eq!(fs::read_to_string(src.join("lib.rs"))?, LIB);
    tests.get_mut(&key).unwrap().declarations[1].1 -= 1;
    let (_, mut expected) = stage(src, &lib, &tests)?;
    let rows = r.discover_mode("choice", p, src, false)?;
    verify(src, &rows, false, &expected)?;
    assert!(verify(src, "", false, &expected).is_err());
    expected.get_mut(&key).unwrap().1[0].push('X');
    assert!(verify(src, &rows, false, &expected).is_err());
    verify(src, &r.discover_mode("choice", p, src, true)?, true, &expected)?;
    Ok(())
}

#[test]
fn does_not_qualify_other_constraints_or_indirect_calls() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let code = LIB
        .replace("self.pick(right)", "{ let value=right; self.pick(value) }")
        .replace("self.pick(right,)", "(self).pick({right})");
    let g = setup(tmp.path(), &code)?;
    let p = &g["choice"];
    let r = Resolver::new(&g)?;
    assert!(!candidate(&r.discover("choice", p, &p.src)?));
    for bound in ["Bound<T>", "?Bound<T,U>", "Bound<'a, U>", "Bound<T,Item=U>", "Bound<T, foo!()>"] {
        assert!(qualify(bound, "self.pick(value)").is_err());
    }
    for expr in [
        "other.pick(value)",
        "self.pick::<usize>(n)",
        "self.pick(&n)",
        "self.pick(helper())",
        "self.pick(a,b)",
        "self.pick(/* block */ n)",
    ] {
        assert!(qualify("Bound<T,Key<T>>", expr).is_err());
    }
    Ok(())
}
