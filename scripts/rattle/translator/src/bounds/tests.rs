use super::*;
use crate::{emit, graph::Graph};

const SOURCE: &str = r#"
pub trait Consume<T>{fn act(self,x:T)->T;}
pub trait Independent<T>:Consume<T>{}
pub trait Walker{type Item;fn drive<C>(self,c:C)->Self::Item where C: Independent<Self::Item>;}
pub struct Pair(pub u64);
impl Walker for Pair{
    type Item=u64;
    fn drive<C>(self,c:C)->Self::Item where C: Consume<u64>{c.act(self.0)}
}
impl Consume<u64> for u64 {fn act(self,x:u64)->u64{self+x}}
impl Independent<u64> for u64 {}
use std::iter::DoubleEndedIterator as Reverse;
pub fn clone_it<I>(mut iter:I) -> Option<I::Item> where I:Reverse<Item:Clone> + ExactSizeIterator{iter.next_back()}
pub fn tail<I:DoubleEndedIterator<Item: Clone>>(mut iter:I)->Option<I::Item>{iter.next_back()}
pub struct Wrapped<I>(pub I);
use std::convert::AsRef as View;
pub fn lengths<T: View<str>>(items: &[T]) -> usize {
    items.iter().map(View::as_ref).map(str::len).sum()
}
pub fn bytes<T>(items: &[T]) -> usize where T: AsRef<[u8]> {
    items.iter().map(AsRef::as_ref).map(|s| s.len()).sum()
}
impl<I> Wrapped<I>
where
    I: DoubleEndedIterator<Item: Clone> + ExactSizeIterator,
{
    pub fn last(mut self)->Option<I::Item>{self.0.next_back()}
}

"#;

fn make(d: &Path, code: &str) -> Result<Graph> {
    let src = d.join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), code)?;
    Ok(Graph::from([("push".into(), Package { src, edition: "2024".into(), ..Default::default() })]))
}

fn exercise(root: &Path, strict: bool) -> Result<()> {
    let d = tempfile::tempdir()?;
    let g = make(d.path(), SOURCE)?;
    let r = Resolver::new(&g)?;
    let p = &g["push"];
    let (label, changes) = emit::generate(root, "push", p, &BTreeMap::new(), &r)?;
    let report =
        changes.iter().find(|c| c["rule"] == "explicit trait bounds").context("missing supertrait adjustment")?;
    assert_eq!(report["sites"].as_array().unwrap().len(), 6);
    assert_eq!(report["rust_mir_sha256"].as_array().unwrap().len(), 2);
    let generated = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    ensure!(generated.contains("C: Independent<Self::Item>{c.act(self.0)}"));
    ensure!(generated.contains("::core::iter::Iterator<Item:Clone> + Reverse + ExactSizeIterator"));
    ensure!(generated.contains("::core::iter::Iterator<Item: Clone> + DoubleEndedIterator"));
    ensure!(generated.contains(".map(<T as View<str>>::as_ref)"));
    ensure!(generated.contains(".map(<T as AsRef<[u8]>>::as_ref)"));
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, SOURCE);
    if strict {
        let driver = d.path().join("main.rs");
        fs::write(
            &driver,
            r#"
use push::{Walker,Pair,clone_it,tail};
fn main(){
    assert_eq!(Pair(7).drive(4u64),11);
    let vals=[3u32,5,9];
    assert_eq!(clone_it(vals.iter()),Some(&9));
    assert_eq!(push::Wrapped(vals.iter()).last(),Some(&9));
    assert_eq!(tail([1u32,4].into_iter()),Some(4));
    assert_eq!(push::lengths(&[String::from("α"), String::from("abc")]),5);
    assert_eq!(push::bytes(&[vec![1u8,2,3],vec![8u8]]),4);
    println!("same producers and consumers");
}
"#,
        )?;
        crate::compare::run_units(root, &[("push".into(), p, &label)], &driver, Default::default(), d.path(), &r)?;
    }
    Ok(())
}

#[test]
fn reconstitutes_only_implied_bounds() -> Result<()> {
    exercise(tempfile::tempdir()?.path(), false)
}

#[test]
#[ignore = "requires installed Rattle and Bazel"]
fn strict_supertraits() -> Result<()> {
    exercise(&crate::staging::workspace()?.0, true)
}

const PAIR: &str = r#"
pub trait Source: Sized { type Output; fn take(self) -> Self::Output; }
pub trait Exact: Source {
    fn split<A,B>(self,a: &mut A, b: &mut B)
    where Self: Exact<Output=(A,B)> { nested::store(self,a,b); }
}
mod nested {
    pub(super) fn store<I,A,B>(x:I, a:&mut A, b:&mut B)
    where I: super::Exact<Output=(A,B)> {
        let (first, second)=x.take();
        *a=first;
        *b=second;
    }
}
pub struct Record(pub u8, pub u32);
impl Source for Record {
    type Output=(u8,u32);
    fn take(self)->Self::Output { (self.0,self.1) }
}
impl Exact for Record {}
"#;

fn split(root: &Path, runtime: bool) -> Result<()> {
    let d = tempfile::tempdir()?;
    let g = make(d.path(), PAIR)?;
    let r = Resolver::new(&g)?;
    let p = &g["push"];
    let (label, edits) = emit::generate(root, "push", p, &BTreeMap::new(), &r)?;
    let report = edits.iter().find(|e| e["rule"] == "forwarded tuple equality").context("missed tuple equality")?;
    assert_eq!(report["sites"][0]["associated_type"], "::Source::Output");
    assert_eq!(report["rust_mir_sha256"].as_array().unwrap().len(), 2);
    let text = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert_eq!(text.matches("crate::__RtBoundForExact<Output=(A,B)>").count(), 2);
    assert!(text.contains("nested::store(self,a,b);"));
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, PAIR);
    if runtime {
        let driver = d.path().join("main.rs");
        fs::write(
            &driver,
            r#"
use push::{Exact, Record};
fn generic<X:Exact<Output=(u8,u32)>>(x:X,a:&mut u8,b:&mut u32){x.split(a,b);}
fn main(){
    let (mut x,mut y)=(0u8,0u32);
    Record(7,1001).split(&mut x,&mut y);
    assert_eq!(x,7);
    assert_eq!(y,1001);
    generic(Record(13,55),&mut x,&mut y);
    println!("{} {}",x,y);
}"#,
        )?;
        crate::compare::unproved_fixture(
            root,
            &label,
            &p.src.join("lib.rs"),
            &driver,
            &["error: not supported yet: a bound or its supertrait is about concrete types, and an impl also meets it"],
        )?;
    }
    Ok(())
}

#[test]
fn forwarded_tuple_keeps_the_original_call() -> Result<()> {
    split(tempfile::tempdir()?.path(), false)
}

#[test]
#[ignore = "requires installed Rattle and Bazel"]
fn forwarded_tuple_runtime_and_proof_limit() -> Result<()> {
    split(&crate::staging::workspace()?.0, true)
}

const BORROW: &str = r#"
pub trait Supply {type Value;}
pub trait Writer {type Item; fn write(self,v:Self::Item);}
pub struct Sink<'a,F:Supply>{pub dest:&'a mut Option<F::Value>}
impl<'scope,G:Supply> Writer for Sink<'scope,G>{
    type Item=G::Value;
    fn write(self,v:G::Value){*self.dest=Some(v);}
}
pub struct Number;
impl Supply for Number{type Value=u32;}
"#;

#[test]
fn implied_lifetime_uses_the_projection_and_impl_arguments() -> Result<()> {
    for (header, expected) in [
        ("impl<'scope,G:Supply> Writer for Sink<'scope,G>", true),
        ("impl<'scope,G> Writer for Sink<'scope,G> where G:Supply,", true),
        ("impl<'scope,G> Writer for Sink<'scope,G> where G:Supply", true),
        ("impl<'scope,G> Writer for Sink<'scope,G> where G:Supply,G::Value:'scope", false),
    ] {
        let code = BORROW.replace("impl<'scope,G:Supply> Writer for Sink<'scope,G>", header);
        let d = tempfile::tempdir()?;
        let g = make(d.path(), &code)?;
        let r = Resolver::new(&g)?;
        let p = &g["push"];
        let (label, edits) = emit::generate(d.path(), "push", p, &BTreeMap::new(), &r)?;
        let report = edits.iter().find(|e| e["rule"] == "implied associated lifetime");
        assert_eq!(report.is_some(), expected);
        if let Some(report) = report {
            assert_eq!(report["sites"][0]["predicate"], "G::Value: 'scope");
            let text = fs::read_to_string(d.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
            assert_eq!(text.matches("G::Value: 'scope").count(), 1);
            assert!(!text.contains("G: 'scope"));
        }
        assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, code);
    }
    Ok(())
}

#[test]
fn implied_lifetime_rejects_test_only_evidence() -> Result<()> {
    let d = tempfile::tempdir()?;
    let code = BORROW.replace("impl<'scope", "#[cfg(not(test))] impl<'scope");
    let g = make(d.path(), &code)?;
    let r = Resolver::new(&g)?;
    let err = emit::generate(d.path(), "push", &g["push"], &BTreeMap::new(), &r).unwrap_err();
    assert!(format!("{err:#}").contains("associated lifetime changes"));
    Ok(())
}

#[test]
#[ignore = "requires installed Rattle and Bazel"]
fn strict_implied_lifetime() -> Result<()> {
    let root = crate::staging::workspace()?.0;
    let d = tempfile::tempdir()?;
    let g = make(d.path(), BORROW)?;
    let r = Resolver::new(&g)?;
    let p = &g["push"];
    let (label, _) = emit::generate(&root, "push", p, &BTreeMap::new(), &r)?;
    let driver = d.path().join("main.rs");
    fs::write(
        &driver,
        r#"
use push::{Writer,Number,Sink};
fn main(){
    let mut slot=None;
    let s:Sink<'_,Number>=Sink{dest:&mut slot};
    s.write(389);
    println!("{}",slot.unwrap());
}"#,
    )?;
    crate::compare::run_units(&root, &[("push".into(), p, &label)], &driver, Default::default(), d.path(), &r)?;
    Ok(())
}

#[test]
fn forwarded_tuple_requires_a_fresh_name_and_matching_equality() -> Result<()> {
    for (src, collision) in [
        (format!("{PAIR}\npub struct __RtBoundForExact;\n"), true),
        (PAIR.replace("where I: super::Exact<Output", "where I: super::Source<Output"), false),
        (
            PAIR.replace("pub trait Source: Sized", "pub trait Source")
                .replace("Self: Exact<Output=(A,B)>", "Self: Sized + Exact<Output=(A,B)>"),
            false,
        ),
    ] {
        let d = tempfile::tempdir()?;
        let g = make(d.path(), &src)?;
        let r = Resolver::new(&g)?;
        let result = emit::generate(d.path(), "push", &g["push"], &BTreeMap::new(), &r);
        if collision {
            assert!(format!("{:#}", result.unwrap_err()).contains("fresh name"));
        } else {
            let (_, edits) = result?;
            assert!(!edits.iter().any(|e| e["rule"] == "forwarded tuple equality"));
        }
    }
    Ok(())
}

#[test]
fn false_friends_and_associated_equalities_remain_unchanged() -> Result<()> {
    let s = "pub trait DoubleEndedIterator {type Item;} pub fn unrelated<I:DoubleEndedIterator<Item: Clone>>(_:I){}
        pub trait AsRef {fn as_ref(&self)->&str;}
        pub fn custom<T:AsRef>(a:&[T])->usize {a.iter().map(AsRef::as_ref).count()}
        pub fn own(a:&[String])->usize {a.iter().map(<String as std::convert::AsRef<str>>::as_ref).count()}
        pub fn same<I: std::iter::DoubleEndedIterator<Item=u32>>(_:I){}";
    let d = tempfile::tempdir()?;
    let g = make(d.path(), s)?;
    let r = Resolver::new(&g)?;
    let (label, edits) = emit::generate(d.path(), "push", &g["push"], &BTreeMap::new(), &r)?;
    assert!(!edits.iter().any(|c| c["rule"] == "explicit trait bounds"));
    assert_eq!(fs::read_to_string(d.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?, s);
    Ok(())
}

#[test]
fn rejects_configuration_dependent_and_shadowed_bindings() -> Result<()> {
    let other = SOURCE
        .replace(
            "pub struct Pair",
            "mod elsewhere {use crate::{Consume,Walker}; pub trait Independent<T>:Consume<T>{}\npub struct Pair",
        )
        .replace("impl Consume<u64>", "} impl Consume<u64>");
    for (code, why) in [
        (other, "Independent"),
        (SOURCE.replace("pub fn tail", "#[cfg(not(test))] pub fn tail"), "changes under cfg(test)"),
    ] {
        let d = tempfile::tempdir()?;
        let g = make(d.path(), &code)?;
        let r = Resolver::new(&g)?;
        let e = emit::generate(d.path(), "push", &g["push"], &BTreeMap::new(), &r).unwrap_err();
        let text = format!("{e:#}");
        ensure!(text.contains(why), "{text}");
    }
    Ok(())
}
