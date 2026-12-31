use super::*;

const IDS: &str = r#"
#[derive(Clone,Copy)]
pub struct Key(pub u32);
#[derive(Clone,Copy)]
pub struct Left(pub Key);
#[derive(Clone,Copy)]
pub struct Right(pub Key);
impl<T> core::ops::Index<Key> for [T] {
    type Output = T;
    #[inline]
    fn index(&self, k:Key)->&T { &self[k.0 as usize] }
}
impl<T> core::ops::IndexMut<Key> for [T] {
    #[inline]
    fn index_mut(&mut self, k:Key)->&mut T { &mut self[k.0 as usize] }
}
macro_rules! selections {
    ($name:ident) => {
        impl $name {
            pub fn original(self)->Key { self.0 }
        }
        impl<T> core::ops::Index<$name> for [T] {
            type Output = T;
            #[inline(always)]
            fn index(&self, k:$name)->&Self::Output { &self[k.0.0 as usize] }
        }
        impl<T> core::ops::IndexMut<$name> for [T] {
            #[inline(always)]
            fn index_mut(&mut self, k:$name)->&mut T { &mut self[k.0.0 as usize] }
        }
    };
}
selections!(Left);
selections!(Right);
"#;

const BODY: &str = r#"
use std::cell::Cell;
fn slice<'a>(a:&'a mut [u8], count:&Cell<u32>)->&'a mut [u8] {
    count.set(count.get()*10+1); a
}
fn key(count:&Cell<u32>)->Left { count.set(count.get()*10+2); Left(Key(1)) }
pub fn apply(a:&mut [u8])->(u8,u32){
    let count=Cell::new(0);
    let prior=slice(a,&count)[key(&count)];
    slice(a,&count)[key(&count)]=47;
    let offset=Right(Key(1));
    let held=&mut a[offset];
    *held+=1;
    assert!(a[offset.original()] == 48);
    (prior,count.get())
}
#[cfg(test)]
fn sample(x:&[u32])->u32 { x[Key(1)] }
"#;

const CLIENT: &str = r#"
use ordinals::{Key,Right};
fn main(){
    let mut a=[5u8,9,17];
    let (prior, count)=ordinals::apply(&mut a);
    assert_eq!(prior,9);
    assert_eq!(count,1212);
    let b=&mut a[..];
    b[Key(0)]=b[Right(Key(1))];
    assert_eq!(b[Key(0)],48);
    assert_eq!(b[Key(2)],17);
    println!("{} {}",count,b[Key(0)]);
}
"#;

fn generate(root: &Path, dir: &Path, rattle: bool) -> Result<()> {
    let lib = IDS.to_owned() + BODY;
    let graph = Graph::from([("ordinals".into(), package(dir, "ordinals", &lib, &[])?)]);
    let r = Resolver::new(&graph)?;
    let p = &graph["ordinals"];
    let (label, changes) = emit::generate(root, "ordinals", p, &BTreeMap::new(), &r)?;
    let stage = root.join(&label[2..]).join("src");
    let report = changes.iter().find(|s| s["rule"] == "slice-valued indexing").context("missing ID report")?;
    assert_eq!(report["element_impls"], 6);
    assert_eq!(report["expanded_element_impls"], 4);
    assert_eq!(report["element_calls"], json!([4, 5]));
    assert_eq!(report["evidence"][0]["mir_calls"], 4);
    let emitted = fs::read_to_string(stage.join("lib.rs"))?;
    assert!(emitted.contains("pub fn original(self)->Key"));
    assert!(emitted.contains("#[inline(always)]"));
    assert_eq!(fs::read_to_string(stage.join(element::FILE))?, element::SOURCE);
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, lib);
    if rattle {
        let path = dir.join("main.rs");
        fs::write(&path, CLIENT)?;
        crate::compare::run_units(root, &[("ordinals".into(), p, &label)], &path, Default::default(), dir, &r)?;
    }
    Ok(())
}

#[test]
fn borrowed_element_methods_and_macro_expansions() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    generate(tmp.path(), tmp.path(), false)
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn evaluation_order_and_mutation_in_a_separate_client() -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    let tmp = tempfile::tempdir()?;
    generate(&root, tmp.path(), true)
}

#[test]
fn reject_non_copy_or_ambiguous_index_owners() -> Result<()> {
    for (body, why) in [
        (IDS.replace("Clone,Copy", "Clone"), "unsupported slice element impl"),
        (IDS.replace("macro_rules! selections", "#[macro_export]\nmacro_rules! selections"), "expanded"),
        (IDS.to_owned() + "\npub fn f(a:&[i32],k:Key)->&i32 { core::ops::Index::index(a,k) }", "explicit"),
        (
            IDS.to_owned() + "\n#[cfg(test)] pub fn f(a:&[i32],k:Key)->&i32 { a.index(k) }\nuse core::ops::Index;",
            "unsupported slice output call",
        ),
        (IDS.to_owned() + "\nfn __bald_row_index(){}", "collision"),
        (
            IDS.to_owned()
                + r#"
            macro_rules! println { ($e:expr) => { $e }; }
            pub fn demo(a:&[u8], k:Left)->u8 { println!(a[k]) }
        "#,
            "opaque macro",
        ),
    ] {
        let dir = tempfile::tempdir()?;
        let graph = Graph::from([("ordinals".into(), package(dir.path(), "ordinals", &body, &[])?)]);
        let r = Resolver::new(&graph)?;
        let err = emit::generate(dir.path(), "ordinals", &graph["ordinals"], &BTreeMap::new(), &r).unwrap_err();
        ensure!(format!("{err:#}").contains(why), "expected {why}, got {err:#}");
    }
    Ok(())
}
