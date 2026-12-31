use super::*;
use crate::{
    compare::fixture::{linked_client, rust_graph_client},
    emit,
    graph::Graph,
};

const DICTIONARY: &str = r#"
use std::borrow::Borrow;
use std::collections::BTreeMap;
use std::hash::Hash;

pub struct Dictionary {
    values:BTreeMap<String,u32>,
}
impl Dictionary {
    pub fn new()->Self{
        let mut values=BTreeMap::new();
        values.insert(String::from("x"),8);
        values.insert(String::from("π"),42);
        values.insert(String::from("x\0y"),12);
        Self{values}
    }
    #[inline]
    pub fn get<Q>(&self,k:&Q)->Option<&u32>
    where String:Borrow<Q>,Q:?Sized+Ord+Eq+Hash,
    {
        self.values.get(k)
    }
    pub fn change<Q>(&mut self,k:&Q)->Option<&mut u32>
    where String:Borrow<Q>,Q:?Sized+Ord,
    {
        self.values.get_mut(k)
    }
    pub fn own(&self) -> Option<&u32> {self.get("x")}
}
"#;
const LIB: &str = r#"
mod dictionary;
pub use dictionary::Dictionary;
pub fn update(map:&mut Dictionary,key:&str,n:u32)->u32{
    if let Some(value)=map.change(key){
        *value=n;
    }
    map.get(key).copied().unwrap_or(0)
}
pub fn lookup<'a>(map:&'a Dictionary,key:&str)->Option<&'a u32>{map.get(key)}
pub fn owned<'a>(map:&'a Dictionary,key:&String)->Option<&'a u32>{map.get(key)}

"#;
const CLIENT: &str = r#"
use lookups::*;
fn main(){
    let mut map=Dictionary::new();
    assert!(map.own()==Some(&8));
    assert!(lookup(&map,"π")==Some(&42));
    let key=String::from("π");
    let before=lookup(&map,"π").unwrap() as *const u32;
    assert!(owned(&map,&key).unwrap() as *const u32==before);
    assert!(update(&mut map,"π",21)==21);
    assert!(owned(&map,&key)==Some(&21));
    assert!(lookup(&map,"π").unwrap() as *const u32==before);
    assert!(update(&mut map,"absent",4)==0);
    assert!(lookup(&map,"absent").is_none());
    assert!(lookup(&map,"x\0y")==Some(&12));
    assert!(map.own()==Some(&8));
    println!("keys passed");
}
"#;

fn library(src: &Path) -> Result<Graph> {
    fs::create_dir_all(src)?;
    fs::write(src.join("dictionary.rs"), DICTIONARY)?;
    fs::write(src.join("lib.rs"), LIB)?;
    Ok(Graph::from([("lookups".into(), Package { src: src.to_owned(), edition: "2024".into(), ..Default::default() })]))
}

fn exercise(root: &Path, client: bool) -> Result<()> {
    let temp = tempfile::tempdir()?;
    let src = temp.path().join("input/src");
    let graph = library(&src)?;
    let r = Resolver::new(&graph)?;
    let (label, edits) = emit::generate(root, "lookups", &graph["lookups"], &BTreeMap::new(), &r)?;
    let report = edits.iter().find(|e| e["rule"] == "concrete string key calls").context("missing key delegates")?;
    assert_eq!(report["calls"], 4);
    let copies = report["copies"].as_array().unwrap();
    assert_eq!(copies.len(), 2);
    assert!(copies.iter().all(|c| c["file"] == "dictionary.rs" && c["argument"] == "str"));
    let out = root.join(label.trim_start_matches("//")).join("src");
    let dictionary = fs::read_to_string(out.join("dictionary.rs"))?;
    let lib = fs::read_to_string(out.join("lib.rs"))?;
    assert!(dictionary.contains("pub fn get<Q>"));
    assert!(lib.contains("map.get(key)") && lib.contains("map._k0(key)"));
    assert_eq!(lib.len(), LIB.len());
    assert_eq!(dictionary.lines().count(), DICTIONARY.lines().count());
    assert_eq!(fs::read_to_string(src.join("dictionary.rs"))?, DICTIONARY);
    assert_eq!(fs::read_to_string(src.join("lib.rs"))?, LIB);
    let expected = b"keys passed\n";
    rust_graph_client(&graph, &r, "lookups", CLIENT, expected)?;
    if client {
        linked_client(root, &label, CLIENT, expected, "cc_deps=[],", |_| Ok(()))?;
    }
    Ok(())
}

#[test]
fn same_file_and_sibling_clients_share_one_copy() -> Result<()> {
    exercise(tempfile::tempdir()?.path(), false)
}
#[test]
#[ignore = "requires Rattle and Bazel for the unproved client"]
fn mutable_and_shared_string_keys() -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    exercise(&root, true)
}

#[test]
fn wrong_key_or_mutation_does_not_match() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let graph = library(temp.path())?;
    let r = Resolver::new(&graph)?;
    let p = &graph["lookups"];
    let src = &p.src;
    let data = r.discover("lookups", p, src)?;
    let edits = apply(src, "lookups", p, &r, &data)?.context("missing calls")?;
    let spec = edits["copies"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| format!("{},{},1,str", c["generated"].as_str().unwrap(), c["source"].as_str().unwrap()))
        .collect::<Vec<_>>()
        .join("|");
    let owners = "::dictionary::{impl#0}::own,_k0|::update,_k0,_k1|::lookup,_k0";
    r.slice_calls("lookups", p, src, false, &spec, owners)?;
    let f = src.join("dictionary.rs");
    let generated = fs::read_to_string(&f)?;
    for name in ["get", "get_mut"] {
        let bad = generated.replace(&format!("values . {name} (k)"), &format!("values . {name} (\"other\")"));
        assert_ne!(bad, generated, "{generated}");
        fs::write(&f, bad)?;
        let error = r.slice_calls("lookups", p, src, false, &spec, owners).unwrap_err().to_string();
        assert!(error.contains("failed to match"), "{error}");
    }
    Ok(())
}

#[test]
fn leave_effectful_bodies_and_indirect_keys_alone() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let graph = library(temp.path())?;
    let r = Resolver::new(&graph)?;
    let p = &graph["lookups"];
    for indirect in ["self.values.get(std::hint::black_box(k))", "{std::hint::black_box(k); self.values.get(k)}"] {
        fs::write(p.src.join("dictionary.rs"), DICTIONARY.replace("self.values.get(k)", indirect))?;
        let rows = r.discover("lookups", p, &p.src)?;
        let inventory = plan(&p.src, &rows)?;
        assert_eq!(inventory.local.len(), 1);
        assert_eq!(inventory.local.keys().next().unwrap().target.name, "change");
    }
    Ok(())
}
