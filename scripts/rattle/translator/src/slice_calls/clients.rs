use super::*;
use crate::{
    compare::fixture::{native_c_client, rust_graph_client},
    emit,
    graph::Graph,
};

const STORE: &str = r#"
use std::borrow::Borrow;
use std::collections::BTreeMap;
pub struct Table { map:BTreeMap<String,u32> }
impl Table {
    pub fn new()->Self{
        let mut map=BTreeMap::new();
        map.insert(String::from("a"),3);
        map.insert(String::from("π"),21);
        map.insert(String::from("x\0y"),5);
        Self{map}
    }
    #[inline]
    pub fn read<K:?Sized+Ord>(&self,key:&K)->Option<&u32> where String:Borrow<K> {
        self.map.get(key)
    }
    pub fn take<K>(&mut self,key:&K)->Option<u32> where String:Borrow<K>,K:?Sized+Ord {
        #[cfg(any())]
        return self.something_else(key);
        #[cfg(not(any()))]
        return self.map.remove(key);
    }
    pub fn extract<K>(&mut self,key:&K)->Option<(String,u32)> where String:Borrow<K>,K:?Sized+Ord {
        self.map.remove_entry(key)
    }
    pub fn sized<K:Ord>(&self,key:&K)->Option<&u32> where String:Borrow<K> {
        self.map.get(key)
    }
    pub fn counted<K:?Sized+Ord>(&self,key:&K)->Option<&u32> where String:Borrow<K>{
        let _=self.map.len();
        self.map.get(key)
    }
}
"#;
const CLIENT: &str = r#"
use key_store::Table;
pub fn exercise(){
    let mut table=Table::new();
    let owned=String::from("π");
    let addr=table.read(&owned).unwrap() as *const u32;
    let checked=table.read("π").unwrap() as *const u32;
    assert!(checked==addr);
    let present=table.take("π");
    let repeated=table.take("π");
    assert!(present==Some(21)&&repeated.is_none());
    let (name,n)=table.extract("x\0y").unwrap();
    assert!(name=="x\0y"&&n==5);
    let missing=table.take("absent");
    let last=table.take("a");
    assert!(missing.is_none()&&last==Some(3));
}
"#;
fn fixture(temp: &Path, provider: &str, client: &str) -> Result<Graph> {
    let mut graph = Graph::new();
    for (name, code) in [("key_store", provider), ("key_user", client)] {
        let src = temp.join(name).join("src");
        fs::create_dir_all(&src)?;
        fs::write(src.join("lib.rs"), code)?;
        graph.insert(name.to_string(), Package { src, edition: "2024".into(), ..Default::default() });
    }
    graph.get_mut("key_user").unwrap().deps.insert("key_store".to_owned());
    Ok(graph)
}
fn exercise(root: &Path, native: bool) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = fixture(tmp.path(), STORE, CLIENT)?;
    let r = Resolver::new(&g)?;
    let (label, edits) = emit::generate(root, "key_store", &g["key_store"], &BTreeMap::new(), &r)?;
    let providers = edits.iter().find(|e| e["rule"] == "public string key delegates").context("missing key exports")?;
    let mut names =
        providers["copies"].as_array().unwrap().iter().map(|v| v["source"].as_str().unwrap()).collect::<Vec<_>>();
    names.sort_unstable();
    assert_eq!(names, ["extract", "read", "take"]);
    let labels = BTreeMap::from([("key_store".to_owned(), label)]);
    let (result, edits) = emit::generate(root, "key_user", &g["key_user"], &labels, &r)?;
    let op = edits.iter().find(|e| e["rule"] == "imported string key calls").context("missing downstream key calls")?;
    let sites = op["sites"].as_array().unwrap();
    assert_eq!(sites.len(), 6);
    let code = fs::read_to_string(root.join(result.trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(code.contains("table.read(&owned)"));
    assert_eq!(code.matches(".__rattle_key_").count(), 6);
    if !native {
        check_rejections(root, &result, &r, &g["key_user"], sites, &code)?;
    }
    assert_eq!(fs::read_to_string(g["key_store"].src.join("lib.rs"))?, STORE);
    assert_eq!(fs::read_to_string(g["key_user"].src.join("lib.rs"))?, CLIENT);
    let main = r#"fn main(){key_user::exercise(); println!("field delegates passed");}"#;
    let bytes = b"field delegates passed\n";
    rust_graph_client(&g, &r, "key_user", main, bytes)?;
    if native {
        native_c_client(root, &result, main, bytes)?;
    }
    Ok(())
}
#[test]
fn direct_calls_across_crates() -> Result<()> {
    exercise(tempfile::tempdir()?.path(), false)
}
#[test]
#[ignore = "Rattle and Bazel, executable comparison without proofs"]
fn native_downstream_calls() -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    exercise(&root, true)
}

fn check_rejections(
    root: &Path,
    label: &str,
    r: &Resolver<'_>,
    p: &Package,
    sites: &[Value],
    code: &str,
) -> Result<()> {
    let temp = tempfile::tempdir()?;
    let dir = root.join(label.trim_start_matches("//"));
    let src = temp.path().join("src");
    emit::copy(&dir.join("src"), &src)?;
    for item in ["dispatch.json", "key_calls.json"] {
        fs::copy(dir.join(item), temp.path().join(item))?;
    }
    let mut specs = std::collections::BTreeSet::new();
    let mut uses = vec!["::exercise"];
    for site in sites {
        let name = site["generated"].as_str().unwrap();
        specs.insert(format!(
            "import,{name},{},{}",
            site["identity"].as_str().unwrap(),
            site["source"].as_str().unwrap()
        ));
        uses.push(name);
    }
    let spec = specs.into_iter().collect::<Vec<_>>().join("|");
    let owners = uses.join(",");
    let probe = |spec: &str, owners: &str| r.slice_calls("key_user", p, &src, false, spec, owners);
    let before = probe(&spec, &owners)?;
    // An identical name with a different compiler identity is not enough.
    let wrong = spec.replace(sites[0]["identity"].as_str().unwrap(), &"f".repeat(32));
    assert!(probe(&wrong, &owners).is_err());
    assert!(probe(&spec, owners.rsplit_once(',').unwrap().0).is_err());
    let changed = code.replace("\"absent\"", "\"a\"");
    assert_ne!(code, changed);
    fs::write(src.join("lib.rs"), changed)?;
    assert_ne!(probe(&spec, &owners)?, before);
    Ok(())
}

#[test]
fn macro_argument_must_remain_a_single_method_call() -> Result<()> {
    let root = tempfile::tempdir()?;
    for (body, reason) in [
        ("{ let value=$e; value }", None),
        ("{let _=stringify!($e); $e}", Some("changed expanded syntax")),
        ("{let _=$e; $e}", Some("duplicate downstream key call")),
    ] {
        let tmp = tempfile::tempdir()?;
        let client = format!(
            r#"
            use key_store::Table;
            macro_rules! invoke {{ ($e:expr)=>{{ {body} }}; }}
            pub fn use_key()->u32{{
                let table=Table::new();
                let a=table.read("a").copied().unwrap_or(0);
                let b=invoke!(table.read("π")).copied().unwrap_or(0);
                let c=invoke!(table.read("a")).copied().unwrap_or(0);
                a+b+c
            }}
        "#
        );
        let g = fixture(tmp.path(), STORE, &client)?;
        let r = Resolver::new(&g)?;
        let (label, _) = emit::generate(root.path(), "key_store", &g["key_store"], &BTreeMap::new(), &r)?;
        let labels = BTreeMap::from([("key_store".to_owned(), label)]);
        let result = emit::generate(root.path(), "key_user", &g["key_user"], &labels, &r);
        if let Some(expected) = reason {
            let error = format!("{:#}", result.unwrap_err());
            ensure!(error.contains(expected), "{error}");
        } else {
            let (_, edits) = result?;
            let change =
                edits.iter().find(|e| e["rule"] == "imported string key calls").context("missing key calls")?;
            assert_eq!(change["checked_macro_sites"], 2);
            assert_eq!(change["sites"].as_array().unwrap().len(), 3);
        }
    }
    Ok(())
}
