use super::*;
use crate::{
    emit,
    graph::{self, Graph},
};

const PROVIDER: &str = r#"
pub struct Shelf<K,V>(pub K,pub V);
pub trait Enabled { fn enabled(&self) -> bool; }
impl Enabled for [u8] { fn enabled(&self) -> bool {true} }
impl Enabled for &[u8] { fn enabled(&self) -> bool {false} }
impl<K,V> Shelf<K,V> {
    #[inline]
    pub fn read<T:Enabled+?Sized>(&self,key:&T)->Option<&V>{
        let _=key;
        Some(&self.1)
    }
}
"#;
const USER: &str = r#"
pub struct Client<'a>(pub shelf::Shelf<&'a [u8],u64>);
fn enter(k:&[u8],f:impl FnOnce(&[u8])->Option<u64>)->Option<u64>{f(k)}
impl Client<'_>{
    pub fn probe(&self,bytes:&[u8])->Option<u64>{enter(bytes,|q|self.0.read(q).copied())}
}
"#;

fn setup(root: &Path, provider: &str, user: &str) -> Result<Graph> {
    let mut g = Graph::new();
    for (name, code) in [("shelf", provider), ("consumer", user)] {
        let src = root.join(name).join("src");
        fs::create_dir_all(&src)?;
        fs::write(src.join("lib.rs"), code)?;
        g.insert(name.into(), Package { src, edition: "2024".into(), ..Default::default() });
    }
    g.get_mut("consumer").unwrap().deps.insert("shelf".into());
    Ok(g)
}

fn run(g: &Graph) -> Result<Value> {
    let r = Resolver::new(g)?;
    let p = &g["consumer"];
    let rows = r.discover("consumer", p, &p.src)?;
    apply(&p.src, "consumer", p, &r, &rows)
}

#[test]
fn query_controls_have_to_agree() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let g = setup(temp.path(), PROVIDER, USER)?;
    let edit = run(&g)?;
    assert_eq!(edit["sites"][0]["method"], "read");
    assert_eq!(edit["comparisons"].as_array().unwrap().len(), 2);
    assert_eq!(fs::read_to_string(g["consumer"].src.join("lib.rs"))?, USER.replace("read(q)", "read(&q)"));
    let other = PROVIDER.replace("let _=key;", "if !key.enabled(){return None;}");
    let g = setup(temp.path(), &other, USER)?;
    let err = run(&g).unwrap_err();
    assert!(format!("{err:#}").contains("lookup instructions or relocation targets differ"), "{err:#}");
    Ok(())
}

#[test]
fn skipped_and_cfg_dependent_queries() -> Result<()> {
    let temp = tempfile::tempdir()?;
    for input in [
        USER.replace("read(q)", "read(&q)"),
        USER.replace("read(q)", "read(&q[..])"),
        USER.replace("read(q)", "read::<[u8]>(q)"),
    ] {
        let g = setup(temp.path(), PROVIDER, &input)?;
        let p = &g["consumer"];
        let rows = Resolver::new(&g)?.discover("consumer", p, &p.src)?;
        assert!(!rows.lines().any(|l| l.starts_with("query_ref\tclosure\tdirect\t")));
    }
    let g = setup(temp.path(), PROVIDER, &USER.replace("pub fn probe", "#[cfg(not(test))] pub fn probe"))?;
    assert!(run(&g).unwrap_err().to_string().contains("lookup configuration differs"));
    Ok(())
}

#[test]
fn different_symbols_with_identical_call_instructions_are_rejected() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let src = temp.path().join("lib.rs");
    fs::write(
        &src,
        r#"
unsafe extern "C" { fn left(x:u64)->u64; fn right(x:u64)->u64; }
#[unsafe(no_mangle)] pub fn __bald_original(x:u64)->u64 { unsafe{ left(x) } }
#[unsafe(no_mangle)] pub fn __bald_borrowed(x:u64)->u64 { unsafe{ right(x) } }
"#,
    )?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let p = Package { src: temp.path().into(), edition: "2024".into(), ..Default::default() };
    let obj = r.query_object("witness", &p, &p.src)?;
    use ::object::{Object, ObjectSection};
    let file = ::object::File::parse(&*obj)?;
    let a = file.section_by_name(".text.__bald_original").unwrap();
    let b = file.section_by_name(".text.__bald_borrowed").unwrap();
    assert_eq!(a.data()?, b.data()?);
    assert_ne!(a.relocations().next().unwrap().1.target(), b.relocations().next().unwrap().1.target());
    assert!(object::compare(&obj).is_err());
    Ok(())
}

#[test]
#[ignore = "requires the locked Bald dependencies"]
fn locked_debug_strings() -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let name = "bald-wasm-replace-debug";
    let flags = ["--release", "--lib"].map(String::from);
    let mut g = graph::load(repo, &[name.into()], false, &flags)?;
    let selected = graph::closure(&g, &[name.into()])?;
    g.retain(|k, _| selected.contains(k));
    crate::script::collect(repo, &mut g, &[name.into()], false, &flags)?;
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    let p = &g[name];
    emit::copy(&p.src, &src)?;
    let r = Resolver::new(&g)?;
    let id = graph::ident(name);
    let rows = r.discover(&id, p, &src)?;
    let edit = apply(&src, &id, p, &r, &rows)?;
    let site = &edit["sites"][0];
    assert_eq!(site["file"], "strings.rs");
    assert_eq!(site["query"], "[u8]");
    assert_eq!(site["method"], "get");
    assert_eq!(site["value"], "u64");
    assert!(site["control"]["relocations"].as_array().unwrap().len() >= 2);
    assert_eq!(
        fs::read_to_string(src.join("strings.rs"))?,
        fs::read_to_string(p.src.join("strings.rs"))?.replace("self.known.get(s)", "self.known.get(&s)")
    );
    Ok(())
}
