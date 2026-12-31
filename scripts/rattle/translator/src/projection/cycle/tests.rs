use super::*;
use crate::{emit, graph::Graph};
use std::process::Command;

const ORIGINAL: &str = r#"
#![deny(warnings)]
pub trait Index: Copy+Eq {}
impl Index for u32 {}
pub trait Cells { type Item; fn first(&self)->&Self::Item; }
impl<T> Cells for [T;2] {
    type Item=T;
    fn first(&self)->&T { &self[0] }
}
pub struct Table<C:Cells>(C);
pub trait Layout<K:Index>: Sized {
    type Pages: Cells<Item=K>;
    type Entries: Cells<Item=Record<K,Self>>;
}
#[derive(PartialEq, Eq, Copy, Clone)]
pub struct Inline;
impl<X:Index> Layout<X> for Inline {
    type Pages=[X;2];
    type Entries=[Record<X,Self>;2];
}
struct Pages<K,S=Inline> where K:Index, S:Layout<K> {
    entries:Table<S::Pages>
}
impl<M,L> Pages<M,L> where M:Index, L:Layout<M> {
    fn key(&self)->M{*self.entries.0.first()}
}
impl<M,L> PartialEq for Pages<M,L> where M:Index, L:Layout<M> {
    fn eq(&self,rhs:&Self)->bool{self.key()==rhs.key()}
}
impl<M,L> Eq for Pages<M,L> where M:Index, L:Layout<M> {}
/// An entry. Its keys live in storage chosen by the caller.
#[derive(PartialEq, Eq)]
pub struct Record<I,Backing=Inline> where I:Index,Backing:Layout<I>{
    id:I, data:Pages<I,Backing>
}
impl<I,S> Record<I,S> where I:Index, S:Layout<I>{
    pub fn new(id:I,c:S::Pages)->Self {Self{id,data:Pages{entries:Table(c)}}}
    pub fn pair(&self)->(I,I){(self.id,self.data.key())}
}
pub fn first<T:Index,S:Layout<T>>(c:&S::Entries)->&Record<T,S>{c.first()}
#[cfg(test)]
#[test]
fn inspect(){
    let r=Record::<u32>::new(27,[73,1]);
    assert_eq!(r.pair(),(27,73));
}
"#;
const CALLER: &str = r#"
#![deny(warnings)]
use example::{Layout, Record, Inline};
pub struct Spare;
impl<I:example::Index> Layout<I> for Spare{
    type Pages=[I;2];
    type Entries=[example::Record<I,Self>;2];
}
pub fn run(){
    let a=Record::<u32>::new(1,[345,12]);
    let b=Record::<u32>::new(1,[345,1]);
    assert!(a==b);
    let entries=[a,b];
    assert_eq!(example::first::<u32,Inline>(&entries).pair(),(1,345));
    let second=[Record::<u32,Spare>::new(10,[997,22]), Record::<u32,Spare>::new(5,[109,23])];
    let x=example::first::<u32,Spare>(&second);
    let p=x.pair();
    println!("{} {}",p.0,p.1);
}
"#;

fn graph(dir: &Path) -> Result<Graph> {
    let mut graph = Graph::new();
    for (name, input) in [("example", ORIGINAL), ("storage_client", CALLER)] {
        let src = dir.join(name);
        fs::create_dir(&src)?;
        fs::write(src.join("lib.rs"), input)?;
        let mut p = Package { src, edition: "2024".into(), ..Default::default() };
        if name == "storage_client" {
            p.deps.insert("example".into());
        }
        graph.insert(name.into(), p);
    }
    Ok(graph)
}

fn run(root: &Path, strict: bool) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph(tmp.path())?;
    let r = Resolver::new(&g)?;
    let mut labels = BTreeMap::new();
    for name in ["example", "storage_client"] {
        fs::write(g[name].src.join("unselected.rs"), "pub const LINE:u32=line!();")?;
        let (label, changes) = emit::generate(root, name, &g[name], &labels, &r)?;
        let change =
            changes.iter().find(|v| v["rule"] == "recursive associated type bounds").context("no cycle evidence")?;
        assert_eq!(change["unread_sources"], json!(["unselected.rs"]));
        assert_eq!(change["classification"], "experimental");
        let src = root.join(label.trim_start_matches("//")).join("src");
        let output = fs::read_to_string(src.join("lib.rs"))?;
        let verified = r.discover(name, &g[name], &src)?;
        if name == "example" {
            assert!(change["families"].as_array().is_some_and(|f| f.len() == 1));
            assert!(output.contains("type Record<I,Backing=Inline>"));
            assert!(output.contains("#[derive(PartialEq, Eq)]"));
            assert_eq!(evidence::parse(&src, &verified, "lifted")?.len(), 1);
            assert!(output.contains("fn eq(&self,rhs:&Self)->bool{self.key()==rhs.key()}"));
        } else {
            assert!(change["consumers"].as_array().is_some_and(|c| c.len() == 1));
            assert_eq!(client::parse(&src, &verified, "lifted")?.len(), 1);
            assert!(output.contains("example::__RtAssociatedRecord<I,Self,::core::marker::PhantomData<Self::Pages>>"));
            assert!(output.contains("let a=Record::<u32>::new"));
        }
        labels.insert(name.into(), label);
    }
    // Check the unedited downstream Rust source too. In particular,
    // implementations outside the crate must still be able to supply
    // their original storage types without implementing another trait.
    let output = root.join(labels["example"].trim_start_matches("//"));
    let lib = tmp.path().join("libexample.rlib");
    let compile = Command::new("rustc")
        .args(["--edition=2024", "--crate-name=example", "--crate-type=lib"])
        .arg(output.join("src/lib.rs"))
        .arg("-o")
        .arg(&lib)
        .output()?;
    ensure!(compile.status.success(), "{}", String::from_utf8_lossy(&compile.stderr));
    let client = tmp.path().join("caller.rs");
    let caller = |code: &str| -> Result<_> {
        fs::write(&client, format!("{code}\nfn main(){{run()}}"))?;
        Ok(Command::new("rustc")
            .args(["--edition=2024", "--extern"])
            .arg(format!("example={}", lib.display()))
            .arg(&client)
            .arg("-o")
            .arg(tmp.path().join("caller"))
            .output()?)
    };
    let compile = caller(CALLER)?;
    ensure!(compile.status.success(), "{}", String::from_utf8_lossy(&compile.stderr));
    let a = Command::new(tmp.path().join("caller")).output()?;
    ensure!(a.status.success() && a.stdout == b"10 997\n", "wrong external storage");
    let bad = caller(&CALLER.replace("Record<I,Self>", "Record<I,Inline>"))?;
    ensure!(
        !bad.status.success() && String::from_utf8_lossy(&bad.stderr).contains("type mismatch resolving"),
        "accepted a different storage owner"
    );
    // The comparison driver itself, rather than a cargo library, can
    // own the impl. A private import used only there may become unused.
    let standalone = CALLER
        .replace("pub struct Spare;", "use example::Record as Element;\npub struct Spare;")
        .replace("example::Record<I,Self>", "Element<I,Self>")
        + "\nfn main(){run()}\n";
    let stage = tmp.path().join("driver");
    fs::create_dir(&stage)?;
    let main = stage.join("main.rs");
    fs::write(&main, &standalone)?;
    let provider = [("example", labels["example"].as_str())];
    let external = [format!("example={}", lib.display())];
    let search = format!("dependency={}", tmp.path().display());
    let fresh = Resolver::new(&g)?;
    let check = || crate::forward::client(root, &provider, &external, &search, &stage, &fresh);
    let error = check().unwrap_err();
    ensure!(error.to_string().contains("no associated record metadata"), "unexpected replay error {error:#}");
    crate::boolean::replay(root, "example", &g["example"], &labels["example"], &labels, &fresh)?;
    let evidence = check()?.records.context("missing record driver evidence")?;
    assert_eq!(evidence["consumers"][0]["original"], "Element<I,Self>");
    assert_eq!(evidence["removed_imports"].as_array().unwrap().len(), 1);
    assert_eq!(evidence["sha256"], crate::reports::digest(&main)?);
    assert!(fs::read_to_string(&main)?.contains("::example::__RtAssociatedRecord<I,Self,"));
    if strict {
        fs::write(&client, &standalone)?;
        crate::compare::run_units(
            root,
            &[("example".into(), &g["example"], &labels["example"])],
            &client,
            Default::default(),
            tmp.path(),
            &fresh,
        )?;
        let proof: Value = serde_json::from_slice(&fs::read(tmp.path().join("comparison.json"))?)?;
        assert_eq!(proof["matched"], true);
        assert_eq!(proof["records"], evidence);
        fs::write(&client, "fn main(){storage_client::run()}")?;
        crate::compare::run_units(
            root,
            &[
                ("example".into(), &g["example"], &labels["example"]),
                ("storage_client".into(), &g["storage_client"], &labels["storage_client"]),
            ],
            &client,
            Default::default(),
            tmp.path(),
            &r,
        )?;
    }
    Ok(())
}

#[test]
fn original_caller_and_external_implementation() -> Result<()> {
    run(tempfile::tempdir()?.path(), false)
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn strict_consumer_of_recursive_record() -> Result<()> {
    run(&crate::staging::workspace()?.0, true)
}

#[test]
fn refuse_layout_attributes_ambiguous_records_and_conditional_impls() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph(tmp.path())?;
    let r = Resolver::new(&g)?;
    let p = &g["example"];
    let original = r.discover("example", p, &p.src)?;
    let plan = evidence::parse(&p.src, &original, "cycle")?;
    let family = plan.values().next().context("no family")?;
    ensure!(evidence::parse(&p.src, &format!("{original}{original}"), "cycle").is_err(), "accepted duplicate evidence");
    let different = original.replace("::Cells::Item", "::Other::Item");
    assert_ne!(original, different);
    let trial = evidence::parse(&p.src, &different, "cycle")?;
    assert!(family.check(&trial[&family.key]).is_err());
    for (code, expected) in [
        (
            ORIGINAL.replace("#[derive(PartialEq, Eq)]", "#[repr(C)]\n#[derive(PartialEq, Eq)]"),
            "unexpected record attribute",
        ),
        (
            ORIGINAL.replace("id:I, data:Pages<I,Backing>", "pub id:I, data:Pages<I,Backing>"),
            "private, unconditional fields",
        ),
        (format!("{ORIGINAL}\npub struct __RtAssociatedTag;"), "helper collision"),
        (
            format!(
                "{ORIGINAL}\n#[cfg(test)] pub struct Fixed; #[cfg(test)] impl<T:Index> Layout<T> for Fixed{{type Pages=[T;2];type Entries=[Record<T,Self>;2];}}"
            ),
            "cfg(test)",
        ),
    ] {
        let dir = tempfile::tempdir()?;
        let graph = graph(dir.path())?;
        let p = &graph["example"];
        let r = Resolver::new(&graph)?;
        fs::write(p.src.join("lib.rs"), code)?;
        let error = emit::generate(dir.path(), "example", p, &BTreeMap::new(), &r).unwrap_err();
        assert!(format!("{error:#}").contains(expected), "{expected}: {error:#}");
    }
    Ok(())
}

#[test]
fn unrelated_const_projection_is_left_alone() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let graph = graph(tmp.path())?;
    let p = &graph["example"];
    fs::write(
        p.src.join("lib.rs"),
        r#"
pub trait Other<const SIZE:usize> {type Entry;}
impl<T,U> Other<1> for (T,U) {type Entry = T;}
pub trait Seq {type Item;}
pub struct Table<T>(T);
pub trait Shape<K>: Sized {
    type Data: Seq<Item=K>;
    type Stack: Seq<Item=Graph<K,Self>>;
}
pub struct Graph<A, S: Shape<A>> {
    pub id: A,
    pub data: Nested<A,S>,
}
pub struct Nested<A, S: Shape<A>> {
    pub values:Table<<(A,S) as Other<1>>::Entry>
}
"#,
    )?;
    let compiler = Resolver::new(&graph)?;
    for test in [false, true] {
        let rows = compiler.discover_mode("example", p, &p.src, test)?;
        assert!(!candidate(&rows));
    }
    Ok(())
}
