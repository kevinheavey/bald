use super::*;
use crate::{
    emit,
    graph::{self, Graph},
    projection,
};

const PROVIDER: &str = r#"
pub trait Batch {
    type Result;
    fn submit(self)->Self::Result;
    fn alternative(self)->Self::Result;
}
impl Batch for &mut [u32] {
    type Result=usize;
    fn submit(self)->usize { self[0] += 1; self.len() }
    fn alternative(self)->usize { self[0] += 2; self.len() }
}
pub trait Lend<'a>{
    type Result;
    fn issue(&'a mut self)->Self::Result;
}
impl<'a,T:?Sized+'a> Lend<'a> for T where &'a mut T:Batch {
    type Result=<&'a mut T as Batch>::Result;
    fn issue(&'a mut self)->Self::Result { self.submit() }
}
pub struct Port;
impl Port {
    pub fn lend<'a,T:?Sized+Lend<'a>>(&self,buf:&'a mut T)->T::Result { buf.issue() }
    pub fn consume<T:Batch>(&self,buf:T)->T::Result { buf.submit() }
    pub fn other<T:Batch>(&self,buf:T)->T::Result { buf.alternative() }
}
"#;
const CLIENT: &str = r#"
use transport::Port;
pub struct Pending<'a>(pub &'a mut [u32]);
impl Pending<'_>{
    pub fn run(self, service:&Port)->(usize,u32){
        let count=service.lend(self.0);
        (count,self.0[0])
    }
}
"#;

fn setup(root: &Path, provider: &str, consumer: &str) -> Result<Graph> {
    let mut graph = Graph::new();
    for (name, source, deps) in [("transport", provider, vec![]), ("request", consumer, vec!["transport".to_owned()])] {
        let src = root.join(name).join("src");
        fs::create_dir_all(&src)?;
        fs::write(src.join("lib.rs"), source)?;
        graph.insert(
            name.to_owned(),
            Package { src, deps: deps.into_iter().collect(), edition: "2024".into(), ..Default::default() },
        );
    }
    Ok(graph)
}

#[test]
fn by_value_method_preserves_a_live_borrow() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = setup(tmp.path(), PROVIDER, CLIENT)?;
    let r = Resolver::new(&g)?;
    let mut labels = BTreeMap::new();
    for name in graph::order(&g) {
        let (label, edits) = emit::generate(tmp.path(), &name, &g[&name], &labels, &r)?;
        if name == "request" {
            let record = edits
                .iter()
                .find(|e| e["rule"] == "forward mutable slice by reference")
                .context("missing slice rewrite")?;
            assert_eq!(record["comparisons"].as_array().unwrap().len(), 2);
            assert_eq!(record["edits"][0]["to"], "consume");
            assert_eq!(record["edits"][0]["terminal"], "transport::Batch::submit");
            let staged = tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs");
            assert_eq!(fs::read_to_string(staged)?, CLIENT.replace("lend(self.0)", "consume(&mut *self.0)"));
        }
        labels.insert(name, label);
    }
    assert_eq!(fs::read_to_string(g["request"].src.join("lib.rs"))?, CLIENT);
    Ok(())
}

#[test]
fn identical_types_cannot_hide_a_different_target_or_operand() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = setup(tmp.path(), PROVIDER, CLIENT)?;
    let p = &g["request"];
    let r = Resolver::new(&g)?;
    let read = || r.body_fingerprints("request", p, &p.src, false, false, (3, FORWARD));
    let sites = plan(&p.src, &r.discover("request", p, &p.src)?)?;
    assert_eq!(sites.len(), 1);
    let raw = read()?;
    let before = checked(&p.src, &raw, &sites)?;
    assert!(checked(&p.src, &raw, &Plan::new()).is_err());
    assert!(checked(&p.src, &before, &sites).is_err());
    assert!(checked(&p.src, &raw.replace("slice_route\t", "slice_route\twrong:123\t"), &sites).is_err());
    for variant in ["other(&mut *self.0)", "consume(&mut self.0[1..])"] {
        fs::write(p.src.join("lib.rs"), CLIENT.replace("lend(self.0)", variant))?;
        let new = checked(&p.src, &read()?, &Plan::new())?;
        assert!(projection::comparison(&before, &new, &before, &new).is_err(), "{variant}");
    }
    Ok(())
}

#[test]
fn rejects_visible_work_ambiguous_peers_and_location_sensitive_calls() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let cases = [
        ("buf.issue()", "std::hint::black_box(()); buf.issue()"),
        ("self.submit()", "std::hint::black_box(()); self.submit()"),
        ("buf.submit()", "std::hint::black_box(()); buf.submit()"),
        ("buf.alternative()", "buf.submit()"),
        ("pub fn lend", "#[track_caller] pub fn lend"),
        ("pub fn consume", "#[inline(never)] pub fn consume"),
    ];
    let mut g = Graph::new();
    let mut calls = String::new();
    for (i, (needle, replacement)) in cases.iter().enumerate() {
        let mut parts = setup(&tmp.path().join(i.to_string()), &PROVIDER.replace(needle, replacement), CLIENT)?;
        let name = format!("channel{i}");
        g.insert(name.clone(), parts.remove("transport").unwrap());
        calls.push_str(&format!(
            "pub fn call{i}(service:&{name}::Port, buf:Pending<'_>)->usize {{service.lend(buf.0)}}\n"
        ));
    }
    let src = tmp.path().join("client/src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), format!("pub struct Pending<'a>(pub &'a mut [u32]);\n{calls}"))?;
    g.insert(
        "client".into(),
        Package { src, edition: "2024".into(), deps: g.keys().cloned().collect(), ..Default::default() },
    );
    let p = &g["client"];
    let rows = Resolver::new(&g)?.discover("client", p, &p.src)?;
    assert_eq!(plan(&p.src, &rows)?, Plan::new());
    Ok(())
}

#[test]
fn refuses_a_cfg_specific_call() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = setup(tmp.path(), PROVIDER, &CLIENT.replace("impl Pending", "#[cfg(not(test))]\nimpl Pending"))?;
    let p = &g["request"];
    let r = Resolver::new(&g)?;
    let rows = r.discover("request", p, &p.src)?;
    assert!(!plan(&p.src, &rows)?.is_empty());
    let why = apply(&p.src, "request", p, &r, &rows).unwrap_err();
    assert!(format!("{why:#}").contains("differs under cfg(test)"), "{why:#}");
    Ok(())
}

const RANGES: &str = r#"
use transport::Port;
pub fn run(service:&Port, end:usize, values:&mut [u32]) -> (usize,u32,usize,usize) {
    let mut calls=0;
    let n=service.lend(&mut values[1..{calls+=1;end}]);
    let mut jobs=[11,22,33,44];
    let m=service.lend(&mut jobs[..end]);
    (n,values[1]+jobs[0],m,calls)
}
"#;

#[test]
fn explicit_ranges_keep_the_index_and_the_borrow() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = setup(tmp.path(), PROVIDER, RANGES)?;
    let p = &g["request"];
    let r = Resolver::new(&g)?;
    let rows = r.discover("request", p, &p.src)?;
    let calls = plan(&p.src, &rows)?;
    assert_eq!(calls.values().map(BTreeMap::len).sum::<usize>(), 2, "{calls:?}");
    assert!(plan(&p.src, &rows.replace("\trange\n", "\tunknown\n")).is_err());
    let bad = plan(&p.src, &rows.replace("\trange\n", "\tfield\n"))?;
    assert!(rewrite(&p.src, &bad).is_err());
    let edit = apply(&p.src, "request", p, &r, &rows)?;
    assert_eq!(edit["comparisons"].as_array().unwrap().len(), 2);
    assert_eq!(edit["edits"][0]["argument"], "keep range borrow");
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, RANGES.replace("service.lend", "service.consume"));
    Ok(())
}

#[test]
fn custom_indexers_are_outside_the_range_rule() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let input = r#"
use transport::Port;
use core::ops::{Index,IndexMut,RangeTo};
pub struct Owner([u32;4]);
impl Index<RangeTo<usize>> for Owner {
    type Output=[u32];
    fn index(&self,i:RangeTo<usize>)->&[u32]{&self.0[i]}
}
impl IndexMut<RangeTo<usize>> for Owner {
    fn index_mut(&mut self,i:RangeTo<usize>)->&mut [u32]{&mut self.0[i]}
}
pub fn run(service:&Port,owner:&mut Owner)->usize {service.lend(&mut owner[..2])}
"#;
    let g = setup(tmp.path(), PROVIDER, input)?;
    let p = &g["request"];
    let r = Resolver::new(&g)?;
    let rows = r.discover("request", p, &p.src)?;
    assert!(plan(&p.src, &rows)?.is_empty());
    Ok(())
}

#[test]
fn a_macro_range_is_not_a_direct_index() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let source = r#"use transport::Port;
macro_rules! prefix { () => {..2} }
pub fn run(service:&Port,mut values:[u32;5]) -> usize {
    service.lend(&mut values[prefix!()])
}
"#;
    let g = setup(tmp.path(), PROVIDER, source)?;
    let p = &g["request"];
    let r = Resolver::new(&g)?;
    let rows = r.discover("request", p, &p.src)?;
    assert!(plan(&p.src, &rows)?.is_empty());
    Ok(())
}

const SHARED_PORT: &str = r#"
pub trait Read {
    type Output;
    fn read(self)->Self::Output;
    fn other(self)->Self::Output;
}
impl<'a> Read for &'a [u32] {
    type Output=&'a [u32];
    fn read(self)->Self::Output {self}
    fn other(self)->Self::Output {&self[..0]}
}
pub trait Borrow<'a> {
    type Output;
    fn load(&'a self)->Self::Output;
}
impl<'a,T:?Sized+'a> Borrow<'a> for T where &'a T:Read{
    type Output=<&'a T as Read>::Output;
    fn load(&'a self)->Self::Output{self.read()}
}
pub struct Port;
impl Port {
    pub fn view<'a,T:?Sized+Borrow<'a>>(&self,data:&'a T)->T::Output{data.load()}
    pub fn by_value<T:Read>(&self,data:T)->T::Output{data.read()}
    pub fn spare<T:Read>(&self,data:T)->T::Output{data.other()}
}
"#;

const SHARED_CLIENT: &str = r#"
pub fn get<'a>(data:&'a [u32])->&'a [u32]{
    let port=transport::Port;
    let observed=port.view(data);
    assert_eq!(observed.len(),data.len());
    observed
}
"#;

#[test]
fn shared_bindings_preserve_reborrow_and_terminal_method() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let graph = setup(tmp.path(), SHARED_PORT, SHARED_CLIENT)?;
    let p = &graph["request"];
    let r = Resolver::new(&graph)?;
    let rows = r.discover("request", p, &p.src)?;
    let sites = plan(&p.src, &rows)?;
    ensure!(sites.len() == 1, "missing shared call");
    let read = |sites: &Plan| collect(&p.src, "request", p, &r, sites, 0, FORWARD);
    let before = read(&sites)?;
    let edit = apply(&p.src, "request", p, &r, &rows)?;
    assert_eq!(edit["rule"], "forward shared slice by reference");
    assert_eq!(edit["comparisons"].as_array().unwrap().len(), 2);
    assert_eq!(edit["unoptimized"]["comparisons"].as_array().unwrap().len(), 2);
    assert_eq!(edit["edits"][0]["terminal"], "transport::Read::read");
    assert_eq!(edit["edits"][0]["argument"], "reborrow shared binding");
    let file = p.src.join("lib.rs");
    assert_eq!(fs::read_to_string(&file)?, SHARED_CLIENT.replace("view(data)", "by_value(&*data)"));
    for bad in ["spare(&*data)", "by_value(&data[1..])", "by_value(data)"] {
        fs::write(&file, SHARED_CLIENT.replace("view(data)", bad))?;
        let updated = read(&Plan::new())?;
        assert!(before.verify(&updated, &p.src, p, "shared slice reborrow", json!({})).is_err(), "{bad}");
    }
    Ok(())
}

#[test]
fn reborrow_positions_survive_length_changes_and_later_closures() -> Result<()> {
    let source = r#"
pub fn pick(a: &[u32], b: &[u32]) -> usize {
    let port = transport::Port;
    let prior = port.by_value(&*a);
    let first = port.view(a);
    let second = port.view(b);
    first.iter().filter(|n| prior.contains(n)).map(|n| *n as usize).sum::<usize>() + second.len()
}
"#;
    let tmp = tempfile::tempdir()?;
    let graph = setup(tmp.path(), SHARED_PORT, source)?;
    let p = &graph["request"];
    let r = Resolver::new(&graph)?;
    let rows = r.discover("request", p, &p.src)?;
    let edit = apply(&p.src, "request", p, &r, &rows)?;
    assert_eq!(edit["edits"].as_array().unwrap().len(), 2);
    assert_eq!(edit["unoptimized"]["comparisons"].as_array().unwrap().len(), 2);
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, source.replace("port.view(", "port.by_value(&*"));
    Ok(())
}

#[test]
fn shared_forwarding_refuses_extra_work_and_ambiguous_routes() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    for (i, (a, b)) in [
        ("data.load()", "std::hint::black_box(());data.load()"),
        ("self.read()", "std::hint::black_box(());self.read()"),
        ("data.read()", "std::hint::black_box(());data.read()"),
        ("data.other()", "data.read()"),
        ("pub fn view", "#[track_caller] pub fn view"),
    ]
    .into_iter()
    .enumerate()
    {
        let g = setup(&tmp.path().join(i.to_string()), &SHARED_PORT.replace(a, b), SHARED_CLIENT)?;
        let p = &g["request"];
        let rows = Resolver::new(&g)?.discover("request", p, &p.src)?;
        ensure!(plan(&p.src, &rows)?.is_empty(), "accepted changed forwarding: {b}");
    }
    Ok(())
}

#[test]
#[ignore = "requires stock Rattle and Bazel"]
fn shared_native_result_retains_the_original_address() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let graph = setup(tmp.path(), SHARED_PORT, SHARED_CLIENT)?;
    let r = Resolver::new(&graph)?;
    let (root, _) = crate::staging::workspace()?;
    let mut labels = BTreeMap::new();
    for key in graph::order(&graph) {
        let (label, edits) = emit::generate(&root, &key, &graph[&key], &labels, &r)?;
        if key == "request" {
            ensure!(edits.iter().any(|s| s["rule"] == "forward shared slice by reference"), "shared call not checked");
        }
        labels.insert(key, label);
    }
    let client = r#"fn main(){
        let input=[9u32,13,44,70];
        for i in 0..=4 { let data=&input[i..]; let result=request::get(data);
            assert_eq!(data,result); assert_eq!(data.as_ptr(),result.as_ptr()); }
    }"#;
    crate::compare::fixture::native_client(&root, &labels["request"], client, b"")
}
