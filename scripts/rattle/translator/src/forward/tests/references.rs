use super::*;

const WRITERS: &str = r#"
use std::io::{Write,Result};
pub struct Sink(pub std::cell::Cell<u32>);
impl Write for Sink {
    fn write(&mut self, data:&[u8])->Result<usize> { self.0.set(self.0.get()+10000); Ok(data.len()) }
    fn flush(&mut self)->Result<()> { Ok(()) }
    fn write_fmt(&mut self,_:std::fmt::Arguments<'_>)->Result<()> {self.0.set(self.0.get()+1); Ok(())}
}
impl Write for &Sink {
    fn write(&mut self, data:&[u8])->Result<usize> { self.0.set(self.0.get()+20000); Ok(data.len()) }
    fn flush(&mut self)->Result<()> { Ok(()) }
    fn write_fmt(&mut self,_:std::fmt::Arguments<'_>)->Result<()> { self.0.set(self.0.get()+100); Ok(())}
}
pub fn generic<T:Write>(out:&mut T) {out.write_fmt(format_args!("x")).unwrap();}
pub fn call(s:&mut Sink){
    s.write_fmt(format_args!("0")).unwrap();
    let mut view=&*s;
    view.write_fmt(format_args!("1")).unwrap();
    generic(&mut view);
    generic(s);
}
pub struct View(pub std::cell::Cell<u32>);
impl Write for &View {
    fn write(&mut self, data:&[u8])->Result<usize> { self.0.set(30000); Ok(data.len()) }
    fn flush(&mut self)->Result<()> { Ok(()) }
    fn write_fmt(&mut self,_:std::fmt::Arguments<'_>)->Result<()> { self.0.set(self.0.get()*10+3); Ok(()) }
}
impl Write for &mut View {
    fn write(&mut self, data:&[u8])->Result<usize> { self.0.set(40000); Ok(data.len()) }
    fn flush(&mut self)->Result<()> { Ok(()) }
    fn write_fmt(&mut self,_:std::fmt::Arguments<'_>)->Result<()> { self.0.set(self.0.get()*10+4); Ok(()) }
}
"#;

const CLIENT: &str = r#"
use std::io::Write;
use counts::{Sink,View};
fn relay<W: Write>(w: &mut W) {
    w.write_fmt(format_args!("a")).unwrap();
}
fn main(){
    let mut sink=Sink(std::cell::Cell::new(0));
    counts::call(&mut sink);
    assert_eq!(sink.0.get(),202);
    <Sink as Write>::write_fmt(&mut sink,format_args!("b")).unwrap();
    let mut r=&sink;
    <&Sink as Write>::write_fmt(&mut r,format_args!("c")).unwrap();
    assert_eq!(sink.0.get(),303);
    relay(&mut r);
    relay(&mut sink);
    let mut v=View(std::cell::Cell::new(0));
    <&View as Write>::write_fmt(&mut &v,format_args!("d")).unwrap();
    <&mut View as Write>::write_fmt(&mut &mut v,format_args!("e")).unwrap();
    relay(&mut &v);
    relay(&mut &mut v);
    assert_eq!(v.0.get(),3434);
    println!("{}",sink.0.get());
}
"#;

#[test]
fn distinct_owned_and_reference_impls_across_crates() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let d = tempfile::tempdir()?;
    let root = d.path();
    let pkg = fixture(root, WRITERS)?;
    let (label, _) = emit::generate(root, "counts", &pkg, &BTreeMap::new(), &r)?;
    let dir = root.join(label.trim_start_matches("//"));
    let manifest: Value = serde_json::from_slice(&fs::read(dir.join("dispatch.json"))?)?;
    let families: Registry = serde_json::from_value(manifest)?;
    let plan = Plan { families, ..Plan::default() };
    let family = &plan.families["IoWrite"];
    // The library and its test harness have separate crate identities.
    // For every observed identity both implementations must be present.
    let types = &family.types;
    let shared = types.keys().filter_map(|k| k.strip_suffix(":&")).collect::<Vec<_>>();
    assert!(!shared.is_empty());
    assert_eq!(types.len(), shared.len() * 2);
    assert_eq!(types.keys().filter(|k| k.ends_with(":&mut")).count() * 2, shared.len());
    assert_eq!(types.len(), family.implementations.len());
    for id in shared {
        let mutable = format!("{id}:&mut");
        assert_ne!(types.contains_key(id), types.contains_key(&mutable));
        let other = if types.contains_key(id) { id } else { &mutable };
        for receiver in [other, &format!("{id}:&")] {
            assert!(family.overrides(receiver, "write_fmt"));
            let missed =
                format!("concrete\ttrait\t{receiver}\tIoWrite\twrite_fmt\tstd:default\tSink\nconcrete-complete\n");
            assert!(plan.concrete(&missed, false).unwrap_err().to_string().contains("unforwarded call"));
        }
    }
    let src = root.join("client");
    fs::create_dir(&src)?;
    fs::write(src.join("main.rs"), CLIENT)?;
    let expected = b"404\n";
    let lib = run_rust(root, &pkg.src, &src, expected)?;
    let result = client(root, &label, "counts", &lib, &src, &r)?.unwrap();
    run_rust(root, &dir.join("src"), &src, expected)?;
    let calls = result["concrete"].as_object().unwrap();
    assert_eq!(calls.len(), 4, "{calls:?}");
    assert_eq!(calls.keys().filter(|k| k.ends_with(":& IoWrite::write_fmt")).count(), 2);
    assert_eq!(calls.keys().filter(|k| k.ends_with(":&mut IoWrite::write_fmt")).count(), 1);
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn both_writers_run_under_rattle() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let temp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let p = fixture(temp.path(), WRITERS)?;
    let (label, _) = emit::generate(&root, "counts", &p, &BTreeMap::new(), &r)?;
    let driver = temp.path().join("client.rs");
    fs::write(&driver, CLIENT)?;
    crate::compare::run_units(&root, &[("counts".into(), &p, &label)], &driver, Default::default(), temp.path(), &r)
}
