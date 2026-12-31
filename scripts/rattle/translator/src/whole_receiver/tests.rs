use super::*;
use crate::compare::fixture::{native_client, rust_client};
use crate::graph::Graph;

pub(super) fn package(root: &Path, text: &str) -> Result<Package> {
    let src = root.join("original").join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), text)?;
    Ok(Package { src, edition: "2021".into(), target_env: Some("gnu".into()), ..Default::default() })
}

const SOURCE: &str = r#"use std::path::{Path,PathBuf};
use std::os::unix::ffi::OsStrExt;

pub trait Key {
    fn size(&self) -> usize;
    fn inspect<T,F:FnOnce(&[u8])->T>(&self,f:F) -> T;
}
impl Key for [u8]{
    fn size(&self)->usize{self.len()}
    fn inspect<T,F:FnOnce(&[u8])->T>(&self,f:F)->T{f(self)}
}
impl Key for Path{
    fn size(&self)->usize{Key::size(self.as_os_str().as_bytes())}
    fn inspect<T,F:FnOnce(&[u8])->T>(&self,f:F)->T{self.as_os_str().as_bytes().inspect(f)}
}
impl Key for PathBuf{
    fn size(&self)->usize{Key::size(self.as_path())}
    fn inspect<T,F:FnOnce(&[u8])->T>(&self,f:F)->T{self.as_path().inspect(f)}
}
pub fn length<P:?Sized+Key>(p:&P)->usize{p.size()+Key::size(p)}
pub fn chain<A:?Sized+Key,B:?Sized+Key>(one:&A,two:&B)->usize{
   one.inspect(|buf|buf.len()+length(two))
}
pub fn call(s:&[u8],p:&Path,owned:&PathBuf)->usize{
    chain(s,p)+chain(p,owned)
}
"#;

fn transform(root: &Path, dest: &Path) -> Result<(Graph, String)> {
    let p = package(root, SOURCE)?;
    let name = "shared-key";
    let graph = Graph::from([(name.to_owned(), p)]);
    let r = Resolver::new(&graph)?;
    let (label, changes) = crate::emit::generate(dest, name, &graph[name], &BTreeMap::new(), &r)?;
    let report = changes.iter().find(|v| v["rule"] == "borrowed trait receivers").context("missing receiver pass")?;
    assert_eq!(report["traits"], json!(["::Key"]));
    assert_eq!(report["checked"], json!(["library", "test"]));
    for key in ["library", "test"] {
        assert_eq!(report[key]["local_shared_captures"].as_array().unwrap().len(), 1);
        assert_eq!(report[key]["signatures"], 10);
    }
    let after = fs::read_to_string(dest.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(after.contains("impl Key for &Path") && after.contains("impl Key for &[u8]"), "{after}");
    assert!(after.contains("one.inspect(|buf|buf.len()+length(two))"));
    assert_eq!(fs::read_to_string(graph[name].src.join("lib.rs"))?, SOURCE);
    drop(r);
    Ok((graph, label))
}

#[test]
fn translate_borrowed_operations_and_their_generic_clients() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (graph, label) = transform(tmp.path(), tmp.path())?;
    rust_client(tmp.path(), &graph["shared-key"].src.join("lib.rs"), "shared_key", CLIENT, b"6466\n")?;
    rust_client(
        tmp.path(),
        &tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs"),
        "shared_key",
        CLIENT,
        b"6466\n",
    )?;
    Ok(())
}

#[test]
#[ignore = "requires the Rattle compiler and prebuilt standard library"]
fn check_real_dialect_on_shared_receivers() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let out = tempfile::tempdir()?;
    let (root, tools) = crate::staging::workspace()?;
    let (graph, label) = transform(tmp.path(), &root)?;
    let name = "shared-key".to_owned();
    let labels = BTreeMap::from([(name.clone(), label.clone())]);
    crate::probe::run(&root, &tools, &graph, std::slice::from_ref(&name), &labels, out.path())?;
    let probes: Value = serde_json::from_slice(&fs::read(out.path().join("probes.json"))?)?;
    assert_eq!(probes[&name]["stage"], "passed MIR", "{probes}");
    native_client(&root, &label, CLIENT, b"6466\n")?;
    Ok(())
}

#[test]
#[ignore = "loads the Linux platform API and its selected release features"]
fn platform_api_against_the_original_dependencies() -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let roots = ["bald-exiting".to_owned()];
    let flags = ["--release".to_owned()];
    let mut graph = crate::graph::load(repo, &roots, false, &flags)?;
    let scripts = crate::script::collect(repo, &mut graph, &roots, false, &flags)?;
    assert_eq!(scripts["successful"], true);
    let p = &graph["nix"];
    let r = Resolver::new(&graph)?;
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    crate::emit::prepare(&src, "nix", p, &r)?;
    let records = r.discover("nix", p, &src)?;
    let report = apply(&src, "nix", p, &r, &records)?.context("missing path trait")?;
    assert_eq!(report["traits"], json!(["::NixPath"]));
    let edits = report["edits"].as_array().unwrap();
    assert_eq!(edits.iter().filter(|v| v["kind"] == "impl").count(), 6);
    assert_eq!(edits.iter().filter(|v| v["kind"] == "method").count(), 21);
    let changed = fs::read_to_string(src.join("lib.rs"))?;
    for op in ["ptr::copy_nonoverlapping", "MAX_STACK_ALLOCATION", "with_nix_path_allocating(self, f)"] {
        assert!(changed.contains(op));
    }
    let next = r.discover("nix", p, &src)?;
    let views = c_strings::apply(&src, "nix", p, &r, &next)?.context("missing C string views")?;
    assert_eq!(views["edits"].as_array().unwrap().len(), 16);
    for part in ["library", "test"] {
        assert_eq!(views[part]["c_string_calls"], 2);
    }
    eprintln!("{} headers, {} C string views", edits.len(), views["edits"].as_array().unwrap().len());
    Ok(())
}

#[test]
fn shared_input_checks_inline_bounds_where_clauses_and_comments() -> Result<()> {
    for (input, needle) in [
        ("fn one<P: ?Sized + Name>(p:&P)", "P:          Name"),
        ("fn one<P: Name + ?Sized>(p:&P)", "Name         "),
        ("fn one<P>(p:&P) where P:Name /* key */ + ?Sized", "Name /* key */"),
        ("fn one<P: ? /* optional */ Sized + Name>(p:&P)", "/* optional */"),
    ] {
        let mut text = input.to_owned();
        let site = Site { kind: "bound".to_owned(), owner: "::one".to_owned(), details: "P@0@::Name".to_owned() };
        let mut changes = edits(&site, input, false)?;
        changes.sort_by_key(|e| e.span.start);
        for change in changes.into_iter().rev() {
            text.replace_range(change.span, &change.text);
        }
        assert_eq!(text.len(), input.len());
        assert!(text.contains(needle) && text.contains("p: P") && !text.contains("Sized"), "{text}");
        signature(&text)?;
    }
    for (kind, head) in [
        ("bound", "fn one<P: Name>(p:&P)"),
        ("bound", "fn one<P:?Sized+Name+Send>(p:&P)"),
        ("bound", "fn one<'a,P:?Sized+Name>(p:&'a P)"),
        ("bound", "fn one<P:?Sized+Name>(p:&mut P)"),
        ("bound", "fn one<P:?Sized+Name>(p:Option<&P>)"),
        ("method", "fn two(&mut self)"),
        ("method", "fn two<'a>(&'a self)"),
        ("trait", "pub trait Name: Send"),
        ("impl", "impl<T> Name for T"),
        ("impl", "impl Name for &Path"),
    ] {
        let site = Site { kind: kind.to_owned(), owner: "::one".to_owned(), details: "P@0@::Name".to_owned() };
        assert!(edits(&site, head, false).is_err(), "{head}");
    }
    Ok(())
}

fn checked(root: &Path, text: &str) -> Result<Option<Value>> {
    let p = package(root, text)?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let src = root.join("stage");
    crate::emit::prepare(&src, "example", &p, &r)?;
    let records = r.discover("example", &p, &src)?;
    apply(&src, "example", &p, &r, &records)
}

#[test]
fn reject_observed_or_escaping_callback_shapes() -> Result<()> {
    for (text, reason) in [
        (SOURCE.replace("{f(self)}", "{#[cfg(test)] let _=std::mem::size_of::<F>();f(self)}"), "callback may observe"),
        (SOURCE.replace("{f(self)}", "{let _=std::mem::size_of_val(&f);f(self)}"), "callback may observe"),
        (SOURCE.replace("{f(self)}", "{let cb=Box::new(f);cb(self)}"), "callback may observe"),
        (
            SOURCE.replace(
                "one.inspect(|buf|buf.len()+length(two))",
                "let cb=|buf:&[u8]|buf.len()+length(two);one.inspect(cb)",
            ),
            "outside a direct callback",
        ),
    ] {
        let tmp = tempfile::tempdir()?;
        let err = checked(tmp.path(), &text).unwrap_err();
        assert!(format!("{err:#}").contains(reason), "{err:#}");
    }
    Ok(())
}

#[test]
fn require_actual_types_and_resolved_dispatch() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let unrelated = r#"struct Path;
    trait Key{fn value(&self)->usize;}
    impl Key for Path{fn value(&self)->usize{4}}"#;
    assert!(checked(tmp.path(), unrelated)?.is_none());
    let tmp = tempfile::tempdir()?;
    let ty = format!("{SOURCE}\npub struct View<'a,T: ?Sized+Key>(pub &'a T);");
    let err = checked(tmp.path(), &ty).unwrap_err();
    assert!(format!("{err:#}").contains("receiver bound on a type"), "{err:#}");
    let conflict = r#"
    pub trait Key {fn take(&self)->usize;}
    impl Key for std::path::Path{fn take(&self)->usize{1}}
    pub struct Other;
    impl Other{pub fn take(&self)->usize{2}}
    impl Key for Other{fn take(&self)->usize{std::mem::size_of::<Self>()}}
    pub fn f(p:&Other)->usize{p.take()}
    "#;
    let tmp = tempfile::tempdir()?;
    let simple = conflict.replace("std::mem::size_of::<Self>()", "3");
    assert!(checked(tmp.path(), &simple)?.is_some());
    let tmp = tempfile::tempdir()?;
    let err = checked(tmp.path(), conflict).unwrap_err();
    assert!(format!("{err:#}").contains("receiver types or operations changed"), "{err:#}");
    Ok(())
}

const CLIENT: &str = r#"
use std::path::{Path,PathBuf};
fn main(){
    let mut sum=0usize;
    let owned=PathBuf::from("lib/inside.o");
    for n in [0usize,1,15,1023,1024,4097]{
        let bytes=vec![0xfeu8;n];
        let result=shared_key::call(&bytes,Path::new("directory"),&owned);
        assert_eq!(result,n+51);
        assert_eq!(shared_key::chain(owned.as_path(),&bytes[..]),12+2*n);
        sum+=result;
    }
    println!("{}",sum);
}
"#;
