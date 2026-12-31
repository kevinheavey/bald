use super::tests::package;
use super::*;
use crate::compare::fixture::{native_client, rust_client};
use crate::graph::Graph;

const SOURCE: &str = r#"use std::ffi::CStr;
pub fn pointer<S: AsRef<CStr>>(s:&S)->*const std::ffi::c_char{
    s.as_ref().as_ptr()
}
pub fn lengths<S,T>(xs:&[S],ys:&[T])->usize
where S: AsRef<std::ffi::CStr>, T: ::core::convert::AsRef<CStr>{
    let mut n=0;
    for x in xs { n+=x.as_ref().to_bytes().len(); }
    for y in ys { n+=y.as_ref().to_bytes_with_nul().len(); }
    n
}
pub fn inspect(s:&CStr)->usize{s.to_bytes().len()}
"#;

const CLIENT: &str = r#"
use std::borrow::Cow;
use std::ffi::{CStr,CString};
fn main(){
    let bytes=[0xfeu8,1,0];
    let borrowed=CStr::from_bytes_with_nul(&bytes).unwrap();
    let own=CString::new(vec![7u8,8,9,10]).unwrap();
    let p=borrowed.as_ptr();
    let q=own.as_c_str().as_ptr();
    assert_eq!(c_view::pointer(&borrowed),p);
    assert_eq!(c_view::pointer(&&borrowed),p);
    assert_eq!(c_view::pointer(&own),q);
    assert_eq!(c_view::pointer(&&own),q);
    let mut own=own;
    assert_eq!(c_view::pointer(&&mut own),q);
    let a:Cow<'_, CStr>=Cow::Borrowed(borrowed);
    let b:Cow<'_, CStr>=Cow::Owned(own);
    assert_eq!(c_view::pointer(&a),p);
    assert_eq!(c_view::pointer(&b),q);
    let len=c_view::lengths(&[borrowed],&[a,b]);
    assert_eq!(len,10);
    println!("{}",len);
}
"#;

fn translate(tmp: &Path, out: &Path) -> Result<(Graph, String)> {
    let p = package(tmp, SOURCE)?;
    let name = "c-view";
    let g = Graph::from([(name.to_owned(), p)]);
    let r = Resolver::new(&g)?;
    let (label, changes) = crate::emit::generate(out, name, &g[name], &BTreeMap::new(), &r)?;
    let report = changes.iter().find(|r| r["rule"] == "C string views").context("missing C string views")?;
    assert_eq!(report["classification"], "experimental");
    assert_eq!(report["edits"].as_array().unwrap().len(), 3);
    for key in ["library", "test"] {
        assert_eq!(report[key]["signatures"], 2);
        assert_eq!(report[key]["c_string_calls"], 3);
    }
    let text = fs::read_to_string(out.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert_eq!(text.matches("crate::__bald_c_str::AsCStr").count(), 3);
    assert!(text.contains("s.as_ref().as_ptr()") && text.contains("y.as_ref().to_bytes_with_nul()"));
    assert_eq!(fs::read_to_string(g[name].src.join("lib.rs"))?, SOURCE);
    drop(r);
    Ok((g, label))
}

#[test]
fn c_string_storage_and_lifetimes() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (graph, label) = translate(tmp.path(), tmp.path())?;
    let staged = tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs");
    for source in [graph["c-view"].src.join("lib.rs"), staged] {
        rust_client(tmp.path(), &source, "c_view", CLIENT, b"10\n")?;
    }
    Ok(())
}

#[test]
#[ignore = "uses real Rattle, Bazel and its prebuilt standard library"]
fn c_strings_preserve_pointer_identity_in_rattle() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (root, _tools) = crate::staging::workspace()?;
    let (_graph, label) = translate(tmp.path(), &root)?;
    native_client(&root, &label, CLIENT, b"10\n")
}

fn change(text: &str) -> Result<Option<Value>> {
    let tmp = tempfile::tempdir()?;
    let p = package(tmp.path(), text)?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let src = tmp.path().join("copy");
    crate::emit::prepare(&src, "example", &p, &r)?;
    let records = r.discover("example", &p, &src)?;
    c_strings::apply(&src, "example", &p, &r, &records)
}

#[test]
fn distinguish_standard_predicates_from_similar_user_types() -> Result<()> {
    for body in [
        "pub struct CStr; pub fn f<S:AsRef<CStr>>(_:S){}",
        "pub trait AsRef<T:?Sized>{} pub fn f<S:AsRef<std::ffi::CStr>>(_:S){}",
        "pub fn f<S:AsRef<std::ffi::OsStr>>(_:S){}",
    ] {
        assert!(change(body)?.is_none());
    }
    let alias =
        "use core::convert::AsRef as View; use std::ffi::CStr as Name; pub fn f<S:View<Name>>(s:&S)->&Name{s.as_ref()}";
    assert_eq!(change(alias)?.context("missing alias")?["library"]["c_string_calls"], 1);

    for (body, reason) in [
        ("use std::ffi::CStr; pub fn f<T:AsRef<CStr>+?Sized>(s:&T)->&CStr{s.as_ref()}", "unsized C string"),
        ("use std::ffi::CStr; pub fn f<T:AsRef<CStr>>(_:T){} mod __bald_c_str{}", "existing or missing"),
        (
            "use std::ffi::{CStr,CString}; pub fn f<T:AsRef<CStr>>(_:T){} struct Wrap(CString); impl AsRef<CStr> for Wrap{fn as_ref(&self)->&CStr{self.0.as_c_str()}}",
            "local AsRef<CStr>",
        ),
        (
            "use std::ffi::CStr; #[cfg(test)] pub fn g<T:AsRef<CStr>>(_:T){} pub fn f<T:AsRef<CStr>>(_:T){}",
            "different C string bounds",
        ),
    ] {
        let why = change(body).unwrap_err();
        assert!(format!("{why:#}").contains(reason), "{why:#}");
    }
    Ok(())
}
