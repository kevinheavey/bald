use super::*;
use crate::graph::Graph;

const VIEWS: &str = r#"
use std::path::Path;
pub fn direct(input:&str)->&Path{input.as_ref()}
pub fn checked(input:&[u8])->Result<&Path,std::str::Utf8Error>{
    std::str::from_utf8(input).map(AsRef::as_ref)
}
pub fn existing(s:&str)->&Path{Path::new(s)}
"#;
const CLIENT: &str = r#"
fn main(){
    for s in ["","x","//dir//./part/","../relative","a\0b","δ🚪"]{
        let expected=std::path::Path::new(s);
        let p=paths::direct(s);
        let q=paths::checked(s.as_bytes()).unwrap();
        assert_eq!(p.as_os_str(),expected.as_os_str());
        assert_eq!(q.as_os_str(),expected.as_os_str());
        assert_eq!(paths::existing(s),p);
        assert_eq!(p.to_str().unwrap().as_ptr(),s.as_ptr());
        assert_eq!(q.to_str().unwrap().as_ptr(),s.as_ptr());
    }
    assert_eq!(paths::checked(&[97,0xff]).unwrap_err().valid_up_to(),1);
    println!("six borrowed paths and one invalid sequence");
}
"#;
fn library(root: &Path, text: &str) -> Result<Package> {
    let src = root.join("original/src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), text)?;
    Ok(Package {
        src,
        edition: "2024".into(),
        profile: json!({"debug_assertions":false,"overflow_checks":false}),
        ..Default::default()
    })
}

#[test]
fn select_standard_receiver_and_result_function_item() -> Result<()> {
    let root = tempfile::tempdir()?;
    let p = library(root.path(), VIEWS)?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let (label, report) = crate::emit::generate(root.path(), "paths", &p, &BTreeMap::new(), &r)?;
    let text = fs::read_to_string(root.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert_eq!(
        text,
        VIEWS
            .replace("input.as_ref()", "::std::path::Path::new(input)")
            .replace(".map(AsRef::as_ref)", ".map(::std::path::Path::new)")
    );
    let edit = report.iter().find(|v| v["rule"] == "borrow a path from str").context("missing path change")?;
    assert_eq!(edit["sites"].as_array().unwrap().len(), 2);
    Ok(())
}

#[test]
fn leave_other_conversions_and_adapters_to_their_implementors() -> Result<()> {
    let root = tempfile::tempdir()?;
    let text = r#"
use std::path::Path;
pub struct Other(String);
impl AsRef<Path> for Other{fn as_ref(&self)->&Path{Path::new("other")}}
pub fn custom(s:&Other)->&Path{s.as_ref()}
pub fn string(s:&String)->&Path{s.as_ref()}
pub fn bytes(s:&str)->&[u8]{s.as_ref()}
pub fn not_result(s:Option<&str>)->Option<&Path>{s.map(AsRef::as_ref)}
pub fn already(s:&str)->&Path{Path::new(s)}
macro_rules! view{($s:expr)=>{$s.as_ref()}}
pub fn expansion(s:&str)->&Path{view!(s)}
"#;
    let p = library(root.path(), text)?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    ensure!(!path::candidate(&r.discover("paths", &p, &p.src)?));
    let text = format!("{VIEWS}\n#[cfg(test)] fn extra(s:&str)->&Path{{s.as_ref()}}");
    let p = library(root.path(), &text)?;
    let rows = r.discover("paths", &p, &p.src)?;
    let err = path::apply(&p.src, "paths", &p, &r, &rows).unwrap_err();
    ensure!(format!("{err:#}").contains("inconsistent test"), "{err:#}");
    Ok(())
}

#[test]
#[ignore = "runs Rust and translated borrowed path clients with the staged Rattle toolchain"]
fn paths_preserve_bytes_borrow_and_utf8_errors() -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    let temp = tempfile::tempdir()?;
    let p = library(temp.path(), VIEWS)?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let (label, _) = crate::emit::generate(&root, "paths", &p, &BTreeMap::new(), &r)?;
    let expected = b"six borrowed paths and one invalid sequence\n";
    crate::compare::fixture::rust_client(temp.path(), &p.src.join("lib.rs"), "paths", CLIENT, expected)?;
    crate::compare::fixture::linked_client(&root, &label, CLIENT, expected, "cc_deps=[],", |_| Ok(()))
}
