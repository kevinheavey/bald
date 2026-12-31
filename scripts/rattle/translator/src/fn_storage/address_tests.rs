use super::*;
use crate::{
    compare::fixture::{native_client, rust_client},
    graph::Graph,
};

const INPUT: &str = r#"#![deny(unused_unsafe,unused_parens)]
type Slot=usize;
pub struct Operation;
pub type Callback=extern "C" fn(i32)->i32;
pub type Reader=unsafe extern "C" fn(i32)->i32;
impl Operation {
    pub fn observe(f:Callback,g:Reader)->i32{
        fn address_of(p:Callback)->Slot{p as Slot}
        fn as_raw(p:Callback)->usize{p as *const extern "C" fn(i32)->i32 as usize}
        assert_eq!(address_of(f),as_raw(f));
        assert!(address_of(f)!=0);
        let raw=g as *const Reader;
        let address=g as usize;
        assert_eq!(address,raw as usize);
        let again=unsafe{g(17) + (address==(g as Slot)) as i32};
        f(again)
    }
}
"#;

const CLIENT: &str = r#"
extern "C" fn inc(i:i32)->i32{i+1}
unsafe extern "C" fn twice(i:i32)->i32{i*2}
fn main(){println!("{}",addresses::Operation::observe(inc,twice))}
"#;

fn package(tmp: &Path, text: &str) -> Result<Package> {
    let src = tmp.join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), text)?;
    Ok(Package { src, edition: "2021".into(), ..Default::default() })
}

fn build(tmp: &Path, out: &Path) -> Result<(PathBuf, PathBuf, String)> {
    let p = package(tmp, INPUT)?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let (label, edits) = crate::emit::generate(out, "addresses", &p, &BTreeMap::new(), &r)?;
    let calls = edits.iter().find(|e| e["rule"] == "indirect C function calls").context("missing C linkage")?;
    assert_eq!(calls["calls"].as_array().unwrap().len(), 2);
    let build = fs::read_to_string(out.join(label.trim_start_matches("//")).join("BUILD.bazel"))?;
    assert!(build.contains("cc_deps = [],"));
    let change = edits.iter().find(|e| e["rule"] == "C callback addresses").context("missing addresses")?;
    assert_eq!(change["sites"].as_array().unwrap().len(), 5);
    assert_eq!(change["integer_addresses"], 3);
    assert_eq!(change["checked"], json!(["library", "test"]));
    let src = out.join(label.trim_start_matches("//")).join("src/lib.rs");
    let text = fs::read_to_string(&src)?;
    assert_eq!(text.matches("::core::mem::transmute").count(), 5);
    assert!(!text.contains("fn_addr("));
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, INPUT);
    Ok((p.src.join("lib.rs"), src, label))
}

#[test]
fn c_callback_addresses_from_locals_and_nested_functions() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (a, b, _) = build(tmp.path(), tmp.path())?;
    for source in [a, b] {
        rust_client(tmp.path(), &source, "addresses", CLIENT, b"36\n")?;
    }
    Ok(())
}

#[test]
#[ignore = "requires native Rattle and Bazel"]
fn compare_c_pointer_casts_inside_one_linked_image() -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    let tmp = tempfile::tempdir()?;
    let (_, _, label) = build(tmp.path(), &root)?;
    native_client(&root, &label, CLIENT, b"36\n")
}

#[test]
fn unsupported_c_pointer_conversions_are_explicit() -> Result<()> {
    for (body, needle) in [
        (
            "pub fn g(f:extern \"C\" fn())->usize{#[cfg(test)] let _=f as usize;f as usize}",
            "differ between configurations",
        ),
        ("pub fn g(f:unsafe extern \"C\" fn(i32,...))->usize{f as usize}", "direct, fixed"),
        ("pub fn g(f:[extern \"C\" fn();1])->usize{f[0] as usize}", "direct, fixed"),
        ("macro_rules! read{($f:expr)=>{$f as usize}} pub fn g(f:extern \"C\" fn())->usize{read!(f)}", "direct, fixed"),
        (
            "pub const ALL:&str=include_str!(\"lib.rs\");pub fn g(f:extern \"C\" fn())->usize{f as usize}",
            "control changes expanded code",
        ),
    ] {
        let tmp = tempfile::tempdir()?;
        let p = package(tmp.path(), body)?;
        let graph = Graph::new();
        let r = Resolver::new(&graph)?;
        let err = crate::emit::generate(tmp.path(), "addresses", &p, &BTreeMap::new(), &r).unwrap_err();
        assert!(format!("{err:#}").contains(needle), "{err:#}");
        assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, body);
    }
    Ok(())
}

#[test]
#[ignore = "uses the real Linux process dependency and its build script"]
fn system_callback_casts_in_platform_signal_handling() -> Result<()> {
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
    assert!(crate::fn_address::candidate(&records));
    let report = c_address::apply(&src, "nix", p, &r, &records)?;
    let items = report["sites"].as_array().unwrap();
    assert_eq!(items.len(), 3);
    assert_eq!(report["integer_addresses"], 1);
    assert!(items.iter().all(|i| i["file"] == "sys/signal.rs" && i["inside_unsafe"] == true));
    let after = r.discover("nix", p, &src)?;
    assert!(!crate::fn_address::candidate(&after) && !c_address::candidate(&after));
    Ok(())
}

#[test]
fn link_only_invoked_c_pointers() -> Result<()> {
    for (body, ffi) in [
        ("pub fn expose(f:extern \"C\" fn())->usize{f as usize}", false),
        ("pub fn normal(f:fn()){f()}", false),
        ("pub fn take(f:extern \"C\" fn(i32)){f(7)}", true),
        ("pub fn table(fs:&[unsafe extern \"C\" fn(i32)]){unsafe{fs[0](12)}}", true),
    ] {
        let tmp = tempfile::tempdir()?;
        let graph = Graph::new();
        let r = Resolver::new(&graph)?;
        let p = package(tmp.path(), body)?;
        let (label, edits) = crate::emit::generate(tmp.path(), "sample", &p, &BTreeMap::new(), &r)?;
        let build = fs::read_to_string(tmp.path().join(label.trim_start_matches("//")).join("BUILD.bazel"))?;
        assert_eq!(build.contains("cc_deps = [],"), ffi);
        assert_eq!(edits.iter().any(|change| change["rule"] == "indirect C function calls"), ffi);
    }
    Ok(())
}
