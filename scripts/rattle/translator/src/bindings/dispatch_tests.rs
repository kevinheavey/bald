//! A directly called C variadic and an inherited Rust override share
//! one caller. The optimized fold never calls next, and its result is
//! passed through the fixed declaration to the C runtime.
use super::tests::package;
use super::*;
use crate::compare::fixture::{native_c_client, rust_graph_client};

const SYSTEM: &str = r#"
unsafe extern "C"{pub fn snprintf(out:*mut i8,n:usize,fmt:*const i8,...)->i32;}
"#;
pub(super) const METER: &str = r#"
pub struct Meter;
impl Iterator for Meter {
    type Item=u32;
    fn next(&mut self)->Option<u32> { panic!("default iteration") }
    fn fold<B,F:FnMut(B,u32)->B>(self,init:B,mut f:F)->B { f(init,37) }
}
"#;
const USER: &str = r#"
use platform_bits::snprintf as write_int;
fn total<I:Iterator<Item=u32>>(input:I)->u32 {input.fold(5u32,|a,b|a+b)}
pub fn run()->u8{
    let value=total(meter::Meter);
    let mut buf=[0u8;4];
    let n=unsafe{write_int(buf.as_mut_ptr().cast(),buf.len(),c"%u".as_ptr(),value)};
    assert_eq!(n,2);
    assert_eq!(buf[0],b'4');
    assert_eq!(buf[2],0);
    buf[1]
}
#[test]fn signed(){
    assert_eq!(run(),b'2');
    let mut buf=[0u8;4];
    let n=unsafe{write_int(buf.as_mut_ptr().cast(),buf.len(),c"%d".as_ptr(),-7i32)};
    assert_eq!(n,2);
}
"#;

fn combined(root: &Path, native: bool) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let api = package(tmp.path(), "api", SYSTEM, true)?;
    let mut dep = package(tmp.path(), "meter", METER, false)?;
    dep.deps.clear();
    let mut user = package(tmp.path(), "output", USER, false)?;
    user.deps.insert("meter".into());
    let graph = Graph::from([("meter".into(), dep), ("platform_bits".into(), api), ("output".into(), user)]);
    let resolver = Resolver::new(&graph)?;
    let projection = project(root, &graph, &crate::graph::order(&graph), &resolver, "platform_bits")?
        .context("missing C projection")?;
    assert!(projection.allowed.contains("output"), "{:?}", projection.refused);
    let mut labels = BTreeMap::from([("platform_bits".to_owned(), projection.label.clone())]);
    let bindings = BTreeMap::from([("platform_bits".into(), projection)]);
    let (dep, _) = crate::emit::generate(root, "meter", &graph["meter"], &labels, &resolver)?;
    labels.insert("meter".into(), dep);
    let inputs = crate::emit::Inputs { contracts: None, bindings: &bindings };
    let (label, changes) =
        crate::emit::generate_checked(root, "output", &graph["output"], &labels, &resolver, inputs, &mut vec![])?;
    let dir = root.join(label.trim_start_matches("//"));
    let source = fs::read_to_string(dir.join("src/lib.rs"))?;
    assert!(source.contains("::meter::__bald_dispatch"));
    assert!(source.contains("::platform_bits::snprintf_rattle_va_"));
    let edit = |rule: &str| changes.iter().find(|e| e["rule"] == rule).unwrap();
    let calls = edit(CALL_RULE);
    let dispatch = edit("resolved method forwarding");
    assert_eq!(calls["sites"].as_array().unwrap().len(), 1);
    assert_eq!(calls["sites"][0]["promoted"], json!(["u32"]));
    assert_eq!(calls["dispatch"]["concrete"], dispatch["original_concrete"]);
    assert_eq!(calls["dispatch"]["tracked_references"], dispatch["tracked_references"]);
    let inventories = calls["dispatch"]["concrete"].as_array().unwrap();
    assert_eq!(inventories.len(), 2);
    assert!(
        inventories.iter().all(|mode| mode.as_object().is_some_and(|m| m.len() == 1
            && m.iter()
                .all(|(key, count)| key.starts_with("meter:") && key.ends_with(" Iterator::fold") && count == 1))),
        "{inventories:?}"
    );
    labels.insert("output".into(), label.clone());
    let projection = &bindings["platform_bits"];
    let mut edits = BTreeMap::from([("output".to_owned(), changes)]);
    projection.verify(root, &graph, &labels, &edits, &resolver, "platform_bits")?;
    let change = edits.get_mut("output").unwrap().iter_mut().find(|e| e["rule"] == CALL_RULE).unwrap();
    change["dispatch"]["concrete"][1] = json!([]);
    let err = projection.verify(root, &graph, &labels, &edits, &resolver, "platform_bits").unwrap_err();
    assert!(format!("{err:#}").contains("differs from checked package"), "{err:#}");
    let check = crate::resolve::CallCheck {
        resolver: &resolver,
        name: "output",
        package: &graph["output"],
        provider: "platform_bits",
        source: &dir.join("src"),
    };
    let err = projection.specialize(&check, None).unwrap_err();
    assert!(format!("{err:#}").contains("missing or stale dispatch"), "{err:#}");
    if native {
        let caller = "fn main(){assert_eq!(output::run(),b'2');}";
        rust_graph_client(&graph, &resolver, "output", caller, b"")?;
        native_c_client(root, &label, caller, b"")?;
    }
    Ok(())
}

#[test]
fn fixed_c_imports_recheck_the_forwarded_iterator() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    combined(tmp.path(), false)
}

#[test]
#[ignore = "Rust, Rattle, Bazel and the Linux C runtime"]
fn execute_the_forwarded_call_and_c_formatting() -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    combined(&root, true)
}
