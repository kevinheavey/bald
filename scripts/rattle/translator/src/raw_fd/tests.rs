use super::*;
use crate::{
    compare::fixture::{linked_client, rust_graph_client},
    emit,
    graph::Graph,
};

const PROVIDER: &str = r#"
use std::os::fd::IntoRawFd as Take;
pub fn number<T: Take>(item: T) -> i32 { item.into_raw_fd() }
"#;
const OBSERVERS: &str = r#"
pub fn inspect<T: Take>(item: T) -> i32 {
    if core::any::type_name::<T>() == "i32" { 42 } else { item.into_raw_fd() }
}
pub fn size<T: Take>(item: T) -> i32 {
    let len = core::mem::size_of::<T>();
    item.into_raw_fd() + (len as i32)
}
pub fn address<T: Take>(item: T) -> i32 {
    let _ = core::hint::black_box(core::ptr::from_ref(&item));
    item.into_raw_fd()
}
pub fn destroy<T: Take>(item: T) -> i32 { drop(item); 5 }
"#;
const CLIENT: &str = r#"
use descriptor::number as value;
const FIRST: i32 = 1;
pub fn read(fd: i32) -> (i32, i32, i32, i32) {
    (value(fd), value(/* raw */ FIRST), value(-1), value(11))
}
"#;
const DRIVER: &str = r#"fn main() {
    for n in [0, 1, 2, -1, -9, i32::MIN, i32::MAX] {
        assert_eq!(device::read(n), (n, 1, -1, 11));
    }
    println!("checked");
}"#;

fn input(root: &Path, provider: &str, client: &str) -> Result<Graph> {
    let mut graph = Graph::new();
    for (id, lib) in [("descriptor", provider), ("device", client)] {
        let src = root.join(id).join("src");
        fs::create_dir_all(&src)?;
        fs::write(src.join("lib.rs"), lib)?;
        let mut p = Package { src, edition: "2024".into(), ..Default::default() };
        if id == "device" {
            p.deps.insert("descriptor".into());
        }
        graph.insert(id.into(), p);
    }
    Ok(graph)
}

fn exercise(root: &Path, native: bool) -> Result<()> {
    let d = tempfile::tempdir()?;
    let graph = input(d.path(), PROVIDER, CLIENT)?;
    let r = Resolver::new(&graph)?;
    let (provider, _) = emit::generate(root, "descriptor", &graph["descriptor"], &BTreeMap::new(), &r)?;
    let labels = BTreeMap::from([("descriptor".to_owned(), provider)]);
    let (label, edits) = emit::generate(root, "device", &graph["device"], &labels, &r)?;
    let info = edits.iter().find(|e| e["rule"] == RULE).context("missing descriptor transfer")?;
    assert_eq!(info["sites"].as_array().unwrap().len(), 4);
    let path = root.join(label.trim_start_matches("//")).join("src");
    let actual = fs::read_to_string(path.join("lib.rs"))?;
    let mut expected = CLIENT.to_owned();
    for arg in ["fd", "FIRST", "-1", "11"] {
        let comment = if arg == "FIRST" { "/* raw */ " } else { "" };
        expected = expected.replace(&format!("value({comment}{arg})"), &format!("value({comment}{PREFIX}{arg}))"));
    }
    assert_eq!(actual, format!("{expected}\n{ADAPTER}"));
    assert_eq!(fs::read_to_string(graph["device"].src.join("lib.rs"))?, CLIENT);
    rust_graph_client(&graph, &r, "device", DRIVER, b"checked\n")?;
    let mut rewritten = graph.clone();
    rewritten.get_mut("device").unwrap().src = path;
    rust_graph_client(&rewritten, &Resolver::new(&rewritten)?, "device", DRIVER, b"checked\n")?;
    if native {
        linked_client(root, &label, DRIVER, b"checked\n", "cc_deps=[],", |_| Ok(()))?;
    }
    Ok(())
}

#[test]
fn transfers_signed_numbers_without_acquiring_ownership() -> Result<()> {
    exercise(tempfile::tempdir()?.path(), false)
}

#[test]
#[ignore = "requires Rattle and Bazel for the unproved client"]
fn native_descriptor_transfer() -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    exercise(&root, true)
}

#[test]
fn reject_observations_and_indirect_or_expanded_operands() -> Result<()> {
    let d = tempfile::tempdir()?;
    let graph = input(d.path(), &format!("{PROVIDER}{OBSERVERS}"), CLIENT)?;
    let r = Resolver::new(&graph)?;
    let p = &graph["device"];
    let file = p.src.join("lib.rs");
    for value in [
        "descriptor::inspect(fd)",
        "descriptor::size(fd)",
        "descriptor::address(fd)",
        "descriptor::destroy(fd)",
        "value::<i32>(fd)",
        "value(core::hint::black_box(fd))",
        "{ macro_rules! take { () => { value(fd) } } take!() }",
    ] {
        fs::write(&file, CLIENT.replace("value(fd)", value))?;
        let rows = r.discover("device", p, &p.src)?;
        assert!(rows.contains("raw_fd_unknown\t"), "unexpected approval for {value}");
        assert!(inventory(&p.src, &rows, "direct").is_err());
    }
    Ok(())
}

#[test]
fn never_change_owners_or_lookalike_traits() -> Result<()> {
    let d = tempfile::tempdir()?;
    let graph = input(
        d.path(),
        PROVIDER,
        r#"
        use std::os::fd::OwnedFd;
        pub fn owned(fd:OwnedFd) -> i32 { descriptor::number(fd) }
        trait IntoRawFd { fn into_raw_fd(self) -> i32; }
        impl IntoRawFd for i32 { fn into_raw_fd(self)->i32 { self+1 } }
        fn convert<T:IntoRawFd>(item:T) -> i32 { item.into_raw_fd() }
        pub fn similar(value: i32) -> i32 { convert(value) }
    "#,
    )?;
    let r = Resolver::new(&graph)?;
    let p = &graph["device"];
    assert!(!candidate(&r.discover("device", p, &p.src)?));
    Ok(())
}

#[test]
fn require_same_sites_and_a_fresh_name() -> Result<()> {
    let d = tempfile::tempdir()?;
    let graph = input(d.path(), PROVIDER, CLIENT)?;
    let r = Resolver::new(&graph)?;
    let p = &graph["device"];
    let file = p.src.join("lib.rs");
    for (extra, why) in [
        ("#[cfg(test)] fn other() { let _ = value(5); }", "different raw descriptor calls"),
        ("struct __BaldRawFd;", "reserved raw descriptor name"),
    ] {
        let src = format!("{CLIENT}\n{extra}");
        fs::write(&file, &src)?;
        let err = apply(&p.src, "device", p, &r).unwrap_err();
        assert!(format!("{err:#}").contains(why), "{err:#}");
        assert_eq!(fs::read_to_string(&file)?, src);
    }
    Ok(())
}

#[test]
fn reject_a_late_change_to_the_adapter_or_selected_call() -> Result<()> {
    let d = tempfile::tempdir()?;
    let mut input_text = CLIENT.to_string();
    input_text.push_str("const OTHER: i32 = 2;");
    let graph = input(d.path(), PROVIDER, &input_text)?;
    let r = Resolver::new(&graph)?;
    let p = &graph["device"];
    let file = p.src.join("lib.rs");
    let (_, checked) = apply(&p.src, "device", p, &r)?;
    let check = || checked.recheck(&p.src, "device", p, &r);
    check()?;
    let text = fs::read_to_string(&file)?;
    fs::write(&file, text.replace("RawFd(FIRST)", "RawFd(OTHER)"))?;
    assert!(check().unwrap_err().to_string().contains("changed final raw descriptor transfer"));
    fs::write(&file, text.replace("FIRST: i32 = 1", "FIRST: i32 = 2"))?;
    assert!(check().unwrap_err().to_string().contains("changed final raw descriptor transfer"));
    fs::write(&file, text.replace("self.0", "self.0 + 1"))?;
    assert!(check().unwrap_err().to_string().contains("changed raw descriptor adapter"));
    Ok(())
}

const REFERENCE: &str = "pub mod api { pub const CHANNEL: i32 = -9; } pub use api::CHANNEL; pub const CHECK: i32 = 17;";
const IMPORT: &str = "pub fn read() -> (i32,i32) { (descriptor::number(platform::CHANNEL), platform::CHECK) }";

fn inspect_projection(source: &str) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let d = tmp.path();
    let mut graph = input(d, PROVIDER, IMPORT)?;
    let lib = d.join("platform/src");
    fs::create_dir_all(&lib)?;
    fs::write(lib.join("lib.rs"), REFERENCE)?;
    graph.insert("platform".into(), Package { src: lib, edition: "2024".into(), ..Default::default() });
    graph.get_mut("device").unwrap().deps.insert("platform".into());
    let r = Resolver::new(&graph)?;
    let p = &graph["device"];
    let src = d.join("staged/src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), IMPORT)?;
    let answer = d.join("projected.rs");
    fs::write(&answer, source)?;
    let staged = d.join("libplatform.rmeta");
    r.binding_metadata("platform", &answer, &staged)?;
    r.install_packed_binding("platform", &staged)?;
    let (edit, validation) = apply(&src, "device", p, &r)?;
    assert_eq!(edit["sites"][0]["constant"], json!({"path":"platform::api::CHANNEL","value":-9}));
    r.check_overlay(crate::resolve::Layer::Packed, "device", p, &src, &Default::default())?;
    fs::write(d.join("staged/packed.json"), "{}")?;
    let projected = validation.recheck(&src, "device", p, &r)?;
    assert_eq!(projected.len(), 1);
    let source = edit["sites"][0]["source"].as_str().unwrap();
    assert_ne!(projected[source], source);
    assert!(projected[source].starts_with("platform:"));
    Ok(())
}

#[test]
fn checked_binding_projection_preserves_the_constant() -> Result<()> {
    inspect_projection(REFERENCE)?;
    for changed in [REFERENCE.replace("-9", "9"), REFERENCE.replace("api", "other")] {
        let err = inspect_projection(&changed).unwrap_err();
        assert!(format!("{err:#}").contains("changed final raw descriptor transfer"), "{err:#}");
    }
    // Also verify the rest of the projected provider. Checking only the
    // selected descriptor would miss a change to a sibling import.
    let err = inspect_projection(&REFERENCE.replace("17", "18")).unwrap_err();
    assert!(format!("{err:#}").contains("resolved declarations changed for device"), "{err:#}");
    Ok(())
}
