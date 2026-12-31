//! A partial C binding can have other consumers that never call C
//! directly. Each gets its own compiler check before the combined one.
use super::tests::package;
use super::*;

const PLATFORM: &str = r#"
mod flags {
    pub const MASK:u32=0xf000;
    pub const REGULAR:u32=0x8000;
    pub const ERR:i32=-17;
    pub const TEST:u16=32768;
    pub type Mode=u32;
    pub type Offset=i64;
    #[repr(C)] pub struct Pair{pub hi:u32,pub lo:u32}
    pub const SENTINEL:*const i8=core::ptr::null();
    pub fn helper()->i32{1}
}
pub use flags::*;
pub use core::ffi::c_int;
unsafe extern "C"{pub fn getpid()->i32;pub fn getppid()->i32;}
"#;
const ALIASES: &str = r#"
pub fn convert(v:usize)->i64 {(v as platform_bits::Offset) as i64}
pub fn index(v:platform_bits::c_int)->platform_bits::c_int{v}
"#;
const MODES: &str = r#"
pub fn regular(flags:platform_bits::Mode)->bool {
    flags & platform_bits::MASK == platform_bits::REGULAR
}
pub fn failure()->i32{platform_bits::ERR}
#[test]fn extra(){assert!(regular(platform_bits::TEST as u32));}
"#;

#[test]
fn scalar_clients_need_their_own_library_and_test_inventory() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let mut graph = Graph::from([("platform_bits".to_owned(), package(root, "api", PLATFORM, true)?)]);
    for (name, body) in [
        ("aliases", ALIASES),
        ("modes", MODES),
        ("runtime", "pub fn current()->i32{unsafe{platform_bits::getpid()}}"),
        ("unused", "pub fn current()->i32{4}"),
        ("mac_only", r#"#[cfg(target_os="macos")]pub fn n()->i32{platform_bits::helper()} pub fn f()->usize{9}"#),
        ("explicit", "extern crate platform_bits as _; pub fn f()->usize{9}"),
        ("indirect", "pub use platform_bits as reexport; pub fn f()->usize{3}"),
        ("test_only", "#[cfg(test)]pub fn n()->i32{platform_bits::ERR}"),
        ("only_record", "pub fn h(x:platform_bits::Pair)->u32{x.hi}"),
        ("sentinel", "pub fn bad()->*const i8{platform_bits::SENTINEL}"),
        ("calls_test", "pub fn x()->i32{platform_bits::ERR} #[test]fn run(){let _=unsafe{platform_bits::getppid()};}"),
        ("body", "pub fn flag()->i32{platform_bits::ERR+platform_bits::helper()}"),
        (
            "test_helper",
            "pub fn err()->i32{platform_bits::ERR} #[cfg(test)]pub fn help()->i32{platform_bits::helper()}",
        ),
    ] {
        graph.insert(name.to_owned(), package(root, name, body, false)?);
    }
    let r = Resolver::new(&graph)?;
    let order = crate::graph::order(&graph);
    let p = project(root, &graph, &order, &r, "platform_bits")?.context("missing declarations")?;
    let ok = ["aliases", "modes", "runtime", "mac_only", "unused", "calls_test"];
    assert_eq!(p.allowed, BTreeSet::from(ok.map(str::to_owned)), "{:?}", p.refused);
    let consumers = &p.report["bindings"]["consumers"];
    for n in ["mac_only", "unused"] {
        assert_eq!(consumers[n]["uses"], json!([]));
        assert_eq!(consumers[n]["unloaded_with_metadata_withheld"], json!(["library", "test"]));
        assert!(consumers[n].get("scalars_only").is_none());
    }
    assert_eq!(consumers["calls_test"]["library_scalar_uses"], json!(["ERR"]));
    assert_eq!(consumers["calls_test"]["additional_test_uses"], json!(["getppid"]));
    assert!(consumers["calls_test"].get("scalars_only").is_none());
    for n in ["aliases", "modes"] {
        assert_eq!(consumers[n]["scalars_only"], true);
        let mir = consumers[n]["checks"]["mir_sha256"].as_array().unwrap();
        assert_eq!(mir.len(), 2);
        assert!(mir.iter().all(|hash| hash.as_str().is_some_and(|s| s.len() == 64)));
    }
    assert!(consumers["runtime"].get("scalars_only").is_none());
    let dir = root.join(p.label.trim_start_matches("//"));
    let src = fs::read_to_string(dir.join("src/lib.rs"))?;
    for (name, from, to, test) in [
        ("aliases", "Offset = i64", "Offset = i32", false),
        ("modes", "i32 = -17", "i32 = -19", false),
        ("modes", "u16 = 32768", "u16 = 17", true),
        ("calls_test", "getppid", "removed_getppid", true),
    ] {
        let changed = src.replace(from, to);
        assert_ne!(changed, src);
        let input = root.join("trial.rs");
        fs::write(&input, changed)?;
        let lib = root.join("libtrial.rmeta");
        r.binding_metadata("platform_bits", &input, &lib)?;
        if test {
            // A library-only check would accept both test mutations.
            r.check_bindings(name, &graph[name], "platform_bits", &lib, false, View::Rust)?;
        }
        assert!(r.check_bindings(name, &graph[name], "platform_bits", &lib, test, View::Rust).is_err());
    }
    let mut labels = BTreeMap::from([("platform_bits".to_owned(), p.label.clone())]);
    let bindings = BTreeMap::from([("platform_bits".into(), p)]);
    for name in ok {
        let inputs = crate::emit::Inputs { contracts: None, bindings: &bindings };
        let (label, _) = crate::emit::generate_checked(root, name, &graph[name], &labels, &r, inputs, &mut vec![])?;
        labels.insert(name.to_owned(), label);
    }
    bindings["platform_bits"].verify(root, &graph, &labels, &BTreeMap::new(), &r, "platform_bits")?;
    Ok(())
}

#[test]
fn scalar_names_alone_cannot_classify_a_rust_dependency_as_c() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let graph = Graph::from([
        ("platform_bits".to_owned(), package(root, "api", PLATFORM, true)?),
        ("modes".into(), package(root, "modes", MODES, false)?),
        ("dormant".into(), package(root, "dormant", "pub fn f()->usize{7}", false)?),
        (
            "only_in_test".into(),
            package(
                root,
                "only_test",
                "pub fn f()->i32{platform_bits::ERR} #[test]fn t(){let _=unsafe{platform_bits::getppid()};}",
                false,
            )?,
        ),
    ]);
    let r = Resolver::new(&graph)?;
    let result = project(root, &graph, &crate::graph::order(&graph), &r, "platform_bits");
    assert!(result.err().is_some_and(|err| format!("{err:#}").contains("no checked library calls")));
    Ok(())
}
