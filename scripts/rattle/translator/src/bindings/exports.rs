//! Re-exporting one name can expose two namespaces. Check the public
//! surface separately from call sites, including unused declarations.
use super::tests::package;
use super::*;

#[test]
fn named_imports_preserve_namespaces_renames_and_test_only_exports() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let provider = package(
        root,
        "platform_bits",
        r#"
        mod storage{
            #[derive(Clone,Copy)] #[repr(C)] pub struct getpid { pub word:u32 }
            pub type Count=u32;
            pub const END:i32=-23;
            pub const TEST:u16=19;
            pub const FLOAT:f32=2.0;
        }
        mod runtime { unsafe extern "C" {pub fn getpid()->i32;} }
        pub use storage::*;
        pub use runtime::*;
        pub use core::ffi::c_int;
    "#,
        true,
    )?;
    let mut g = Graph::from([("platform_bits".into(), provider)]);
    let source = r#"
        pub mod api {
            pub use platform_bits::{END as STOP,Count as Length,getpid as Info,c_int as Int};
            #[cfg(test)] pub use platform_bits::TEST;
        }
        pub fn run()->i32 {unsafe{api::Info()}}
    "#;
    for (name, code) in [
        ("client", source),
        ("floating", "pub use platform_bits::FLOAT; pub fn f()->i32{unsafe{platform_bits::getpid()}}"),
        ("wild", "pub use platform_bits::*; pub fn f()->i32{unsafe{getpid()}}"),
        ("address", "pub use platform_bits::getpid as Id; pub fn f()->usize{unsafe{Id();}Id as usize}"),
        ("module", "pub use platform_bits as bits; pub fn f()->i32{unsafe{bits::getpid()}}"),
    ] {
        g.insert(name.into(), package(root, name, code, false)?);
    }
    let r = Resolver::new(&g)?;
    let p = project(root, &g, &crate::graph::order(&g), &r, "platform_bits")?.context("missing named imports")?;
    assert_eq!(p.allowed, BTreeSet::from(["client".into()]), "{:?}", p.refused);
    assert_eq!(p.refused.len(), 4);
    let bindings = &p.report["bindings"];
    let surface = &bindings["consumers"]["client"]["exports"];
    let library = surface["library"].as_array().context("missing library imports")?;
    let tests = surface["test"].as_array().context("missing test imports")?;
    assert_eq!(library.len(), 5, "{surface}");
    assert_eq!(tests.len(), 6, "{surface}");
    for (ty, origin) in [("function", "runtime"), ("record", "storage")] {
        assert!(
            library.contains(
                &json!({"module":"api","name":"Info","kind":ty,"source_module":origin,"source_name":"getpid"})
            )
        );
    }
    assert!(library.iter().any(|v| v["name"] == "Int" && v["kind"] == "core-alias"));
    assert!(tests.iter().any(|v| v["name"] == "TEST" && v["kind"] == "constant"));
    let decl = &bindings["declarations"];
    assert_eq!(decl["END"]["item"], "pub const END: i32 = -23;");
    assert_eq!(decl["TEST"]["item"], "pub const TEST: u16 = 19;");
    assert!(decl["FLOAT"].is_null());
    // A constant not read by this caller would escape a MIR-only comparison.
    let code = fs::read_to_string(root.join(p.label.trim_start_matches("//")).join("src/lib.rs"))?;
    for (before, after, test) in [
        ("i32 = -23", "i32 = -9", false),
        ("Count = u32", "Count = i32", false),
        ("u16 = 19", "u16 = 23", true),
        ("word: u32", "word: i32", false),
    ] {
        let bad = code.replace(before, after);
        assert_ne!(bad, code, "{before} in {code}");
        let src = root.join("trial.rs");
        fs::write(&src, bad)?;
        let lib = root.join("libtrial.rmeta");
        r.binding_metadata("platform_bits", &src, &lib)?;
        let err = r.check_bindings("client", &g["client"], "platform_bits", &lib, test, View::Rust).unwrap_err();
        assert!(format!("{err:#}").contains("resolved declarations changed"), "{err:#}");
    }
    Ok(())
}

#[test]
fn exports_need_the_right_namespace_and_original_module_in_each_build() -> Result<()> {
    let runtime = Runtime::load()?;
    let value = "function\t\tgetpid\t\ti32\nconstant\tflags\tMARK\ti32\t9\n";
    let public = "export\tapi\tID\tconstant\tflags\tMARK\n";
    let check = |declarations: &str, imports: &str| {
        let mut items = Request::new();
        demand(&mut items, &runtime, "api", &format!("{declarations}{imports}complete\tapi"), &Bodies::default())
    };
    check(value, public)?;
    for other in [
        public.replace("flags", "other"),
        public.replace("constant", "alias"),
        public.repeat(2),
        public.replace("api", "a::!"),
        public.replace("ID", "i32"),
        public.replace("constant", "macro"),
    ] {
        assert!(check(value, &other).is_err(), "{other}");
    }
    assert!(check("", public).is_err());
    Ok(())
}
