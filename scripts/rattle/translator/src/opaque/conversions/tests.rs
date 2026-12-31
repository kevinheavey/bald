use super::*;
use crate::{emit, graph::Graph};

const LIB: &str = r#"
use core::ffi::c_void;
mod conversion;
mod reg {
    pub(super) struct Token;
    pub(super) struct Arg(pub(super) *mut Token);
    #[inline]
    pub(super) fn raw(p:*mut Token) -> Arg { Arg(p) }
}
macro_rules! consume {
    ($arg:expr)=>{{let value:reg::Arg=$arg.into();value.0}}
}
pub fn select(p:*mut c_void)->*mut u8 {
    consume!(p).cast()
}
pub fn empty()->bool {
    consume!(core::ptr::null::<c_void>()).is_null()
}
"#;
const IMPL: &str = r#"
use crate::reg::{Arg,raw};
impl<T> From<*mut T> for Arg {
    #[inline]
    fn from(p:*mut T)->Self{raw(p.cast())}
}
impl<A> From<*const A> for Arg {
    #[inline]
    fn from(p:*const A)->Self{let q=p as *mut A;raw(q.cast())}
}
"#;

#[test]
fn local_and_null_in_conversion_macros() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let src = root.join("original/src");
    fs::create_dir_all(&src)?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    fs::write(src.join("lib.rs"), LIB)?;
    fs::write(src.join("conversion.rs"), IMPL)?;
    let p = Package {
        src,
        edition: "2024".into(),
        profile: json!({"debug_assertions":false,"overflow_checks":false}),
        ..Default::default()
    };
    let (label, changes) = emit::generate(root, "sample", &p, &BTreeMap::new(), &r)?;
    let dest = root.join(label.trim_start_matches("//")).join("src");
    let record =
        changes.iter().find(|e| e["rule"] == "C void pointer conversions").context("expected pointer conversions")?;
    assert_eq!(record["sites"].as_array().unwrap().len(), 2);
    let code = fs::read_to_string(dest.join("lib.rs"))?;
    assert!(code.contains("consume!((p as *mut ::core::mem::MaybeUninit<::core::ffi::c_void>))"));
    assert!(
        code.contains(
            "consume!((core::ptr::null::<c_void>() as *const ::core::mem::MaybeUninit<::core::ffi::c_void>))"
        )
    );
    assert_eq!(fs::read_to_string(dest.join("conversion.rs"))?, IMPL);
    for bad in [
        "let _=core::mem::size_of::<T>();raw(p.cast())",
        "let _=p.is_null();raw(p.cast())",
        "raw(p.wrapping_add(1).cast())",
    ] {
        fs::write(p.src.join("conversion.rs"), IMPL.replace("raw(p.cast())", bad))?;
        let facts = r.discover("sample", &p, &p.src)?;
        let plan = calls(&p.src, &facts, "original")?;
        assert!(plan.values().any(|c| c.qualifier == "mut" && c.validate().is_err()), "{bad}");
    }
    Ok(())
}

#[test]
fn change_only_selected_type_arguments_in_the_three_scopes() -> Result<()> {
    let site = Conversion {
        end: 12,
        definition: ("impl.rs".into(), 1),
        qualifier: "const".into(),
        parameter: "T".into(),
        target: "reg::Arg".into(),
        module: "m".into(),
        erased: "reg::Token".into(),
    };
    let mut old = String::new();
    for (index, scope) in site.scopes().iter().enumerate() {
        old.push_str(&format!("    scope {index} (inlined {scope}) {{\n    }}\n"));
    }
    old.push_str("    _1 = move _2;\n");
    let calls = Calls::from([(("caller.rs".into(), 0), site)]);
    let new = old.replace("core::ffi::c_void", "core::mem::maybe_uninit::MaybeUninit<core::ffi::c_void>");
    compare(&old, &new, &calls)?;
    for changed in [
        new.replace("*const", "*mut"),
        new.replace("Token", "Other"),
        new.replace("_2", "_3"),
        new.replace("scope 0", "scope 3"),
        old.clone(),
        new.clone() + "\n",
    ] {
        assert!(compare(&old, &changed, &calls).is_err());
    }
    assert!(compare(&old.repeat(2), &new.repeat(2), &calls).is_err());
    Ok(())
}
