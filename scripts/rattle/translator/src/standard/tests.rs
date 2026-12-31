use super::*;
use crate::graph::Graph;

const CASE: &str = r#"
use std::borrow::Cow;
use std::ffi::OsStr;
use core::fmt;
pub struct Id(pub core::num::NonZeroI32);
impl fmt::LowerExp for Id {
    fn fmt(&self,f:&mut fmt::Formatter<'_>)->fmt::Result {self.0.fmt(f)}
}
impl fmt::UpperExp for Id {
    fn fmt(&self,f:&mut fmt::Formatter<'_>)->fmt::Result {self.0.fmt(f)}
}
pub trait View {fn text(&self)->Option<&str>;}
impl<'a> View for Cow<'a,OsStr>{
    fn text(&self)->Option<&str>{(**self).to_str()}
}
#[macro_export]
macro_rules! check_literal {
    ($s:literal) => {{
        ::core::assert!(!::core::iter::Iterator::any(&mut ::core::primitive::str::bytes($s),|b|b==0), "embedded NUL");
    }};
}
pub fn check(){check_literal!("a");}
#[cfg(test)]
#[test] fn additional(){check_literal!("second");}
"#;

fn translate(text: &str) -> Result<(String, Option<Value>)> {
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    fs::create_dir(&src)?;
    let file = src.join("lib.rs");
    fs::write(&file, text)?;
    let p = Package {
        src: src.clone(),
        edition: "2024".into(),
        profile: json!({"debug_assertions":false,"overflow_checks":false}),
        ..Default::default()
    };
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let facts = r.discover("views", &p, &src)?;
    let edit = candidate(&facts).then(|| apply(&src, "views", &p, &r, &facts)).transpose()?;
    Ok((fs::read_to_string(file)?, edit))
}

#[test]
fn retain_formatter_os_borrow_and_expanded_literal_checks() -> Result<()> {
    let (code, report) = translate(CASE)?;
    let report = report.context("missing methods")?;
    assert_eq!(code.matches("self.0.get().fmt(f)").count(), 2);
    assert!(code.contains("::core::convert::AsRef::<::std::ffi::OsStr>::as_ref(self).to_str()"));
    assert!(code.contains("$crate::__rt_str_bytes($s)"));
    assert_eq!(report["sites"].as_array().unwrap().len(), 4);
    assert!(
        report["sites"]
            .as_array()
            .unwrap()
            .iter()
            .any(|s| s["source"] == BYTES && s["library_uses"] == 1 && s["test_uses"] == 2)
    );
    Ok(())
}

#[test]
fn reject_name_collisions_test_changes_and_unrelated_types() -> Result<()> {
    let other = r#"
struct Inner(u32);
impl Inner{fn fmt(&self,n:u32)->u32 { self.0+n }}
pub struct Outer(Inner);
impl Outer{pub fn read(&self)->u32{self.0.fmt(5)}}
"#;
    assert_eq!(translate(other)?, (other.to_owned(), None));
    let duplicate = format!("{CASE}pub fn __rt_str_bytes(){{}}\n");
    let error = translate(&duplicate).unwrap_err();
    assert!(format!("{error:#}").contains("already in use"), "{error:#}");
    let error = translate(&CASE.replace("impl fmt::LowerExp", "#[cfg(test)] impl fmt::LowerExp")).unwrap_err();
    assert!(format!("{error:#}").contains("different standard methods"), "{error:#}");
    // The default panic message includes the expression's source text.
    let implicit = CASE.replace(", \"embedded NUL\"", "");
    let error = translate(&implicit).unwrap_err();
    assert!(format!("{error:#}").contains("changed inlined MIR"), "{error:#}");
    Ok(())
}

#[test]
fn inlining_cannot_hide_a_body_change_or_a_different_callee() -> Result<()> {
    let site =
        Site { end: 1, kind: Kind::Format("UpperExp".into(), "i32".into()), witness: "method".into(), expansions: 1 };
    let sites = Sites::from([(("views.rs".into(), 0), site)]);
    let old = "fn demo() {\n    scope 1 (inlined <core::num::nonzero::NonZero<i32> as core::fmt::UpperExp>::fmt) {\n        let _1: i32;\n        scope 2 (inlined inner) {\n        }\n    }\n    bb0: {\n        return;\n    }\n}\n";
    let new =
        "fn demo() {\n    let _1: i32;\n    scope 1 (inlined inner) {\n    }\n    bb0: {\n        return;\n    }\n}\n";
    mir::compare(old, new, &sites)?;
    for changed in [
        new.replace("inner", "other"),
        new.replace("return", "unreachable"),
        new.replace("i32", "u32"),
        new.replace("scope 1", "scope 2"),
        new.replace("    let", "        let"),
    ] {
        assert!(mir::compare(old, &changed, &sites).is_err());
    }
    Ok(())
}
