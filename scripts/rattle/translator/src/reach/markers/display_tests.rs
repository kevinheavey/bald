use super::super::*;
use super::dyn_format;
use crate::resolve::Resolver;

const SOURCE: &str = r#"
use std::fmt::{self,Display};
pub trait Describe {
    fn fmt(&self,out:&mut fmt::Formatter<'_>)->fmt::Result;
}
impl Display for dyn Describe + '_ {
    fn fmt(&self,out:&mut fmt::Formatter<'_>)->fmt::Result{
        Describe::fmt(self,out)
    }
}
struct Description<'a>(&'a str);
impl Describe for Description<'_>{
    fn fmt(&self,out:&mut fmt::Formatter<'_>)->fmt::Result{
        out.pad(self.0)
    }
}
pub fn describe(s:&str)->String{
    let source=Description(s);
    let value:&dyn Describe=&source;
    format!("[{:>7.3}]/{}",value,value)
}
"#;
const CLIENT: &str = r#"
fn main(){
    for s in ["a", "delayed", "πβδε", ""]{
        println!("{}", describe::describe(s));
    }
}
"#;

#[test]
fn only_direct_display_forwarding_survives_the_application_check() -> Result<()> {
    check(false)
}

#[test]
#[ignore = "runs disposable formatting clients with the staged Rattle toolchain"]
fn run_borrowed_display_in_both_languages() -> Result<()> {
    check(true)
}

fn check(native: bool) -> Result<()> {
    let root = tempfile::tempdir()?;
    let base = root.path();
    let source = base.join("describe/src");
    fs::create_dir_all(&source)?;
    fs::write(base.join("describe/Cargo.toml"), "[package]\nname='describe'\nversion='0.1.0'\nedition='2024'\n")?;
    let lib = source.join("lib.rs");
    fs::write(&lib, SOURCE)?;
    let app = super::tests::consumer(base, "describe={path='../describe'}", CLIENT)?;
    let unit = String::from("describe");
    let wrapper = base.join("compiler");
    build_wrapper(&wrapper)?;
    let flags = ["--release".into()];
    let graph = graph::load(&app, &["consumer".into()], false, &flags)?;
    let r = Resolver::new(&graph)?;
    let capture = |name: &str, body: Option<&str>| -> Result<PathBuf> {
        let dir = base.join(name);
        if let Some(code) = body {
            let path = dir.join("overlay").join(lib.strip_prefix("/")?);
            fs::create_dir_all(path.parent().unwrap())?;
            fs::write(path, code)?;
            fs::write(dir.join("bindings-only"), "")?;
        }
        trace_for(&app, &wrapper, &dir, "consumer", &flags, std::slice::from_ref(&unit))?;
        Ok(dir)
    };
    let before = capture("before", None)?;
    let p = crate::resources::snapshot(&graph[&unit], &base.join("copy"))?;
    let edit = dyn_format::apply(&before, &source, &unit, &p, &r)?.context("missing forwarding receiver")?;
    let text = fs::read_to_string(p.src.join("lib.rs"))?;
    assert_eq!(
        text,
        SOURCE.replace("dyn Describe + '_", "&(dyn Describe + '_)").replace("fmt(self,out)", "fmt(*self,out)")
    );
    let after = capture("after", Some(&text))?;
    let changes = BTreeMap::from([(unit.clone(), (&unit, Layout::Display(Box::new(edit))))]);
    let validate = |dir: &Path| layout::validate(&before, dir, &BTreeMap::new(), &changes);
    validate(&after)?;
    if native {
        use crate::compare::fixture::{linked_client, rust_client};
        let src = &source;
        let (root, _) = crate::staging::workspace()?;
        let (label, _) = crate::emit::generate(&root, "describe", &p, &BTreeMap::new(), &r)?;
        let expected = "[      a]/a\n[    del]/delayed\n[    πβδ]/πβδε\n[       ]/\n".as_bytes();
        rust_client(base, &src.join("lib.rs"), "describe", CLIENT, expected)?;
        return linked_client(&root, &label, CLIENT, expected, "cc_deps=[],", |_| Ok(()));
    }
    let marker = after.join("describe.markers");
    let headers = fs::read_to_string(&marker)?;
    let modified = headers.replace("display_borrow\t", "impl\t");
    assert_ne!(modified, headers);
    fs::write(&marker, &modified)?;
    ensure!(validate(&after).is_err(), "accepted an unverified display target");
    fs::write(&marker, headers)?;
    let wrong = text.replace("Describe::fmt(*self,out)", "out.write_str(\"changed\")");
    let wrong = capture("changed", Some(&wrong))?;
    ensure!(validate(&wrong).is_err(), "accepted changed formatting");
    fs::write(
        app.join("src/main.rs"),
        "fn need<T:?Sized+std::fmt::Display>(){} fn main(){need::<dyn describe::Describe>();}",
    )?;
    capture("direct", None)?;
    let err = capture("unsized", Some(&text)).unwrap_err();
    ensure!(format!("{err:#}").contains("Display"), "unexpected failure {err:#}");
    Ok(())
}
