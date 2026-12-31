use super::*;
use crate::{emit, graph::Graph};

const INPUT: &str = r#"
pub trait Source<T: Copy> {
    fn data(&self) -> &[T];
    /// Use a borrowed view.
    #[cfg(target_pointer_width = "64")]
    #[inline]
    fn view(&self) -> &[T] { self.data() }
    fn count(&self) -> usize { self.data().len() }
    fn prefer(&self) -> usize { 99 }
    fn first_map<F:FnOnce(T)->T>(&self,f:F) -> Option<T> {
        macro_rules! with_first {
            ($op:ident) => { self.data().first().map(|x| $op(*x)) };
        }
        with_first!(f)
    }
}
impl<T: Copy> Source<T> for [T] {
    fn data(&self)->&[T] {self}
    fn prefer(&self)->usize {10}
}
pub trait Text {
    fn text(&self)->&str;
    fn byte_count(&self) -> usize { self.text().len() }
    #[must_use]
    fn echo(input: &str) -> &str {
        #[cfg(unix)]
        #[inline]
        fn keep(s: &str) -> &str { s }
        #[cfg(not(unix))]
        fn keep(_: &str) -> &str { "else" }
        keep(input)
    }
    fn upper(value: u8) -> bool { value >= b'A' && value <= b'Z' }
    fn copied(value: u8) -> u8 { let data = [value; 4]; data[2] }
}
impl Text for str { fn text(&self)->&str{self} }
pub struct SizedText;
impl Text for SizedText { fn text(&self)->&str{"sized"} }
pub trait Mut<T> {
    fn inner(&mut self) -> &mut [T];
    #[track_caller]
    fn update(&mut self) -> &mut [T] { self.inner() }
}
impl<T> Mut<T> for [T] { fn inner(&mut self)->&mut [T] {self} }
pub fn tracked(slice:&mut [u8])->&mut [u8]{slice.update()}
"#;

const DRIVER: &str = r#"
use views::{Source,Text,Mut,SizedText};
fn main() {
    let mut items=[3u32,4,5,6];
    let slice=&mut items[..];
    assert_eq!(slice.count(),4);
    assert_eq!(slice.prefer(),10);
    assert_eq!(slice.first_map(|n|n+1),Some(4));
    slice.update()[0]=17;
    assert_eq!(slice.view()[0],17);
    assert_eq!("é".byte_count(),2);
    assert_eq!(str::echo("é"),"é");
    assert!(str::upper(b'B'));
    assert!(!str::upper(b'z'));
    assert_eq!(str::copied(71),71);
    assert_eq!(SizedText.byte_count(),5);
    println!("{} {}",slice.count(),slice.prefer());
}
"#;

fn graph(root: &Path, source: &str) -> Result<Graph> {
    let src = root.join("views");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), source)?;
    let p = Package { src, edition: "2024".into(), ..Default::default() };
    Ok(Graph::from([("views".to_owned(), p)]))
}

fn run(root: &Path, strict: bool) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph(tmp.path(), INPUT)?;
    let r = Resolver::new(&g)?;
    let p = &g["views"];
    let (label, notes) = emit::generate(root, "views", p, &BTreeMap::new(), &r)?;
    let record = notes.iter().find(|n| n["rule"] == "slice and str defaults").unwrap();
    assert_eq!(record["files"][0]["methods"].as_array().unwrap().len(), 8);
    let copy = root.join(label.trim_start_matches("//")).join("src/lib.rs");
    let body = fs::read_to_string(copy)?;
    assert_eq!(body.matches("fn prefer").count(), 2);
    assert_eq!(body.matches("fn byte_count").count(), 2);
    let compact = body.replace(' ', "");
    assert_eq!(compact.matches("#[inline]").count(), 4);
    assert_eq!(compact.matches("#[must_use]").count(), 1);
    assert_eq!(compact.matches("fnecho(").count(), 2);
    assert_eq!(compact.matches("keep(input)").count(), 2);
    assert_eq!(compact.matches("#[track_caller]").count(), 1);
    assert_eq!(compact.matches(r#"#[cfg(target_pointer_width="64")]"#).count(), 2);
    assert_eq!(record["tracked_references"], 2);
    assert_eq!(compact.matches("first().map(|x|$op(*x))").count(), 2);
    assert_eq!(compact.matches("with_first!(f)").count(), 2);
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, INPUT);
    if strict {
        let driver = tmp.path().join("main.rs");
        fs::write(&driver, DRIVER)?;
        crate::compare::run_units(root, &[("views".into(), p, &label)], &driver, Default::default(), tmp.path(), &r)?;
    }
    Ok(())
}

#[test]
fn inherited_bodies_and_closures() -> Result<()> {
    run(tempfile::tempdir()?.path(), false)
}

#[test]
#[ignore = "requires installed Rattle and Bazel"]
fn strict_default_methods() -> Result<()> {
    run(&crate::staging::workspace()?.0, true)
}

#[test]
fn reject_changed_resolution_and_nested_state() -> Result<()> {
    for (method, why) in [
        ("fn count(&self)->usize{self.len()}", "specialized MIR differs"),
        ("fn count(&self)->usize{let f=||self.len();f()}", "specialized MIR differs"),
        ("fn count(&self)->usize{static N:usize=7; N}", "specialized MIR differs"),
        ("fn fresh()->usize{fn inner()->usize{static N:usize=7; N} inner()}", "specialized MIR differs"),
        ("fn fresh()->usize{mod m{pub static N:usize=7;} m::N}", "specialized MIR differs"),
        ("fn state()->usize{macro_rules! decl{()=>{static N:usize=7;}} decl!(); N}", "specialized MIR differs"),
        ("fn count(&self)->usize{macro_rules! length{()=>{self.len()}} length!()}", "specialized MIR differs"),
        ("fn export()->fn(){fn inner(){} inner(); inner}", "specialized MIR differs"),
        ("fn addr(){fn inner(){} inner(); let _=|| inner();}", "specialized MIR differs"),
        ("fn recur(){fn inner(){if false{inner()}} inner()}", "specialized MIR differs"),
        ("fn symbol(){#[unsafe(no_mangle)] fn inner(){} inner()}", "unsupported nested function"),
        ("fn generic(){fn inner<T>(){} inner::<u8>()}", "unsupported nested function"),
        ("fn array(){let _=[false; 1 + 3];}", "specialized MIR differs"),
        ("#[cfg(not(test))] fn count(&self)->usize{5}", "slice or str defaults"),
        ("#[cold] fn count(&self)->usize{5}", "unsupported attribute"),
    ] {
        let tmp = tempfile::tempdir()?;
        // The required trait method and inherent str::len are different,
        // even though both programs compile and return the same type.
        let body = format!(
            "pub trait Length {{ fn len(&self)->usize; {method} }}
            impl Length for str {{fn len(&self)->usize{{42}}}}"
        );
        let g = graph(tmp.path(), &body)?;
        let r = Resolver::new(&g)?;
        let e = emit::generate(tmp.path(), "views", &g["views"], &BTreeMap::new(), &r).unwrap_err();
        ensure!(format!("{e:#}").contains(why), "{method}: {e:#}");
        ensure!(!tmp.path().join("bald_translated").exists());
    }
    Ok(())
}

#[test]
fn incomplete_evidence_is_rejected() {
    let site =
        Site { file: PathBuf::from("lib.rs"), implementation: 120, declaration: 0, method: 31, name: "copy".into() };
    let p = Plan::from([(site, "::owner".into())]);
    for evidence in [
        "default-complete",
        "checked\t::owner\tcopy\ttrue",
        "checked\t::owner\tcopy\ttrue\nchecked\t::owner\tcopy\tfalse\ndefault-complete",
    ] {
        assert!(validate(&p, evidence).is_err());
    }
}
