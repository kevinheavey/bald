use super::*;
use crate::{emit, graph::Graph};
use anyhow::Context;

const INPUT: &str = r#"
#![deny(warnings)]
pub trait Marker {}
pub trait Base { type Size; }
pub trait Restricted: Base<Size = <Self as Restricted>::Checked> {
    type Checked: Marker;
}
impl<T:Base> Restricted for T where T::Size: Marker {type Checked = T::Size;}
pub trait Simple: Base {fn op(&self, _: Self::Size);}
pub trait Reuse: Restricted {}
pub struct Slot<S:Marker>(pub S);
pub type Alias<X> = Slot<<X as Base>::Size>;
pub trait Uses: Simple + Reuse {
    fn run(&mut self, s: &mut Alias<Self>);
}
pub fn apply<T:Uses>(o: &mut T, slot:&mut Alias<T>) {o.run(slot);}
pub trait Sink { fn accept(&mut self, item: u32); }
pub trait Repeat { fn accept(&mut self, item: u32); fn build(item: u32) -> Self; }
impl<T: Default + Sink> Repeat for T {
    fn accept(&mut self, item: u32) { Sink::accept(self, item.wrapping_add(1)); }
    fn build(item: u32) -> Self {
        let mut instance = Self::default();
        instance.accept(item);
        instance
    }
}

"#;

const DRIVER: &str = r#"
use precedence::{Alias,Base,Marker,Repeat,Reuse,Simple,Sink,Slot,Uses,apply};
struct Token(u32);
impl Marker for Token {}
struct Counter(u32);
impl Default for Counter {fn default()->Self{Counter(0)}}
impl Sink for Counter {fn accept(&mut self,item:u32){self.0=item;}}
impl Base for Counter { type Size=Token; }
impl Reuse for Counter {}
impl Simple for Counter {fn op(&self, _:Token){}}
impl Uses for Counter{ fn run(&mut self, s:&mut Alias<Self>){ s.0.0=self.0; } }
fn main(){
    let mut x=Counter::build(41);
    let mut slot=Slot(Token(0));
    apply(&mut x,&mut slot);
    println!("{}",slot.0.0);
    Repeat::accept(&mut x,41);
    apply(&mut x,&mut slot);
    println!("{}",slot.0.0);
}
"#;

fn source(dir: &Path, text: &str) -> Result<Package> {
    let src = dir.join("input");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), text)?;
    Ok(Package { src, edition: "2024".into(), ..Default::default() })
}

fn run(root: &Path, link: bool) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = source(tmp.path(), INPUT)?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let (label, changes) = emit::generate(root, "precedence", &p, &BTreeMap::new(), &r)?;
    let item = changes.iter().find(|v| v["rule"] == "trait resolution").context("missing resolution proof")?;
    assert_eq!(item["swaps"], 1);
    assert_eq!(item["qualified_calls"], 1);
    for mode in ["test", "library"] {
        assert_eq!(item["checks"][mode]["mir_sha256"].as_str().unwrap().len(), 64);
    }
    let generated = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert_eq!(
        generated,
        INPUT
            .replace("Simple + Reuse", "Reuse + Simple")
            .replace("instance.accept(item)", "crate::Sink::accept(&mut instance, item)")
    );
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, INPUT);
    if link {
        let driver = tmp.path().join("main.rs");
        fs::write(&driver, DRIVER)?;
        crate::compare::run_units(
            root,
            &[("precedence".into(), &p, &label)],
            &driver,
            Default::default(),
            tmp.path(),
            &r,
        )?;
    }
    Ok(())
}

#[test]
fn stronger_projection_and_competing_methods() -> Result<()> {
    run(tempfile::tempdir()?.path(), false)
}
#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn dispatched_through_an_external_client() -> Result<()> {
    run(&crate::staging::workspace()?.0, true)
}

#[test]
fn leave_distinct_projections_and_unrelated_calls_alone() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let input = INPUT
        .replace("pub trait Simple: Base {fn op(&self, _: Self::Size);}", "pub trait Simple {}")
        .replace("instance.accept(item);", "Sink::accept(&mut instance, item);");
    let p = source(tmp.path(), &input)?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let rows = r.discover("distinct", &p, &p.src)?;
    assert!(!candidate(&rows));
    assert!(rows.contains("bound_qualified"));
    assert!(!rows.contains("parent_order"));
    Ok(())
}

#[test]
fn reject_mismatched_evidence() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = source(tmp.path(), INPUT)?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let rows = r.discover("distinct", &p, &p.src)?;
    assert!(Plan::parse(&p.src, "parent_order\tunknown").is_err());
    let plan = Plan::parse(&p.src, &rows)?;
    let edits = plan.files.values().next().context("missing proposal")?;
    assert!(edit::rewrite(&INPUT.replace("instance.accept(", "instance.reject("), edits).is_err());
    let (Some(a), Some(b)) = (INPUT.find("Simple +"), INPUT.find("Reuse {\n    fn run")) else {
        bail!("fixture changed")
    };
    assert!(
        edit::rewrite(INPUT, &[Selection::Parents { weak: a, strong: b }, Selection::Parents { weak: a, strong: b }])
            .is_err()
    );
    Ok(())
}
