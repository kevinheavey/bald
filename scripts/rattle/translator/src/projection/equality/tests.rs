use super::*;
use crate::{emit, graph::Graph};
use std::process::Command;

const INPUT: &str = r#"
#![deny(warnings)]
pub trait Source { type Pos: Copy; }
#[derive(Debug,Clone,PartialEq)]
pub struct Span<R, N = <R as Source>::Pos>
where R:Source<Pos=N>, N:Copy { pub data:R, pub start:N }

pub struct Buffer<R,N=<R as Source>::Pos>
where R:Source<Pos=N>,N:Copy {pub inner:Span<R,N>}

pub trait Visit<R,N=<R as Source>::Pos>
where R:Source<Pos=N>,N:Copy {
    fn peek(&self)->&Span<R,N>;
    fn take(&mut self, next:Span<R,N>)->Span<R,N>;
}
impl<R,N> Visit<R,N> for Buffer<R,N> where R:Source<Pos=N>,N:Copy {
    fn peek(&self)->&Span<R,N> { &self.inner }
    fn take(&mut self,next:Span<R,N>)->Span<R,N>{core::mem::replace(&mut self.inner,next)}
}
pub fn start<R:Source,V:Visit<R>>(v:&V)->R::Pos{v.peek().start}
pub fn next<R:Source,V:Visit<R>>(v:&mut V,s:Span<R>)->Span<R>{ v.take(s) }

// The derived code normalizes an implicit projection in its field.
#[derive(Clone)]
pub struct Nested<R,N=<R as Source>::Pos>
where R:Source<Pos=N>,N:Copy {pub left:Span<R>, pub right:N}
// The equality is the only appearance of N outside its default.
pub struct Lone<R,N=<R as Source>::Pos>
where R:Source<Pos=N>,N:Copy {pub data:R}

#[cfg(test)]
mod tests {
    use super::*;
    struct Text;
    impl Source for Text {type Pos=u32;}
    #[test] fn works() {
        let v=Buffer{inner:Span{data:Text,start:7u32}};
        assert_eq!(start(&v),7);
    }
}
"#;

const CALLER: &str = r#"
use pages::{Buffer,Lone,Nested,Source,Span,Visit,next,start};
struct Input(u32);
struct Other;
impl Source for Input { type Pos=u32; }
impl Source for Other { type Pos=u64; }

fn explicit<S:Source<Pos=N>,N:Copy,V:Visit<S,N>>(v:&V)->N { v.peek().start }
fn main() {
    let a:Span<Input>=Span{data:Input(2),start:5u32};
    let mut b:Buffer<Input,u32>=Buffer{inner:a};
    assert_eq!(start(&b),5);
    let old:Span<Input>=next(&mut b,Span{data:Input(1),start:9u32});
    assert_eq!(explicit(&b),9);
    assert_eq!(old.data.0,2);
    assert_eq!(old.start,5);
    assert_eq!(b.inner.data.0,1);
    let v:Nested<Other>=Nested{left:Span{data:Other,start:17u64},right:19u64};
    let n:Lone<Input>=Lone{data:Input(12)};
    assert_eq!(v.left.start+v.right,36);
    println!("{} {} {} {}",n.data.0,v.left.start,old.start,start(&b));
}
"#;

fn package(root: &Path, split: bool) -> Result<Graph> {
    let src = root.join("pages");
    fs::create_dir(&src)?;
    if split {
        let body = INPUT.replace("#![deny(warnings)]", "");
        fs::write(src.join("lib.rs"), "#![deny(warnings)]\nmod data; pub use data::*;\n")?;
        fs::write(src.join("data.rs"), body)?;
    } else {
        fs::write(src.join("lib.rs"), INPUT)?;
    }
    Ok(Graph::from([("pages".into(), Package { src, edition: "2024".into(), ..Default::default() })]))
}

fn rejects(out: &Path, source: &str) -> Result<()> {
    let path = out.join("invalid.rs");
    fs::write(&path, source)?;
    let res = Command::new("rustc")
        .args(["--edition=2024", "--crate-type=lib", "--emit=metadata", "--out-dir"])
        .arg(out)
        .arg("--extern")
        .arg(format!("pages={}", out.join("libpages.rlib").display()))
        .arg(path)
        .output()?;
    let message = String::from_utf8_lossy(&res.stderr);
    ensure!(
        !res.status.success() && (message.contains("E0271") || message.contains("E0277")),
        "unexpected equality result: {message}"
    );
    Ok(())
}

fn run(root: &Path, strict: bool, split: bool) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let out = tmp.path();
    let g = package(out, split)?;
    let p = &g["pages"];
    let r = Resolver::new(&g)?;
    let (label, edits) = emit::generate(root, "pages", p, &BTreeMap::new(), &r)?;
    let proof = edits.iter().find(|e| e["rule"] == "associated type defaults").context("defaults missing")?;
    let details = proof["edits"].as_array().context("missing sites")?;
    assert_eq!(details.len(), 5);
    assert_eq!(details.iter().filter(|e| e["shared_equality"] == true).count(), 3);
    assert_eq!(proof["comparisons"].as_array().unwrap().len(), 2);
    let staged = root.join(label.trim_start_matches("//")).join("src");
    let lib = fs::read_to_string(staged.join("lib.rs"))?;
    assert_eq!(lib.matches("mod __bald_assoc_equal ").count(), 1);
    let body = fs::read_to_string(staged.join(if split { "data.rs" } else { "lib.rs" }))?;
    assert_eq!(body.matches("(): crate::__bald_assoc_equal::Same<").count(), 3);
    assert_eq!(body.matches("pub trait Projection").count(), 2);
    for src in [&p.src, &staged] {
        crate::compare::fixture::rust_client(out, &src.join("lib.rs"), "pages", CALLER, b"12 17 5 9\n")?;
        rejects(out, "use pages::*; pub fn wrong<S:Source<Pos=u32>>(_:Span<S,u64>){}")?;
        rejects(out, "use pages::*; pub fn wrong<S:Source<Pos=u32>,T:Visit<S,u64>>(_:T){}")?;
    }
    if strict {
        let driver = out.join("main.rs");
        fs::write(&driver, CALLER)?;
        crate::compare::run_units(root, &[("pages".into(), p, &label)], &driver, Default::default(), out, &r)?;
    }
    Ok(())
}

#[test]
fn preserves_default_arguments_and_rejects_mismatched_types() -> Result<()> {
    run(tempfile::tempdir()?.path(), false, false)
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn strict_defaults_across_module_and_crate_boundaries() -> Result<()> {
    run(&crate::staging::workspace()?.0, true, true)
}

// All edits below still type-check. Do not use a successful compile
// as evidence that the helper enforces exactly the original relation.
#[test]
fn changed_witness_or_projection_does_not_count() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = package(tmp.path(), false)?;
    let p = &g["pages"];
    let r = Resolver::new(&g)?;
    let src = &p.src;
    let discover = || -> Result<Plan> { plan(src, &r.discover_mode("pages", p, src, false)?) };
    let initial = discover()?;
    let (expected, _) = rewrite(src, &initial)?;
    let current = || -> Result<bool> {
        let after = discover()?;
        Ok(after.len() == expected.len() && after.iter().all(|(s, v)| expected.get(&s.identity) == Some(v)))
    };
    ensure!(current()?, "missing equality evidence");
    let path = src.join("lib.rs");
    let code = fs::read_to_string(&path)?;
    for change in [
        code.replace("mod __bald_assoc_equal", "pub mod __bald_assoc_equal"),
        code.replace("impl<T> Same<T,T>", "impl<T,U> Same<T,U>"),
        code.replace("impl<T> Same<T,T>", "impl<T:Copy> Same<T,T>"),
        code.replace("impl<T> Same<T,T> for () {}", "impl<T> Same<T,T> for () {} impl Same<u32,u64> for () {}"),
        code.replace("Same<<R as Source>::Pos, N>", "Same<N, N>"),
    ] {
        assert_ne!(change, code);
        fs::write(&path, change)?;
        ensure!(!current()?, "changed evidence accepted");
    }
    Ok(())
}
