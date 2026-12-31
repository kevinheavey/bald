use super::*;
use crate::{emit, graph::Graph};

const SAMPLE: &str = r#"
pub trait Measure{type Output;fn count(self)->Self::Output;}
impl<T> Measure for &mut [T] {
    type Output=usize;
    fn count(self)->usize{self.len()}
}
pub trait Inspect<'a>{
    type Result;
    fn inspect(&'a mut self)->Self::Result;
}
impl<'a,I:'a+?Sized> Inspect<'a> for I where &'a mut I:Measure {
    type Result=<&'a mut I as Measure>::Output;
    fn inspect(&'a mut self)->Self::Result{self.count()}
}
pub fn inspect<T>(values:&mut [T])->(usize,usize,usize){
    macro_rules! apply {() => {values.inspect()}}
    (apply!(),values.inspect(),apply!())
}
"#;

fn graph(root: &Path, src: &str) -> Result<Graph> {
    let path = root.join("src");
    fs::create_dir_all(&path)?;
    fs::write(path.join("lib.rs"), src)?;
    Ok(BTreeMap::from([("readers".into(), Package { src: path, edition: "2024".into(), ..Default::default() })]))
}

fn run(root: &Path, strict: bool) -> Result<()> {
    let d = tempfile::tempdir()?;
    let g = graph(d.path(), SAMPLE)?;
    let r = Resolver::new(&g)?;
    let p = &g["readers"];
    let (label, edits) = emit::generate(root, "readers", p, &BTreeMap::new(), &r)?;
    let entry = edits.iter().find(|e| e["rule"] == "mutable slice forwarding").context("missing blanket call")?;
    assert_eq!(entry["sites"].as_array().unwrap().len(), 2);
    assert_eq!(entry["sites"][0]["instances"][0]["count"], 2);
    let text = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert_eq!(text.matches("crate::Measure::count(&mut *values)").count(), 2);
    assert!(text.contains("{self.count()}"));
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, SAMPLE);
    if strict {
        let driver = d.path().join("main.rs");
        fs::write(
            &driver,
            r#"
fn main(){
    let mut values=[11u32,17,31];
    let (a,b,c)=readers::inspect(&mut values);
    println!("{} {} {}",a,b,c);
}"#,
        )?;
        crate::compare::run_units(root, &[("readers".into(), p, &label)], &driver, Default::default(), d.path(), &r)?;
    }
    Ok(())
}

#[test]
fn repeated_expansions_preserve_the_same_borrow() -> Result<()> {
    run(tempfile::tempdir()?.path(), false)
}

#[test]
#[ignore = "requires Rattle and Bazel"]
fn strict_slice_receiver() -> Result<()> {
    run(&crate::staging::workspace()?.0, true)
}

#[test]
fn refuse_extra_work_explicit_boundaries_and_ambient_locations() -> Result<()> {
    let d = tempfile::tempdir()?;
    let g = graph(d.path(), SAMPLE)?;
    let r = Resolver::new(&g)?;
    let p = &g["readers"];
    for code in [
        SAMPLE.replace("{self.count()}", "{let _x=1;self.count()}"),
        SAMPLE.replace("{self.count()}", "{std::hint::black_box(1);self.count()}"),
        SAMPLE.replace(
            "fn inspect(&'a mut self)->Self::Result{",
            "#[inline(never)] fn inspect(&'a mut self)->Self::Result{",
        ),
        SAMPLE.replace("fn count(self)->Self::Output;", "#[track_caller] fn count(self)->Self::Output;"),
    ] {
        fs::write(p.src.join("lib.rs"), code)?;
        assert!(plan(&p.src, &r.discover("readers", p, &p.src)?)?.is_empty());
    }
    Ok(())
}

#[test]
fn changed_arguments_unwind_and_duplicate_calls_fail() -> Result<()> {
    let call = "    _9 = <[T] as Read<'_>>::read(move _10) -> [return: bb5, unwind: bb6];\n";
    let from = "<[T] as Read<'_>>::read";
    let to = "<&mut [T] as Other>::take";
    let expected = BTreeMap::from([((from.into(), to.into()), 1)]);
    let post = call.replace(from, to);
    compare(call, &post, expected.clone())?;
    for diff in [post.replace("move", "copy"), post.replace("bb6", "bb7"), post.replace("_10", "_20"), post.repeat(2)] {
        assert!(compare(call, &diff, expected.clone()).is_err());
    }
    assert!(compare(&call.repeat(2), &post.repeat(2), expected).is_err());
    Ok(())
}
