use super::*;
use crate::{emit, graph::Graph};

const EXAMPLE: &str = r#"struct Schedule{
    run: *const (dyn Fn(usize) + Sync),
}
unsafe impl Send for Schedule {}
unsafe impl Sync for Schedule {}
impl Schedule {
    fn process(&self,n:usize) {
        for k in 0..n {
            unsafe { (*self.run)(k) };
        }
    }
}
pub fn execute(n: usize, action: &(dyn Fn(usize) + Sync)) {
    let hook: *const (dyn Fn(usize) + Sync) = unsafe { std::mem::transmute(action) };
    Schedule {run:hook}.process(n);
}
#[test]
fn driver() {
    let v=std::sync::atomic::AtomicUsize::new(0);
    execute(5,&|p| {v.fetch_add(p,std::sync::atomic::Ordering::SeqCst);});
    assert_eq!(v.load(std::sync::atomic::Ordering::SeqCst),10);
}
"#;

fn sample(dir: &Path, text: &str) -> Result<Graph> {
    let src = dir.join("input/src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), text)?;
    Ok(Graph::from([("jobs".into(), Package { src, edition: "2024".into(), ..Default::default() })]))
}

fn translate(root: &Path, native: bool) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let dir = tmp.path();
    let graph = sample(dir, EXAMPLE)?;
    let r = Resolver::new(&graph)?;
    let p = &graph["jobs"];
    let (label, edits) = emit::generate(root, "jobs", p, &BTreeMap::new(), &r)?;
    let report = edits.iter().find(|v| v["rule"] == "shared callback storage").context("missing callback edit")?;
    assert_eq!(report["requires_review"], true);
    assert_eq!(report["sites"].as_array().unwrap().len(), 3);
    let generated = root.join(label.trim_start_matches("//")).join("src/lib.rs");
    let code = fs::read_to_string(&generated)?;
    assert_eq!(code.matches("::core::mem::MaybeUninit<&'static (dyn Fn(usize) + Sync)>").count(), 2);
    assert!(code.contains("(::core::mem::transmute::<_, &(dyn Fn(usize) + Sync)>(self.run))(k)"));
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, EXAMPLE);
    if native {
        let main = r#"fn main(){
            let value=std::sync::atomic::AtomicUsize::new(0);
            for n in 0..32 {
                jobs::execute(4,&|part|{value.fetch_add(n+part,std::sync::atomic::Ordering::Relaxed);});
            }
            println!("{}",value.load(std::sync::atomic::Ordering::Relaxed));
        }"#;
        let expected = b"2176\n";
        crate::compare::fixture::rust_graph_client(&graph, &r, "jobs", main, expected)?;
        crate::compare::fixture::rust_client(dir, &generated, "jobs", main, expected)?;
        crate::compare::fixture::native_client(root, &label, main, expected)?;
    }
    Ok(())
}

#[test]
fn scoped_parameter_reaches_only_its_original_calls() -> Result<()> {
    translate(tempfile::tempdir()?.path(), false)
}

#[test]
#[ignore = "requires Rattle and Bazel for an unproved native client"]
fn invoke_borrowed_callbacks() -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    translate(&root, true)
}

#[test]
fn refuse_escaped_fields_implicit_thread_safety_and_layout_drift() -> Result<()> {
    for (source, why) in [
        (EXAMPLE.replace("struct Schedule", "pub struct Schedule"), "private record"),
        (EXAMPLE.replace("unsafe impl Send for Schedule {}", ""), "explicit Send and Sync"),
        (EXAMPLE.replace("    Schedule {", "    let _copy=hook; Schedule {"), "escaped"),
        (EXAMPLE.replace("    Schedule {", "    #[cfg(test)] let _copy=hook; Schedule {"), "escaped"),
        (EXAMPLE.replace("    Schedule {", "    #[cfg(test)] let _copy=Schedule{run:hook}; Schedule {"), "escaped"),
        (EXAMPLE.replace("        for k", "        let _f=self.run; for k"), "outside a direct shared call"),
        (EXAMPLE.replace("        for k", "        let Schedule{run:_p}=self; for k"), "destructured"),
        (EXAMPLE.replace("        for k", "        #[cfg(test)] unsafe{(*self.run)(9)}; for k"), "cfg(test)"),
        (
            EXAMPLE
                .replace("std::mem::transmute(action)", "std::mem::transmute(action as *const (dyn Fn(usize)+Sync))"),
            "constructor",
        ),
        (
            EXAMPLE.replace("std::mem::transmute(action)", "pretend(action)")
                + "\nunsafe fn pretend(_: &(dyn Fn(usize)+Sync))->*const (dyn Fn(usize)+Sync){panic!()}",
            "constructor",
        ),
        (
            EXAMPLE
                .replace("    run: *const", "    n:usize, run: *const")
                .replace("Schedule {run:hook}", "Schedule {n,run:hook}")
                .replace("0..n", "0..(self.n.min(n))"),
            "layout",
        ),
    ] {
        let tmp = tempfile::tempdir()?;
        let graph = sample(tmp.path(), &source)?;
        let p = &graph["jobs"];
        let r = Resolver::new(&graph)?;
        let stage = tmp.path().join("stage");
        emit::copy(&p.src, &stage)?;
        let rows = r.discover("jobs", p, &stage)?;
        assert!(candidate(&rows));
        let err = apply(&stage, "jobs", p, &r, &rows).unwrap_err();
        ensure!(format!("{err:#}").contains(why), "{why}: {err:#}");
        assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, source);
    }
    Ok(())
}
