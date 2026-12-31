use super::*;

const LIB: &str = r#"#![deny(warnings)]
use std::thread::ScopedJoinHandle as Task;
use std::panic::{catch_unwind as attempt, AssertUnwindSafe};
enum Work<'a, T> {
    Here(std::thread::Result<T>),
    Away(Task<'a,T>),
}
struct Response<'a,T>(Option<Work<'a,T>>);
impl<T> Response<'_,T>{
    fn wait(mut self) -> std::thread::Result<T> {
        match self.0.take().unwrap() {
            Work::Here(data) => data,
            Work::Away(handle) => handle.join(),
        }
    }
}
impl<T> Drop for Response<'_,T>{
    fn drop(&mut self) {
        if let Some(Work::Here(Err(error)))=self.0.take() && !std::thread::panicking() {
            std::panic::resume_unwind(error);
        }
    }
}
pub fn run<F,T>(f:F, local:bool)->std::result::Result<T,Box<dyn std::any::Any+Send+'static>>
where F:FnOnce()->T+Send,T:Send {
    std::thread::scope(|s|{
        let work=if local{ Work::Here(attempt(AssertUnwindSafe(f))) }else{ Work::Away(s.spawn(f)) };
        Response(Some(work)).wait()
    })
}
"#;
const CHECK: &str = r#"
#[test]
fn same_allocation_in_both_arms() {
    for local in [false,true] {
        let item=Box::new(441u32);
        let addr=std::ptr::from_ref(&*item);
        let e=run(move || -> () { std::panic::resume_unwind(item) }, local).unwrap_err();
        let b=e.downcast::<u32>().unwrap();
        assert_eq!(std::ptr::from_ref(&*b),addr);
        assert_eq!(*b,441);
    }
}
#[test]
fn resume_the_unjoined_inline_result(){
    let item=Box::new(52u16);
    let addr=std::ptr::from_ref(&*item);
    let e=std::panic::catch_unwind(move ||{
        let response=Response::<()>(Some(Work::Here(Err(item))));
        drop(response);
    }).unwrap_err();
    let b=e.downcast::<u16>().unwrap();
    assert_eq!(std::ptr::from_ref(&*b),addr);
}
"#;

#[test]
fn rust_joins_keep_the_captured_panic() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let p = fixture(temp.path(), &format!("{LIB}\n{CHECK}"))?;
    let staged = temp.path().join("staged");
    fs::create_dir(&staged)?;
    let path = staged.join("lib.rs");
    let original = p.src.join("lib.rs");
    fs::copy(&original, &path)?;
    let graph = Graph::new();
    let resolver = Resolver::new(&graph)?;
    native(temp.path(), &path)?;
    let evidence = apply(&staged, "response", &p, &resolver)?;
    assert_eq!(fs::read_to_string(&original)?, format!("{LIB}\n{CHECK}"));
    let record = &evidence["mixed_results"];
    assert_eq!(record["captures"], 1);
    assert_eq!(record["aliases"].as_array().unwrap().len(), 2);
    assert_eq!(record["rust_mir_sha256"].as_array().unwrap().len(), 2);
    let generated = fs::read_to_string(&path)?;
    assert_eq!(generated.matches(".map_err(crate::__rattle_threads::IntoPayload::payload)").count(), 1);
    assert!(!generated.contains("std::thread::Result<"));
    native(temp.path(), &path)?;
    Ok(())
}

#[test]
fn only_a_complete_pair_of_std_calls_qualifies() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let mut cases=vec![
        LIB.replace("Work::Here(attempt(AssertUnwindSafe(f)))","Work::Here(Ok(f()))")
            .replace("use std::panic::{catch_unwind as attempt, AssertUnwindSafe};",""),
        LIB.replace("Work::Here(data) => data","Work::Here(data) => data.map(|v|v)"),
        LIB.replace("Work::Away(handle) => handle.join()","Work::Away(handle) => handle.join().map_err(|e|e)"),
        LIB.replace("use std::thread::ScopedJoinHandle as Task;","struct Task<'a,T>(std::thread::ScopedJoinHandle<'a,T>); impl<T> Task<'_,T>{fn join(self)->std::thread::Result<T>{self.0.join()}}").replace("Work::Away(s.spawn(f))","Work::Away(Task(s.spawn(f)))"),
    ];
    cases.push(LIB.replace("use std::panic::{catch_unwind as attempt, AssertUnwindSafe};","use std::panic::AssertUnwindSafe; fn attempt<T,F:FnOnce()->T>(f:AssertUnwindSafe<F>)->std::thread::Result<T>{Ok(f())}"));
    for input in cases {
        let temp = tempfile::tempdir()?;
        let p = fixture(temp.path(), &input)?;
        for test in [false, true] {
            let rows = r.abort_joins("response", &p, &p.src, test)?;
            assert!(!mixed::candidate(&rows), "{rows}");
        }
    }
    let temp = tempfile::tempdir()?;
    let input=LIB.replace("Work::Away(handle) => handle.join(),","#[cfg(test)] Work::Away(handle) => handle.join().map(|v|v), #[cfg(not(test))] Work::Away(handle) => handle.join(),");
    let p = fixture(temp.path(), &input)?;
    let failure = apply(&p.src, "response", &p, &r).unwrap_err();
    assert!(format!("{failure:#}").contains("differ under cfg(test)"), "{failure:#}");
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn inline_and_scoped_join_with_borrowed_data() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let mut p = fixture(tmp.path(), LIB)?;
    p.test = false;
    let name = "inline_result";
    let graph = Graph::from([(name.to_string(), p)]);
    let r = Resolver::new(&graph)?;
    let (label, edits) = emit::generate(&root, name, &graph[name], &BTreeMap::new(), &r)?;
    assert!(edits.iter().any(|e| e["rule"] == "abort on thread panic" && e["mixed_results"]["captures"] == 1));
    let driver = tmp.path().join("main.rs");
    fs::write(
        &driver,
        r#"
fn main(){
    let bytes=vec![8u8,13,21,34];
    let first=inline_result::run(||bytes[1],true).unwrap();
    let second=inline_result::run(||bytes[2],false).unwrap();
    assert_eq!((first,second),(13,21));
    println!("{} {}",first,second);
}
"#,
    )?;
    crate::compare::run_units(
        &root,
        &[(name.into(), &graph[name], &label)],
        &driver,
        Default::default(),
        tmp.path(),
        &r,
    )
}
