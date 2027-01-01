use super::*;
use crate::{emit, graph::Graph};

const SOURCE: &str = r#"use std::{
    io,
    os::unix::process::ExitStatusExt as _,
    process::{Command, Child, ExitStatus},
};
enum State {
    Spawned(Child),
    Other(i32),
    Failure(i32),
}
pub struct Job(Option<State>);
impl Job {
    pub fn raw(value:i32) -> Self {Self(Some(State::Other(value)))}
    pub fn failed(value:i32) -> Self {Self(Some(State::Failure(value)))}
    pub fn launch(script:&str) -> io::Result<Self> {
        let child = Command::new("/bin/sh").args(["-c",script]).spawn()?;
        Ok(Self(Some(State::Spawned(child))))
    }
    pub fn active(&self)->bool {self.0.is_some()}
    pub fn reap(&mut self) -> io::Result<ExitStatus> {
        let result = match self.0.as_mut().ok_or_else(|| io::Error::other("empty"))? {
            State::Spawned(child) => child.wait(),
            State::Other(value) => Ok::<i32,i32>(*value)
                .map(|word| ExitStatus::from_raw(word))
                .map_err(io::Error::from_raw_os_error),
            State::Failure(code) => Err(io::Error::from_raw_os_error(*code)),
        };
        if result.is_ok() || result.as_ref().is_err_and(|e| e.raw_os_error() == Some(10)) {
            self.0 = None;
        }
        result
    }
    pub fn signal(&mut self) -> Option<i32> { self.reap().unwrap().signal() }
    pub fn code(&mut self) -> Option<i32> { self.reap().unwrap().code() }
}
impl Drop for Job {
    fn drop(&mut self) {
        if let Some(State::Spawned(child)) = self.0.as_mut() {
            let _=child.kill();
            let _=self.reap();
        }
    }
}"#;
const CLIENT: &str = r#"use waiter::Job;
fn main() {
    let mut job=Job::launch("exit 17").unwrap();
    assert_eq!(job.code(),Some(17));
    assert!(job.reap().is_err());
    let mut signal=Job::launch("kill -TERM $$").unwrap();
    assert_eq!(signal.signal(),Some(15));
    assert!(!signal.active());
    let mut raw=Job::raw(0x8000);
    assert_eq!(raw.code(),Some(128));
    let mut rt=Job::raw(64);
    assert_eq!(rt.signal(), Some(64));
    let mut exit=Job::raw(23*256);
    let status=exit.reap().unwrap();
    assert!(!status.success());
    assert_eq!(status.code(),Some(23));
    assert!(!exit.active());
    let mut missing=Job::failed(10);
    assert!(missing.reap().is_err());
    assert!(!missing.active());
    let mut retry=Job::failed(4);
    assert!(retry.reap().is_err());
    assert!(retry.active());
    drop(Job::launch("exec sleep 30").unwrap());
    println!("wait checked");
}
"#;

#[test]
fn returned_status_tracks_raw_and_spawned_arms() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let graph = Graph::new();
    let p = tests::package(tmp.path(), SOURCE)?;
    let (_, edits) = emit::generate(tmp.path(), "waiter", &p, &BTreeMap::new(), &Resolver::new(&graph)?)?;
    let sites =
        edits.iter().find(|v| v["rule"] == "process command builder").context("missing process adapter")?["sites"]
            .as_array()
            .unwrap();
    assert!(sites.iter().any(|v| v["method"] == "wait" && v["arguments"] == "return"));
    assert!(sites.iter().any(|v| v["method"] == "from_raw"));
    assert!(sites.iter().any(|v| v["role"] == "wait_return"));
    assert!(sites.iter().any(|v| v["role"] == "child_field"));
    Ok(())
}

#[test]
fn refuse_untracked_status_sources_and_observers() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    for source in [
        SOURCE.replace("child.wait(),", "child.wait().map(|s|s),"),
        SOURCE.replace("child.wait(),", "return child.wait(),"),
        SOURCE.replace("if result.is_ok()", "let _=std::mem::size_of_val(&result);if result.is_ok()"),
        SOURCE.replace("if result.is_ok()", "let _=||result.is_ok();if result.is_ok()"),
        SOURCE
            .replace("let result =", "let mut result =")
            .replace("if result.is_ok()", "result=Err(io::Error::other(\"fake\"));if result.is_ok()"),
        SOURCE.replace("self.reap().unwrap().code()", "{let s=self.reap().unwrap();s.code()}"),
        SOURCE.replace("let _=self.reap();", "let invoke=Self::reap;let _=invoke(self);"),
        SOURCE.replace("ExitStatus::from_raw(word)", "{return ExitStatus::from_raw(word)}"),
        SOURCE.replace("ExitStatus::from_raw(word)", "fake(word)") + "\nfn fake(_:i32)->ExitStatus{panic!()}",
    ] {
        let p = tests::package(tmp.path(), &source)?;
        let facts = r.discover("waiter", &p, &p.src)?;
        assert!(facts.contains("command_refuse\t"), "{source}\n{facts}");
    }
    Ok(())
}

#[test]
#[ignore = "compares mixed waits, error cleanup and process drops on Linux"]
fn compare_raw_status_and_child_wait_with_cleanup() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let graph = Graph::from([("waiter".into(), tests::package(tmp.path(), SOURCE)?)]);
    let r = Resolver::new(&graph)?;
    let (root, _) = crate::staging::workspace()?;
    let (label, _) = emit::generate(&root, "waiter", &graph["waiter"], &BTreeMap::new(), &r)?;
    let expected = b"wait checked\n";
    crate::compare::fixture::rust_graph_client(&graph, &r, "waiter", CLIENT, expected)?;
    crate::compare::fixture::native_c_client(&root, &label, CLIENT, expected)
}
