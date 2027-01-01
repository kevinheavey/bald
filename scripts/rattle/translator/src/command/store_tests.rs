use super::*;
use crate::{emit, graph::Graph};

const SOURCE: &str = r#"use std::{
    io,
    os::unix::process::ExitStatusExt,
    process::{Child, Command},
};

enum Handle {
    Spawned(Child),
    Done,
}

pub struct Owner(Handle);
impl Owner {
    pub fn launch(script:&str) -> io::Result<Self> {
        let child = Command::new("/bin/sh").args(["-c",script]).spawn()?;
        Ok(Self(Handle::Spawned(child)))
    }
    pub fn id(&self) -> Option<u32> {
        match &self.0 {
            Handle::Spawned(child) => Some(child.id()),
            Handle::Done => None,
        }
    }
    pub fn kill(&mut self) -> io::Result<()> {
        match &mut self.0 {
            Handle::Spawned(child) => child.kill(),
            Handle::Done => Err(io::Error::other("already waited")),
        }
    }
    pub fn take_status(&mut self) -> io::Result<(Option<i32>, Option<i32>)> {
        match &mut self.0 {
            Handle::Spawned(child) => {
                let s=child.wait()?;
                let result = (s.code(),s.signal());
                self.0=Handle::Done;
                Ok(result)
            },
            Handle::Done => Err(io::Error::other("already waited")),
        }
    }
}"#;

const CLIENT: &str = r#"use keeper::Owner;
fn main() {
    let mut normal = Owner::launch("exit 23").unwrap();
    let mut killed = Owner::launch("exec sleep 30").unwrap();
    assert!(normal.id().unwrap() > 0);
    assert!(normal.id() != killed.id());
    killed.kill().unwrap();
    assert_eq!(normal.take_status().unwrap(), (Some(23),None));
    assert_eq!(killed.take_status().unwrap(), (None,Some(9)));
    assert!(normal.id().is_none());
    assert!(killed.take_status().is_err());
    assert!(normal.kill().is_err());
    println!("owners ok");
}
"#;

#[test]
fn child_moves_only_to_the_resolved_variant() -> Result<()> {
    for source in [
        SOURCE.to_owned(),
        SOURCE.replace("Child, Command", "Command").replace("Spawned(Child)", "Spawned(::std::process::Child)"),
        SOURCE.replace("Child, Command", "Child as Running, Command").replace("Spawned(Child)", "Spawned(Running)"),
        format!("{SOURCE}\npub fn unrelated() -> usize {{std::mem::size_of::<u32>()}}"),
    ] {
        let tmp = tempfile::tempdir()?;
        let p = tests::package(tmp.path(), &source)?;
        let graph = Graph::new();
        let (label, edits) = emit::generate(tmp.path(), "keeper", &p, &BTreeMap::new(), &Resolver::new(&graph)?)?;
        let src = tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs");
        let code = fs::read_to_string(src)?;
        assert!(code.contains("Handle::Spawned(child)"), "{code}");
        assert!(code.contains("::rt_command") || code.contains("rt_command::{"), "{code}");
        let edit = edits.iter().find(|e| e["rule"] == "process command builder").context("missing process adapter")?;
        let sites = edit["sites"].as_array().unwrap();
        for method in ["spawn", "id", "kill", "wait"] {
            assert!(sites.iter().any(|e| e["method"] == method), "{method} {edit}");
        }
        assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, source);
    }
    Ok(())
}

#[test]
fn refuse_untracked_fields_uses_and_layouts() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    for source in [
        SOURCE.replace("enum Handle", "pub enum Handle"),
        SOURCE.replace("enum Handle", "#[repr(u8)] enum Handle"),
        SOURCE.replace("pub struct Owner", "#[repr(C)] pub struct Owner"),
        SOURCE.replace("Owner(Handle)", "Owner(pub Handle)"),
        SOURCE.replace("Ok(Self(Handle::Spawned(child)))", "let new=Handle::Spawned;Ok(Self(new(child)))"),
        SOURCE.replace("Some(child.id())", "{let _=&child.stdout; Some(child.id())}"),
        SOURCE.replace("Some(child.id())", "{let read=||child.id(); Some(read())}"),
        SOURCE.replace("Some(child.id())", "{let alias=child;Some(alias.id())}"),
        SOURCE.replace("child.kill(),", "{let _=child.try_wait();child.kill()},"),
        format!("{SOURCE}\nfn view(p:&Owner)->usize{{std::mem::size_of_val(p)}}"),
        format!("{SOURCE}\nfn size()->usize{{std::mem::size_of::<Option<Owner>>()}}"),
        format!("{SOURCE}\nfn size()->usize{{std::mem::align_of::<Handle>()}}"),
        format!("{SOURCE}\nfn size()->usize{{std::alloc::Layout::new::<Owner>().size()}}"),
        format!("{SOURCE}\nfn size()->usize{{std::alloc::Layout::array::<Owner>(2).unwrap().size()}}"),
        format!("{SOURCE}\nfn size()->usize{{std::mem::offset_of!(Owner,0)}}"),
        format!("{SOURCE}\nfn query<T>() -> usize{{std::mem::size_of::<T>()}} fn n()->usize{{query::<Owner>()}}"),
        format!("{SOURCE}\nfn consume(o: Owner) {{if let Handle::Spawned(c)=o.0{{drop(c)}}}}"),
        format!("{SOURCE}\nfn see(o:&Owner) {{if let Handle::Spawned{{0:c}}=&o.0{{let _=c.id();}}}}"),
        format!("{SOURCE}\nextern \"C\" fn expose(o: Owner) {{drop(o)}}"),
    ] {
        let p = tests::package(tmp.path(), &source)?;
        let facts = r.discover("keeper", &p, &p.src)?;
        assert!(facts.contains("command_refuse\t"), "{source}\n{facts}");
    }
    Ok(())
}

#[test]
#[ignore = "links two process owners and exercises real kill and wait calls"]
fn move_borrow_and_reap_across_two_owners() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = tests::package(tmp.path(), SOURCE)?;
    let graph = Graph::from([("keeper".to_owned(), p)]);
    let r = Resolver::new(&graph)?;
    let (root, _) = crate::staging::workspace()?;
    let (label, _) = emit::generate(&root, "keeper", &graph["keeper"], &BTreeMap::new(), &r)?;
    let expected = b"owners ok\n";
    crate::compare::fixture::rust_graph_client(&graph, &r, "keeper", CLIENT, expected)?;
    crate::compare::fixture::native_c_client(&root, &label, CLIENT, expected)
}
