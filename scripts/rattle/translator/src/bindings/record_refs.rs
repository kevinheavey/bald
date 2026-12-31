//! The caller receives the record and the foreign API from different
//! dependencies. Check both directions with a real kernel operation on
//! an isolated pipe, without enabling async signalling or file leases.
use super::tests::package;
use super::*;

const API: &str = r#"
unsafe extern "C"{
    pub fn fcntl(fd:i32,cmd:i32,...)->i32;
    pub fn pipe(fds:*mut i32)->i32;
    pub fn close(fd:i32)->i32;
    pub fn gettid()->i32;
}
"#;
const WIRE: &str = r#"
pub mod linux {
    #[repr(C)]
    #[derive(Clone,Copy)]
    pub struct Owner {pub kind:i32,pub pid:i32}
    pub const THREAD:i32=0;
    pub const SET_OWNER:i32=15;
    pub const GET_OWNER:i32=16;
}
"#;
const CALLER: &str = r#"
use wire::linux::{Owner,THREAD,SET_OWNER,GET_OWNER};
pub fn run(){
    let mut fds=[-1i32;2];
    // SAFETY: the pipe initializes two descriptors owned by this test.
    assert_eq!(unsafe{platform_bits::pipe(fds.as_mut_ptr())},0);
    let fd=fds[0];
    let tid=unsafe{platform_bits::gettid()};
    let owner=Owner{kind:THREAD,pid:tid};
    let mut read=Owner{kind:-1,pid:-1};
    // SAFETY: F_SETOWN_EX reads and F_GETOWN_EX writes one f_owner_ex.
    // Both pointers are used only within their respective calls.
    let written=unsafe{platform_bits::fcntl(fd,SET_OWNER,&owner)};
    let got=unsafe{platform_bits::fcntl(fd,GET_OWNER,&mut read)};
    let flags=unsafe{platform_bits::fcntl(fd,1)};
    assert_eq!(unsafe{platform_bits::close(fd)},0);
    assert_eq!(unsafe{platform_bits::close(fds[1])},0);
    assert!(tid>0);
    assert_eq!(written,0);
    assert_eq!(got,0);
    assert_eq!(read.kind,THREAD);
    assert_eq!(read.pid,tid);
    assert_eq!(flags,0);
}
"#;

fn build(root: &Path, execute: bool) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let dir = tmp.path();
    let api = package(dir, "api", API, true)?;
    let wire = package(dir, "wire", WIRE, true)?;
    let mut client = package(dir, "owner", CALLER, false)?;
    client.deps.insert("wire".into());
    let graph = Graph::from([("platform_bits".into(), api), ("wire".into(), wire), ("owner".into(), client)]);
    let r = Resolver::new(&graph)?;
    let p =
        project(root, &graph, &crate::graph::order(&graph), &r, "platform_bits")?.context("missing declarations")?;
    let mut labels = BTreeMap::from([("platform_bits".into(), p.label.clone())]);
    let provider = root.join(p.label.trim_start_matches("//"));
    let contents = fs::read_to_string(provider.join("src/lib.rt"))?;
    assert!(!contents.contains("wire::"));
    for name in ["*mut ::core::ffi::c_void", "*const ::core::ffi::c_void"] {
        assert!(contents.contains(name), "{contents}");
    }
    let bindings = BTreeMap::from([("platform_bits".into(), p)]);
    let (label, _) = crate::emit::generate(root, "wire", &graph["wire"], &labels, &r)?;
    labels.insert("wire".into(), label);
    let inputs = crate::emit::Inputs { contracts: None, bindings: &bindings };
    let (label, changes) =
        crate::emit::generate_checked(root, "owner", &graph["owner"], &labels, &r, inputs, &mut vec![])?;
    let calls = changes.iter().find(|e| e["rule"] == CALL_RULE).context("missing variadic call sites")?;
    let edits = calls["argument_conversions"].as_array().context("missing record addresses")?;
    assert_eq!(edits.len(), 2);
    for (e, arg, mutable) in [(&edits[0], "&owner", false), (&edits[1], "&mut read", true)] {
        assert_eq!(e["operation"], "record address");
        assert_eq!(e["before"], arg);
        assert_eq!(e["original_type"], "wire::linux::Owner");
        assert_eq!(e["layout"]["size"], 8);
        assert_eq!(e["layout"]["align"], 4);
        assert_eq!(e["layout"]["mutable"], mutable);
        assert_eq!(
            e["layout"]["fields"],
            json!([{"name":"kind","ty":"i32","offset":0},{"name":"pid","ty":"i32","offset":4}])
        );
        let after = e["after"].as_str().unwrap();
        assert!(after.contains("size_of") && after.matches("offset_of!").count() == 2);
        assert_eq!(after.matches(arg).count(), 1);
    }
    labels.insert("owner".into(), label.clone());
    bindings["platform_bits"].verify(
        root,
        &graph,
        &labels,
        &BTreeMap::from([("owner".into(), changes)]),
        &r,
        "platform_bits",
    )?;
    if execute {
        let caller = "fn main(){owner::run()}";
        crate::compare::fixture::rust_graph_client(&graph, &r, "owner", caller, b"")?;
        crate::compare::fixture::native_c_client(root, &label, caller, b"")?;
    }
    Ok(())
}
#[test]
fn compiler_checks_borrowed_records_from_another_crate() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    build(tmp.path(), false)
}
#[test]
#[ignore = "real fcntl calls with Rust, Rattle and Bazel on Linux x86-64"]
fn round_trip_the_thread_owner_on_a_private_pipe() -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    build(&root, true)
}

#[test]
fn refuse_opaque_or_unchecked_record_borrows() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let dir = tmp.path();
    let mut source = WIRE.to_owned();
    source.push_str(
        r#"
        #[repr(C,packed)]#[derive(Clone,Copy)] pub struct Packed{pub id:i32}
        #[repr(C)]#[derive(Clone,Copy)]pub struct Padding{pub a:i8,pub b:i64}
        #[repr(C)]#[derive(Clone,Copy)]pub struct Tail{pub a:i64,pub b:i8}
        #[repr(C)]#[derive(Clone,Copy)]pub struct Private{pub a:i32,b:i32}
        #[repr(C)]#[derive(Clone,Copy)]pub struct Invalid{pub half:bool}
        #[repr(C)]pub struct Owned{pub word:i32}
        #[repr(C)]#[derive(Clone,Copy)]pub struct Slot<T>{pub word:T}
        #[derive(Clone,Copy)]pub struct DefaultOrder{pub word:i32}
        #[repr(C)]#[derive(Clone,Copy)]pub struct Ptr{pub word:*const i32}
    "#,
    );
    let mut graph = Graph::from([
        ("platform_bits".to_owned(), package(dir, "api", API, true)?),
        ("wire".into(), package(dir, "wire", &source, true)?),
    ]);
    for (n, ty, arg) in [
        ("packed", "Packed", "&v"),
        ("padding", "Padding", "&v"),
        ("tail", "Tail", "&v"),
        ("hidden", "Private", "&v"),
        ("invalid", "Invalid", "&v"),
        ("owned", "Owned", "&v"),
        ("generic", "Slot<i32>", "&v"),
        ("plain", "DefaultOrder", "&v"),
        ("ptr", "Ptr", "&v"),
        ("temporary", "linux::Owner", "&v.clone()"),
        ("field", "linux::Owner", "&(v,).0"),
        ("derived", "linux::Owner", "&*(&v)"),
        ("expanded", "linux::Owner", "arg!(v)"),
    ] {
        let src = format!(
            "pub fn bad(v:wire::{ty})->i32{{macro_rules! arg{{($x:ident)=>{{&$x}}}} unsafe{{platform_bits::fcntl(0,15,{arg})}}}}"
        );
        let mut p = package(dir, n, &src, false)?;
        p.deps.insert("wire".into());
        graph.insert(n.into(), p);
    }
    let r = Resolver::new(&graph)?;
    for (name, p) in &graph {
        if p.deps.contains("wire") {
            let facts = r.binding_uses(name, p, "platform_bits", false)?;
            assert!(facts.contains("unsupported\tplatform_bits::fcntl"), "{name}: {facts}");
        }
    }
    Ok(())
}

#[test]
fn changed_owner_of_the_same_type_fails_replay() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let mut client = package(
        root,
        "client",
        r#"
        use wire::linux::{Owner,SET_OWNER};
        pub fn call(fd:i32,left:Owner,right:Owner)->i32 {
            unsafe{platform_bits::fcntl(fd,SET_OWNER,&left)}
        }
    "#,
        false,
    )?;
    client.deps.insert("wire".into());
    let graph = Graph::from([
        ("platform_bits".into(), package(root, "api", API, true)?),
        ("wire".into(), package(root, "wire", WIRE, true)?),
        ("client".into(), client),
    ]);
    let resolver = Resolver::new(&graph)?;
    let package = &graph["client"];
    let requirements = inventory(&resolver, &Runtime::load()?, "client", package, "platform_bits", &Bodies::default())?;
    let catalog = Catalog::new([&requirements.entries])?;
    let lib = source(root, &resolver, "platform_bits", &catalog.items)?;
    let client = variants::Client::new(&catalog, &requirements);
    assert!(client.aliases.is_empty());
    let copy = root.join("copy");
    crate::emit::copy(&package.src, &copy)?;
    let check = crate::resolve::CallCheck {
        resolver: &resolver,
        name: "client",
        package,
        provider: "platform_bits",
        source: &copy,
    };
    let (snapshots, edits) = check.arguments(&lib.rust, &requirements.conversions)?;
    assert_eq!(edits.len(), 1);
    let original = &snapshots[0];
    let fixed = lib.fixed.as_ref().unwrap();
    check.check(original, &lib.rust, fixed, &client.aliases)?;
    let path = copy.join("lib.rs");
    let src = fs::read_to_string(&path)?;
    let changed = src.replacen("&left", "&right", 1);
    assert_ne!(src, changed);
    fs::write(&path, changed)?;
    let err = check.check(original, &lib.rust, fixed, &client.aliases).unwrap_err();
    assert!(format!("{err:#}").contains("changed the variadic Rust call"), "{err:#}");
    Ok(())
}
