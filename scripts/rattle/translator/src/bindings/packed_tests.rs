use super::tests::package;
use super::*;
use std::process::Command;

#[test]
fn only_users_of_packed_records_need_the_field_pass() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let api = package(
        root,
        "api",
        r#"
        mod event {
            #[repr(C,packed)]#[derive(Copy,Clone)]
            pub struct Notice {pub kind:u32,pub u64:u64}
            unsafe extern "C" {
                pub fn getpid()->i32;
                pub fn fcntl(fd:i32,cmd:i32,...)->i32;
                pub fn read(fd:i32,data:*mut Notice,count:usize)->isize;
                pub fn write(fd:i32,data:Notice,count:usize)->isize;
            }
        }
        pub use event::*;
        // The same shape in an input API must never bypass discovery.
        #[repr(transparent)] #[derive(Clone,Copy)]
        pub struct Storage([u8;8]);
        impl Storage{
            pub const fn word(self)->u64{u64::from_ne_bytes(self.0)}
        }
    "#,
        true,
    )?;
    let use_record = r#"
        pub fn consume(v:&mut platform_bits::Notice)->u64{
            v.u64=5;
            let _=unsafe{platform_bits::fcntl(-1,0)};
            let _=unsafe{platform_bits::fcntl(-1,1,5i32)};
            let _=unsafe{platform_bits::read(-1,v,12)};
            v.u64
        }
    "#;
    let plain = "pub fn id()->i32 { unsafe{platform_bits::getpid()} }";
    let bad = "pub fn send(v:platform_bits::Notice)->isize{unsafe{platform_bits::write(-1,v,12)}}";
    let storage = "pub fn read(v:platform_bits::Storage)->u64{v.word()}";
    let graph = Graph::from([
        ("unrelated".into(), package(root, "unrelated", storage, false)?),
        ("platform_bits".into(), api),
        ("consumer".into(), package(root, "consumer", use_record, false)?),
        ("plain".into(), package(root, "plain", plain, false)?),
        ("by_value".into(), package(root, "by_value", bad, false)?),
    ]);
    let r = Resolver::new(&graph)?;
    let p = project(root, &graph, &crate::graph::order(&graph), &r, "platform_bits")?.context("missing notice")?;
    assert_eq!(p.allowed, BTreeSet::from(["consumer".into(), "plain".into()]), "{:?}", p.refused);
    assert!(p.refused.contains_key("by_value"));
    assert!(p.refused["unrelated"].contains("Storage"));
    assert_eq!(p.packed, BTreeSet::from(["consumer".into()]));
    assert_eq!(p.stage, PARTIAL);
    let dir = root.join(p.label.trim_start_matches("//"));
    let original = fs::read_to_string(dir.join("rust/lib.rs"))?;
    let dialect = fs::read_to_string(dir.join("src/lib.rt"))?;
    assert!(original.contains("#[repr(C, packed)]") && !dialect.contains("#[repr(C, packed)]"));
    assert!(dialect.contains("__bald_store_integer") && dialect.contains("impl ::std::fmt::Debug"));
    let mut labels = BTreeMap::from([("platform_bits".into(), p.label.clone())]);
    let bindings = BTreeMap::from([("platform_bits".into(), p)]);
    let mut edits = BTreeMap::new();
    for name in ["plain", "consumer"] {
        let inputs = crate::emit::Inputs { contracts: None, bindings: &bindings };
        let (label, changes) =
            crate::emit::generate_checked(root, name, &graph[name], &labels, &r, inputs, &mut vec![])?;
        let out = root.join(label.trim_start_matches("//"));
        assert_eq!(out.join("packed.json").is_file(), name == "consumer");
        assert_eq!(fs::read_to_string(out.join("src/lib.rs"))?.contains("__bald_store_integer"), name == "consumer");
        edits.insert(name.to_owned(), changes);
        labels.insert(name.to_owned(), label);
    }
    let p = &bindings["platform_bits"];
    p.verify(root, &graph, &labels, &edits, &r, "platform_bits")?;
    let mut facts = p.report["bindings"].clone();
    facts["packed"]["consumers"] = json!(["plain"]);
    assert!(packed::verify(&dir, &facts, &p.packed).is_err());
    let registry = packed::verify(&dir, &p.report["bindings"], &p.packed)?.unwrap();
    fs::write(root.join("packed.json"), "{}")?;
    assert!(packed::verify_consumer(&registry, root).is_err());
    Ok(())
}

#[test]
#[ignore = "locked Linux libc graph and Rattle with Bazel"]
fn exchange_two_packed_records_with_the_kernel() -> Result<()> {
    const CLIENT: &str = include_str!("../../fixtures/reach/packed_events.rs");
    let system = records::locked_libc()?;
    let tmp = tempfile::tempdir()?;
    let rust = records::control(tmp.path(), &system, CLIENT)?;
    let graph = records::case(tmp.path(), system, CLIENT)?;
    let (root, _tools) = crate::staging::workspace()?;
    let r = Resolver::new(&graph)?;
    let p = project(&root, &graph, &crate::graph::order(&graph), &r, "libc")?.context("missing epoll bindings")?;
    let name = "system_records";
    assert!(p.allowed.contains(name), "{:?}", p.refused);
    assert_eq!(p.stage, PARTIAL);
    let event = &p.report["bindings"]["declarations"]["epoll_event"];
    assert_eq!(
        event["layout"],
        json!({"size":12,"alignment":1,"packed":1,"fields":[
        {"field":"events","offset":0,"type":"u32"},{"field":"u64","offset":4,"type":"u64"}]})
    );
    let mut labels = BTreeMap::from([("libc".into(), p.label.clone())]);
    let bindings = BTreeMap::from([("libc".into(), p)]);
    let inputs = crate::emit::Inputs { contracts: None, bindings: &bindings };
    let (label, changes) = crate::emit::generate_checked(&root, name, &graph[name], &labels, &r, inputs, &mut vec![])?;
    assert!(changes.iter().any(|row| row["rule"] == "packed integer records"));
    assert!(changes.iter().any(|row| row["rule"] == CALL_RULE));
    let (_stage, image) = records::build(&root, &label)?;
    for _ in 0..2 {
        for program in [&rust, &image] {
            let output = Command::new(program).output()?;
            ensure!(
                output.status.success() && output.stdout.is_empty() && output.stderr.is_empty(),
                "packed events failed in {program:?}: {output:?}"
            );
        }
    }
    labels.insert(name.into(), label);
    bindings["libc"].verify(&root, &graph, &labels, &BTreeMap::from([(name.into(), changes)]), &r, "libc")?;
    Ok(())
}
