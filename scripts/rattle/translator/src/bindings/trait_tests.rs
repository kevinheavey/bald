//! Behavioral and rejection coverage for record methods.
use super::tests::package;
use super::*;
use std::process::Command;

#[test]
fn reject_detached_or_inconsistent_record_methods() -> Result<()> {
    let runtime = Runtime::load()?;
    let parse = |facts: &str| -> Result<_> {
        let mut req = Request::new();
        demand(&mut req, &runtime, "api", facts, &Bodies::default())?;
        Ok(req)
    };
    let facts = "record\tinner\tLayer\t8\t4\ta:u32:0,b:u32:4\nrecord-trait\tinner\tLayer\tPartialEq\tcompare\tb,a\t12\nrecord-trait\tinner\tLayer\tEq\tmarker\t\t-\nrecord-trait\tinner\tLayer\tHash\tborrow\tb,a\t5\nfunction\t\tgetpid\t\ti32\ncomplete\tapi";
    let approved = parse(facts)?;
    let code = render(&Catalog::new([&approved])?.items, View::Rust)?;
    assert!(code.contains("self.b == other.b && self.a == other.a"));
    assert!(code.contains("self.b.hash(state); self.a.hash(state);"));
    for bad in [
        facts.replace("inner\tLayer\tPartialEq", "outer\tLayer\tPartialEq"),
        facts.replace("Eq\tmarker", "Eq\tborrow"),
        facts.replace("Hash\tborrow", "Debug\tborrow"),
        facts.replace("Hash\tborrow\tb,a\t5", "Hash\tborrow\tb,a\t05"),
        facts.replace("b,a\t12", "b,a\t-"),
        facts.replace("b,a\t12", "missing,a\t12"),
        facts.replace("b,a\t12", "\t12"),
        facts.replace("Eq\tmarker\t\t-", "Eq\tmarker\t\t1"),
        facts.replace("PartialEq\tcompare\tb,a\t12", "Debug\tderive\t\t-"),
        facts.replace("Hash\tborrow\tb,a\t5", "Eq\tmarker\t\t-"),
        facts.replace("Hash\tborrow\tb,a\t5", "Debug\ttype_name\t\t1"),
    ] {
        assert!(parse(&bad).is_err(), "{bad}");
    }
    for changed in [facts.replace("b,a\t12", "b,a\t13"), facts.replace("b,a\t5", "a,b\t5")] {
        assert!(Catalog::new([&approved, &parse(&changed)?]).is_err());
    }
    Ok(())
}

#[test]
fn require_real_derives_and_the_entire_handwritten_method() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let api = package(
        root,
        "api",
        r#"
        use core::fmt::Debug as Show;
        #[repr(C)]
        #[derive(Clone,Copy,Show,PartialEq,Eq,Hash)]
        pub struct Live {pub x:u32}
        #[repr(C)]
        #[derive(Clone,Copy)]
        pub struct Pair {pub x:u32, pub y:u32}
        impl PartialEq for Pair {
            fn eq(&self,other:&Self)->bool{self.x==other.x || self.y==other.y}
        }
        unsafe extern "C"{pub fn getpid()->i32;}
    "#,
        true,
    )?;
    let f = "pub fn f(a:platform_bits::Live,b:platform_bits::Live)->bool{(unsafe{platform_bits::getpid()}>0) && a==b}";
    let g = Graph::from([
        ("platform_bits".into(), api),
        ("client".into(), package(root, "client", f, false)?),
        ("changed".into(), package(root, "changed", &f.replace("Live", "Pair"), false)?),
    ]);
    let r = Resolver::new(&g)?;
    let p = project(root, &g, &crate::graph::order(&g), &r, "platform_bits")?.context("missing simple record")?;
    assert_eq!(p.allowed, BTreeSet::from(["client".to_owned()]), "{:?}", p.refused);
    assert!(p.refused["changed"].contains("resolved declarations changed"), "{:?}", p.refused);
    let methods = &p.report["bindings"]["declarations"]["Live"]["inline"]["record_traits"];
    for name in ["Debug", "PartialEq", "Eq", "Hash"] {
        assert_eq!(methods[name]["rule"], "derive");
    }
    Ok(())
}

#[test]
#[ignore = "locked libc with extra_traits, Rattle and Bazel"]
fn recorded_field_order_and_nullable_callbacks() -> Result<()> {
    const CLIENT: &str = include_str!("../../fixtures/reach/record_traits.rs");
    let mut system = records::locked_libc()?;
    if !system.features.iter().any(|name| name == "extra_traits") {
        system.features.push("extra_traits".into());
        system.features.sort();
    }
    exercise(system, CLIENT, |p| {
        let decls = &p.report["bindings"]["declarations"];
        assert_eq!(decls["Padding"]["inline"]["record_traits"]["Debug"]["rule"], "type_name");
        assert_eq!(decls["epoll_event"]["inline"]["record_traits"]["Hash"]["rule"], "copy");
        assert_eq!(
            decls["sigevent"]["inline"]["record_traits"]["Hash"]["fields"],
            json!(["sigev_value", "sigev_signo", "sigev_notify", "sigev_notify_thread_id"])
        );
        assert!(decls["sigaction"]["inline"]["callback_item"].is_string());
    })
}

#[test]
#[ignore = "Rattle and Bazel on x86-64 Linux"]
fn required_callback_in_the_first_field() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let system = package(
        tmp.path(),
        "libc",
        r#"
        #![allow(unpredictable_function_pointer_comparisons)]
        unsafe extern "C"{pub fn getpid()->i32;}
        #[repr(C)] #[derive(Clone,Copy,Debug,PartialEq,Eq,Hash)]
        pub struct Callback{pub code:unsafe extern "C" fn(i32)->i32,pub tag:u16}
    "#,
        true,
    )?;
    let client = r#"
        use std::hash::{Hash,Hasher,DefaultHasher};
        unsafe extern "C" fn plus(i:i32)->i32{i.wrapping_add(1)}
        unsafe extern "C" fn minus(i:i32)->i32{i.wrapping_sub(1)}
        pub fn run(){
            assert!(unsafe{libc::getpid()}>0);
            let a=libc::Callback{code:plus,tag:1};
            let b=libc::Callback{code:minus,tag:1};
            let copy=a;
            assert!(a==copy && a!=b);
            assert_eq!(unsafe{(a.code)(41)},42);
            let p=unsafe{std::mem::transmute::<unsafe extern "C" fn(i32)->i32,*const ()>(a.code)};
            let mut expected=DefaultHasher::new();
            let mut actual=DefaultHasher::new();
            p.hash(&mut expected);
            a.tag.hash(&mut expected);
            a.hash(&mut actual);
            assert_eq!(actual.finish(),expected.finish());
            assert_eq!(format!("{:?}",a),format!("Callback {{ code: {:?}, tag: 1 }}",p));
        }
    "#;
    exercise(system, client, |p| {
        let decl = &p.report["bindings"]["declarations"]["Callback"];
        assert!(decl["inline"]["callback_item"].is_string());
        assert!(decl["item"].as_str().unwrap().contains("unsafe extern \"C\" fn(i32) -> i32"));
    })
}

fn exercise(system: Package, client: &str, verify: impl FnOnce(&Projection)) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let rust = records::control(tmp.path(), &system, client)?;
    let graph = records::case(tmp.path(), system, client)?;
    let (root, _tools) = crate::staging::workspace()?;
    let r = Resolver::new(&graph)?;
    let p = project(&root, &graph, &crate::graph::order(&graph), &r, "libc")?.context("missing record methods")?;
    let name = "system_records";
    assert!(p.allowed.contains(name), "{:?}", p.refused);
    assert_eq!(p.stage, PARTIAL);
    verify(&p);
    let mut labels = BTreeMap::from([("libc".into(), p.label.clone())]);
    let bindings = BTreeMap::from([("libc".into(), p)]);
    let inputs = crate::emit::Inputs { contracts: None, bindings: &bindings };
    let (label, changes) = crate::emit::generate_checked(&root, name, &graph[name], &labels, &r, inputs, &mut vec![])?;
    let (_stage, image) = records::build(&root, &label)?;
    for _ in 0..2 {
        for program in [&rust, &image] {
            let output = Command::new(program).output()?;
            ensure!(
                output.status.success() && output.stdout.is_empty() && output.stderr.is_empty(),
                "record methods failed in {program:?}: {output:?}"
            );
        }
    }
    labels.insert(name.into(), label);
    bindings["libc"].verify(&root, &graph, &labels, &BTreeMap::from([(name.into(), changes)]), &r, "libc")?;
    Ok(())
}
