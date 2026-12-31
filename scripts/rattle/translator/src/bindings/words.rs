//! ABI arguments must meet the representation checks in every build.
use super::tests::package;
use super::*;
use std::process::Command;

const API: &str = r#"unsafe extern "C"{pub fn syscall(call:i64,...)->i64;}"#;

#[test]
fn one_import_uses_real_storage_and_retains_argument_order() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let code = r#"
        #![deny(unused_parens)]
        #[derive(Clone,Copy)]#[repr(transparent)]
        pub struct NonZero(u32);
        impl NonZero{
            pub fn get(&self)->u32{77}
            pub fn bits(&self)->u32{88}
        }
        pub fn send(x:NonZero,y:NonZero,count:core::num::NonZeroUsize)->i64{
            let mut ready=0i32;
            unsafe{platform_bits::syscall(1,x,y,count,&mut ready)}
        }
        #[cfg(test)]pub fn additional(x:NonZero,n:usize)->i64{
            let mut done=0i32;
            unsafe{platform_bits::syscall(1,x,0u32,n,&mut done)}
        }
    "#;
    let graph = Graph::from([
        ("platform_bits".into(), package(root, "api", API, true)?),
        ("client".into(), package(root, "client", code, false)?),
    ]);
    let r = Resolver::new(&graph)?;
    let requirements =
        inventory(&r, &Runtime::load()?, "client", &graph["client"], "platform_bits", &Bodies::default())?;
    assert_eq!(requirements.conversions[0].len(), 3);
    assert_eq!(requirements.conversions[1].len(), 4);
    let catalog = Catalog::new([&requirements.entries])?;
    let client = variants::Client::new(&catalog, &requirements);
    assert!(client.aliases.is_empty() && client.needed());
    let lib = source(root, &r, "platform_bits", &catalog.items)?;
    trial(&r, "client", &graph["client"], "platform_bits", &lib, &client)?;
    let copy = root.join("copy");
    crate::emit::copy(&graph["client"].src, &copy)?;
    let check = crate::resolve::CallCheck {
        resolver: &r,
        name: "client",
        package: &graph["client"],
        provider: "platform_bits",
        source: &copy,
    };
    let mut wrong = requirements.conversions.clone();
    wrong[1].pop();
    assert!(check.arguments(&lib.rust, &wrong).is_err());
    let (before, report) = check.arguments(&lib.rust, &requirements.conversions)?;
    assert_eq!(report.len(), 4);
    assert_eq!(report.iter().filter(|v| v["operation"] == "bits").count(), 3);
    assert_eq!(report.iter().filter(|v| v["operation"] == "get").count(), 1);
    let path = copy.join("lib.rs");
    let translated = fs::read_to_string(&path)?;
    assert!(!translated.contains("x.bits()") && !translated.contains("x.get()"));
    check.check(&before[0], &lib.rust, lib.fixed.as_ref().unwrap(), &client.aliases)?;
    let changed = translated.replacen("transmute::<_, u32>(x)", "transmute::<_, u32>(y)", 1);
    assert_ne!(translated, changed);
    fs::write(&path, changed)?;
    assert!(check.check(&before[0], &lib.rust, lib.fixed.as_ref().unwrap(), &client.aliases).is_err());
    Ok(())
}

#[test]
fn reject_unproven_layouts_and_nonlocal_conversions() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let mut graph = Graph::from([("platform_bits".into(), package(root, "api", API, true)?)]);
    for (name, ty) in [
        ("ordinary", "#[repr(C)]#[derive(Clone,Copy)]pub struct T(u32);"),
        ("unique", "#[repr(transparent)]pub struct T(i64);"),
        ("float", "#[repr(transparent)]#[derive(Clone,Copy)]pub struct T(f64);"),
        ("narrow", "type T=core::num::NonZeroU16;"),
        ("private_pointer", "#[repr(transparent)]#[derive(Clone,Copy)]pub struct T(*mut i32);"),
        ("marker", "#[repr(transparent)]#[derive(Clone,Copy)]pub struct T(i32,());"),
        ("generic", "#[repr(transparent)]#[derive(Clone,Copy)]pub struct W<T>(T);type T=W<u32>;"),
    ] {
        let s = format!("{ty} pub fn use_value(x:T)->i64{{unsafe{{platform_bits::syscall(0,x)}}}}");
        graph.insert(name.into(), package(root, name, &s, false)?);
    }
    for (name, arg) in [("constructor", "Word(1)"), ("field", "pair.0"), ("returned", "next()")] {
        let s = format!(
            "#[repr(transparent)]#[derive(Clone,Copy)]pub struct Word(i32);
            fn next()->Word{{Word(1)}}pub fn run(pair:(Word,Word))->i64{{unsafe{{platform_bits::syscall(1,{arg})}}}}"
        );
        graph.insert(name.into(), package(root, name, &s, false)?);
    }
    let r = Resolver::new(&graph)?;
    for (name, p) in &graph {
        if name == "platform_bits" {
            continue;
        }
        let facts = r.binding_uses(name, p, "platform_bits", false)?;
        assert!(facts.contains("unsupported\tplatform_bits::syscall"), "{name}: {facts}");
    }
    Ok(())
}

#[test]
#[ignore = "locked Linux libc graph and Rattle with Bazel"]
fn exact_integer_and_pointer_representations_in_kernel_calls() -> Result<()> {
    const CLIENT: &str = include_str!("../../fixtures/reach/variadic_words.rs");
    let system = records::locked_libc()?;
    let tmp = tempfile::tempdir()?;
    let rust = records::control(tmp.path(), &system, CLIENT)?;
    let graph = records::case(tmp.path(), system, CLIENT)?;
    let (root, _tools) = crate::staging::workspace()?;
    let r = Resolver::new(&graph)?;
    let p = project(&root, &graph, &crate::graph::order(&graph), &r, "libc")?.context("missing Linux bindings")?;
    let name = "system_records";
    assert!(p.allowed.contains(name), "{:?}", p.refused);
    let mut labels = BTreeMap::from([("libc".into(), p.label.clone())]);
    let bindings = BTreeMap::from([("libc".into(), p)]);
    let inputs = crate::emit::Inputs { contracts: None, bindings: &bindings };
    let (label, changes) = crate::emit::generate_checked(&root, name, &graph[name], &labels, &r, inputs, &mut vec![])?;
    let report = changes.iter().find(|row| row["rule"] == CALL_RULE).context("missing ABI argument record")?;
    let args = report["argument_conversions"].as_array().unwrap();
    assert_eq!(args.len(), 3);
    assert_eq!(args[0]["abi_type"], "i32");
    assert_eq!(args[1]["abi_type"], "usize");
    assert_eq!(args[2]["abi_type"], "*mut crate::timespec");
    assert_eq!(args[2]["before"], "&mut stamp as *mut Timestamp");
    assert_eq!(report["sites"].as_array().unwrap().len(), 1);
    let (_stage, image) = records::build(&root, &label)?;
    for _ in 0..2 {
        for program in [&rust, &image] {
            let output = Command::new(program).output()?;
            ensure!(
                output.status.success() && output.stdout == b"raw\xff\0!\n" && output.stderr.is_empty(),
                "ABI argument failed in {program:?}: {output:?}"
            );
        }
    }
    labels.insert(name.into(), label);
    bindings["libc"].verify(&root, &graph, &labels, &BTreeMap::from([(name.into(), changes)]), &r, "libc")?;
    Ok(())
}

#[test]
fn verify_call_sites_inside_item_macros_after_expansion() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let mut g = Graph::from([("platform_bits".to_owned(), package(root, "api", API, true)?)]);
    let wrapper = r#"
        #![deny(unused_parens)]
        pub const SOURCE_NAME:&str=file!();
        #[test] fn source_location(){assert!(SOURCE_NAME.ends_with("lib.rs"));}
        macro_rules! emit {($i:item)=>{$i};}
        macro_rules! outer {($i:item)=>{emit!{$i}};}
        outer!{
            pub fn first(n:core::num::NonZeroUsize)->i64{
                unsafe{platform_bits::syscall(8,n)}
            }
        }
        outer!{
            pub fn second()->i64{
                let mut x=0i32;
                unsafe{platform_bits::syscall(4,&mut x)}
            }
        }
        #[cfg(test)]
        outer!{pub fn third()->i64{unsafe{platform_bits::syscall(2,2i32)}}}
    "#;
    let captured = r#"
        macro_rules! capture {($i:item)=>{pub const SOURCE:&str=stringify!($i);$i};}
        capture! {
            pub fn call(n:core::num::NonZeroUsize)->i64{
                unsafe{platform_bits::syscall(9,n)}
            }
        }
        pub fn other()->i64{unsafe{platform_bits::syscall(1,2i32)}}
    "#;
    let twice = r#"
        macro_rules! pair {($i:expr)=>{($i,$i)};}
        pub fn calls(n:core::num::NonZeroUsize)->(i64,i64){
            unsafe{pair!(platform_bits::syscall(9,n))}
        }
    "#;
    for (name, body) in [
        ("plain", wrapper.to_owned()),
        ("duplicate", twice.to_owned()),
        ("stringified", captured.to_owned()),
        ("observed_name", captured.replace("core::num::NonZeroUsize", "usize")),
        ("observed_reference", captured.replace("core::num::NonZeroUsize", "&mut i32")),
    ] {
        g.insert(name.into(), package(root, name, &body, false)?);
    }
    let r = Resolver::new(&g)?;
    let p =
        project(root, &g, &crate::graph::order(&g), &r, "platform_bits")?.context("missing conditional consumer")?;
    assert_eq!(p.allowed, BTreeSet::from(["plain".to_owned()]), "{:?}", p.refused);
    for (name, why) in [
        ("duplicate", "repeated ABI conversion"),
        ("stringified", "conversion changed expanded syntax"),
        ("observed_name", "callee change affected expanded syntax"),
        ("observed_reference", "reborrow changed expanded syntax"),
    ] {
        assert!(p.refused[name].contains(why), "{:?}", p.refused);
    }
    Ok(())
}
