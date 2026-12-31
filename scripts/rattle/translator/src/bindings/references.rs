//! Exercise variadic references from the HIR inventory through the
//! fixed imports and the separately compiled reborrow control.
use super::tests::package;
use super::*;
use std::process::Command;

const API: &str = r#"
    #[repr(C)]
    #[derive(Clone,Copy)]
    pub struct Range {pub begin:u64,pub end:u64}
    unsafe extern "C"{pub fn syscall(which:i64,...)->i64;}
"#;

#[test]
fn references_retain_mutability_and_their_own_build_scope() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let client = r#"
        use std::sync::atomic::AtomicI32;
        static STATE:AtomicI32=AtomicI32::new(1);
        pub fn read(buffer:&mut platform_bits::Range)->i64{
            unsafe{platform_bits::syscall(0,&STATE,buffer)}
        }
        #[cfg(test)]pub fn write()->i64{
            let values=[1u16;4];
            unsafe{platform_bits::syscall(0,&values)}
        }
    "#;
    let g = Graph::from([
        ("platform_bits".into(), package(root, "api", API, true)?),
        ("client".into(), package(root, "client", client, false)?),
    ]);
    let r = Resolver::new(&g)?;
    let input = inventory(&r, &Runtime::load()?, "client", &g["client"], "platform_bits", &Bodies::default())?;
    let request = &input.entries;
    assert!(declarations::reborrows(request));
    let catalog = Catalog::new([request])?;
    let lib = source(root, &r, "platform_bits", &catalog.items)?;
    let client = variants::Client::new(&catalog, &input);
    assert_eq!(client.aliases.len(), 1);
    trial(&r, "client", &g["client"], "platform_bits", &lib, &client)?;
    let copy = root.join("copy");
    crate::emit::copy(&g["client"].src, &copy)?;
    let check = crate::resolve::CallCheck {
        resolver: &r,
        name: "client",
        package: &g["client"],
        provider: "platform_bits",
        source: &copy,
    };
    let report = variants::specialize(&check, &lib, &client)?;
    let local = &report["local_reborrows"];
    assert_eq!(local["library"].as_array().unwrap().len(), 1);
    assert_eq!(local["library"][0]["type"], "&mut crate::Range");
    assert_eq!(local["library"][0]["argument"], "buffer");
    assert_eq!(local["tests"].as_array().unwrap().len(), 2);
    assert!(local["tests"].as_array().unwrap().iter().any(|s| s["argument"] == "&values" && s["type"] == "&[u16; 4]"));
    let prior = &report["static_reborrows"];
    assert_eq!(prior["library"], prior["tests"]);
    assert_eq!(prior["library"][0]["argument"], "&STATE");
    let text = fs::read_to_string(copy.join("lib.rs"))?;
    assert!(
        text.contains("&STATE,buffer")
            && text.contains(",&values)")
            && !text.contains("&*")
            && !text.contains("&mut *")
    );
    Ok(())
}

#[test]
fn constant_addresses_retain_the_promoted_value_in_both_modes() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let caller = r#"
        type Mask=u64;
        const CHOICE:Mask=(1u64 << 63)+5;
        pub fn use_mask(out:*mut Mask)->i64{
            unsafe{platform_bits::syscall(14i64,0i32,&CHOICE,out,8usize)}
        }
        #[cfg(test)]pub fn extra()->i64{
            const NEG:i16=-2;
            unsafe{platform_bits::syscall(1i64,&NEG)}
        }
    "#;
    let graph = Graph::from([
        ("platform_bits".into(), package(root, "api", API, true)?),
        ("client".into(), package(root, "client", caller, false)?),
    ]);
    let r = Resolver::new(&graph)?;
    let p = project(root, &graph, &crate::graph::order(&graph), &r, "platform_bits")?.context("missing C provider")?;
    let model = p.specializations.as_ref().context("missing reborrow control")?;
    let copy = root.join("copy");
    crate::emit::copy(&graph["client"].src, &copy)?;
    let inspector = crate::resolve::CallCheck {
        resolver: &r,
        name: "client",
        package: &graph["client"],
        provider: "platform_bits",
        source: &copy,
    };
    let before = inspector.sites(&model.metadata.rust, false)?;
    let report = p.specialize(&inspector, None)?.unwrap();
    let cases = &report["constant_reborrows"];
    let rows = cases["library"].as_array().unwrap();
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0]["type"], "&u64");
    assert_eq!(rows[0]["bits"], "9223372036854775813");
    assert_eq!(rows[0]["argument"], "&CHOICE");
    let tests = cases["tests"].as_array().unwrap();
    assert_eq!(tests.len(), 2);
    assert!(tests.iter().any(|v| v["type"] == "&i16" && v["argument"] == "&NEG" && v["bits"] == "65534"));
    let output = fs::read_to_string(copy.join("lib.rs"))?;
    assert!(output.contains("&CHOICE,out") && output.contains("&NEG)") && !output.contains("&*"));
    let changed = output.replace("63)+5", "63)+6");
    assert_ne!(changed, output);
    fs::write(copy.join("lib.rs"), changed)?;
    let err = inspector
        .check(&before, &model.metadata.rust, model.metadata.fixed.as_ref().unwrap(), &model.clients["client"].aliases)
        .unwrap_err();
    assert!(format!("{err:#}").contains("changed the variadic Rust call"), "{err:#}");
    Ok(())
}

#[test]
fn no_implicit_reborrows_of_unchecked_places() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let mut g = Graph::from([("platform_bits".into(), package(root, "api", API, true)?)]);
    for (name, setup, argument) in [
        ("empty", "let x=[0i32;0];", "&x"),
        ("slice", "let x:&[u8]=&[1,2,3];", "x"),
        ("argument", "let x=0i32;", "&x.clone()"),
        ("temporary", "", "&123i32"),
        ("project", "let mut x=(1i32,2i32);", "&mut x.0"),
        ("global", "static X:i64=1;", "&X"),
        ("mut_const", "const X:i64=1;", "&mut X"),
        ("array_const", "const X:[u64;1]=[1];", "&X"),
        ("associated", "struct S;impl S{const X:i64=1;}", "&S::X"),
        ("expanded_const", "macro_rules! m{()=>{const X:i64=1;}}m!();", "&X"),
        ("deref", "let x=Box::new(1i32);", "&*x"),
        ("nested", "let x=&1i32;", "&x"),
        ("caller", "#[repr(C)]struct Local(i32);let x=Local(1);", "&x"),
        ("expanded", "let x=0;macro_rules! arg{()=>{&x}}", "arg!()"),
    ] {
        let src = format!("pub fn run()->i64{{{setup} unsafe{{platform_bits::syscall(0,{argument})}}}}");
        g.insert(name.into(), package(root, name, &src, false)?);
    }
    g.insert(
        "capture".into(),
        package(
            root,
            "capture",
            "pub fn run()->i64{let x=2i32;let f=||unsafe{platform_bits::syscall(0,&x)};f()}",
            false,
        )?,
    );
    let r = Resolver::new(&g)?;
    for (name, p) in &g {
        if name == "platform_bits" {
            continue;
        }
        let facts = r.binding_uses(name, p, "platform_bits", false)?;
        assert!(facts.contains("unsupported\tplatform_bits::syscall"), "{name} {facts}");
    }
    Ok(())
}

#[test]
fn reference_types_must_match_the_owning_inventory() -> Result<()> {
    let runtime = Runtime::load()?;
    let row = "record\t\tSlot\t8\t8\tindex:usize:0\ncomplete\tapi";
    let parse = |args: &str, tail: &str| {
        demand(
            &mut Request::new(),
            &runtime,
            "api",
            &format!("variadic\t\tsyscall\t{args}\t{tail}\ti64\n{row}"),
            &Bodies::default(),
        )
    };
    parse("i64", "&crate::Slot,&mut [u8; 16],&u32")?;
    for value in [
        "&crate::Missing",
        "&mut *const i32",
        "&[i32]",
        "&mut [i32; 0]",
        "&[u8; 01]",
        "&&u64",
        "&str",
        "&[i32; 18446744073709551615]",
    ] {
        assert!(parse("i64", value).is_err(), "{value}");
    }
    assert!(parse("&i64", "&mut u32").is_err());
    Ok(())
}

#[test]
#[ignore = "locked Linux libc graph and Rattle with Bazel"]
fn variadic_file_locks_queries_and_binary_io() -> Result<()> {
    const CLIENT: &str = include_str!("../../fixtures/reach/variadic_references.rs");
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
    let report = changes.iter().find(|row| row["rule"] == CALL_RULE).context("missing reference control")?;
    assert!(report.get("static_reborrows").is_none());
    let local = &report["local_reborrows"];
    assert_eq!(local["library"], local["tests"]);
    let args = local["library"].as_array().unwrap();
    let constants = &report["constant_reborrows"];
    assert_eq!(constants["library"], constants["tests"]);
    let masks = constants["library"].as_array().unwrap();
    assert_eq!(masks.len(), 1);
    assert_eq!(masks[0]["type"], "&u64");
    assert_eq!(masks[0]["argument"], "&BLOCKED");
    assert_eq!(masks[0]["bits"], "2560");
    assert_eq!(args.len(), 8);
    assert_eq!(
        args.iter().map(|s| s["type"].as_str().unwrap()).collect::<BTreeSet<_>>(),
        BTreeSet::from([
            "&crate::flock",
            "&mut crate::flock",
            "&mut i32",
            "&[u8; 16]",
            "&mut [u8; 16]",
            "&u64",
            "&mut u64"
        ])
    );
    let (_stage, image) = records::build(&root, &label)?;
    let input = tmp.path().join("bytes");
    for bytes in [*b"\xff\0ab456\x8089ABCDEF", *b"zyxwvutsrqp\0\x80\xff0\n"] {
        fs::write(&input, bytes)?;
        for program in [&rust, &image] {
            let output = Command::new(program).stdin(fs::File::open(&input)?).output()?;
            ensure!(
                output.status.success() && output.stdout == bytes && output.stderr.is_empty(),
                "variadic references failed in {program:?}: {output:?}"
            );
        }
    }
    labels.insert(name.into(), label);
    bindings["libc"].verify(&root, &graph, &labels, &BTreeMap::from([(name.into(), changes)]), &r, "libc")?;
    Ok(())
}
