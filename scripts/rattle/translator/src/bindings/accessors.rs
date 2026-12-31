//! Private C view evidence must agree at every level of the projection.
use super::*;
use std::process::Command;

#[test]
fn private_views_check_receiver_storage_and_field_layouts() -> Result<()> {
    let runtime = Runtime::load()?;
    let facts = "record\t\tEvent\t32\t8\tdata:[u64; 4]:0\nview\tinternal\tEvent\tvalue\tinline\tdata\tplain\tFrame|16|8|n:i32:0,slot:self::Bits:8\tBits|8|8|ptr:*const u8:0,row:self::Pair:0\tPair|8|8|id:u64:0\tslot\trow\tid\tu64\nfunction\t\tgetpid\t\ti32\ncomplete\tapi";
    let parse = |evidence: &str| -> Result<String> {
        let mut request = Request::new();
        demand(&mut request, &runtime, "api", evidence, &Bodies::default())?;
        render(&Catalog::new([&request])?.items, View::Rust)
    };
    let generated = parse(facts)?;
    assert!(generated.contains("PhantomData<*const u8>"));
    assert!(generated.contains("MaybeUninit<self::Pair>"));
    assert!(generated.contains("#[inline] pub unsafe fn value(&self) -> u64"));
    for (before, after) in [
        ("Event\t32\t8\tdata:[u64; 4]", "Event\t8\t8\tdata:[u64; 1]"),
        ("Event\t32\t8\tdata:[u64; 4]", "Event\t32\t4\tdata:[u32; 8]"),
        ("slot:self::Bits:8", "slot:self::Bits:4"),
        ("Bits|8|8", "Bits|16|8"),
        ("ptr:*const u8:0", "ptr:*const u8:8"),
        ("ptr:*const u8:0", "ptr:[u64; 2]:0"),
        ("row:self::Pair:0", "row:self::Pair:1"),
        ("Pair|8|8", "Pair|8|4"),
        ("id:u64:0", "id:u64:8"),
        ("row:self::Pair", "row:self::Lost"),
        ("\trow\tid", "\trow\tn"),
        ("id\tu64", "id\ti64"),
        ("value\tinline", "value\talways"),
    ] {
        let other = facts.replace(before, after);
        assert_ne!(facts, other);
        assert!(parse(&other).is_err(), "{other}");
    }
    Ok(())
}

#[test]
fn only_the_observed_integer_read_is_admitted() -> Result<()> {
    use super::tests::package;
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let mut provider = package(
        root,
        "platform_bits",
        r#"
    mod private {
        unsafe extern "C" {pub fn getpid()->i32;}
        #[derive(Clone,Copy)] #[repr(C)]
        pub struct Event { heading:u32, words:[u32; 5] }
        #[derive(Clone,Copy)] #[repr(C)]
        struct Container { tag:u32, data:Storage }
        #[derive(Clone,Copy)] #[repr(C)]
        union Storage { pair:Pair, tag:u16 }
        #[derive(Clone,Copy)] #[repr(C)]
        struct Pair { first:u32, second:u32 }
        impl Event {
            #[inline] unsafe fn storage(&self)->&Storage{
                unsafe{ &(*(self as *const Self).cast::<Container>()).data }
            }
            #[inline] pub unsafe fn key(&self)->u32{unsafe{self.storage().pair.first}}
            pub unsafe fn adjusted(&self)->u32{unsafe{self.storage().pair.first.wrapping_add(1)}}
            pub unsafe fn other(&self)->u32{unsafe{getpid(); self.storage().pair.first}}
            pub unsafe fn twice(&self)->u32{unsafe{self.storage().pair.first ^ self.storage().pair.second}}
            pub unsafe fn different(&self)->u32{unsafe{self.storage().tag as u32}}
            pub unsafe fn argument(&self, i:u32)->u32{unsafe{self.storage().pair.first+i}}
            pub unsafe fn branch(&self)->u32{
                unsafe{if self.heading==0 {self.storage().pair.first}else{self.storage().pair.second}}
            }
            unsafe fn observed(&self)->&Storage{
                unsafe{getpid(); &(*(self as *const Self).cast::<Container>()).data}
            }
            pub unsafe fn indirect(&self)->u32{unsafe{self.observed().pair.first}}
        }
    }
    pub use private::*;
    "#,
        true,
    )?;
    provider.profile = json!({"debug_assertions":false,"overflow_checks":false});
    let mut graph = Graph::from([("platform_bits".into(), provider)]);
    let methods = ["key()", "adjusted()", "other()", "twice()", "different()", "argument(0)", "branch()", "indirect()"];
    for method in methods {
        let name = method.split_once('(').unwrap().0;
        let source = format!("use platform_bits::*; pub fn f(e:&Event)->u32{{unsafe{{getpid();e.{method}}}}}");
        graph.insert(name.into(), package(root, name, &source, false)?);
    }
    let r = Resolver::new(&graph)?;
    let p = project(root, &graph, &crate::graph::order(&graph), &r, "platform_bits")?
        .context("missing field projection")?;
    assert_eq!(p.allowed, BTreeSet::from(["key".into()]), "{:?}", p.refused);
    assert_eq!(p.refused.len(), methods.len() - 1);
    let source = fs::read_to_string(root.join(p.label.trim_start_matches("//")).join("src/lib.rs"))?;
    for (old, new) in [
        (".as_ptr()).first", ".as_ptr()).second"),
        (".as_ptr()).first", ".as_ptr()).first.wrapping_add(1)"),
        ("PhantomData<u16>", "PhantomData<i16>"),
        ("first: u32", "pub first: u32"),
        ("#[inline] ", ""),
        ("&(*(self as", "getpid(); &(*(self as"),
    ] {
        let bad = source.replace(old, new);
        assert_ne!(source, bad, "{old} in {source}");
        let changed = root.join("changed.rs");
        fs::write(&changed, bad)?;
        let lib = root.join("libchanged.rmeta");
        r.binding_metadata("platform_bits", &changed, &lib)?;
        let err = r.check_bindings("key", &graph["key"], "platform_bits", &lib, false, View::Rust).unwrap_err();
        assert!(format!("{err:#}").contains("resolved declarations changed"), "{err:#}");
    }
    Ok(())
}

#[test]
#[ignore = "locked Linux libc graph and Rattle with Bazel"]
fn real_and_synthetic_child_notifications() -> Result<()> {
    const CLIENT: &str = include_str!("../../fixtures/reach/union_views.rs");
    let system = records::locked_libc()?;
    let tmp = tempfile::tempdir()?;
    let rust = records::control(tmp.path(), &system, CLIENT)?;
    let graph = records::case(tmp.path(), system, CLIENT)?;
    let (root, _tools) = crate::staging::workspace()?;
    let r = Resolver::new(&graph)?;
    let p = project(&root, &graph, &crate::graph::order(&graph), &r, "libc")?.context("missing C views")?;
    let name = "system_records";
    assert!(p.allowed.contains(name), "{:?}", p.refused);
    let declarations = &p.report["bindings"]["declarations"];
    assert_eq!(declarations["siginfo_t"]["layout"]["size"], 128);
    assert_eq!(declarations["siginfo_t"]["layout"]["alignment"], 8);
    let views = declarations.as_object().unwrap().values().filter_map(|v| v.get("inline")).collect::<Vec<_>>();
    assert_eq!(views.iter().filter(|v| v["kind"] == "union field").count(), 2);
    assert_eq!(views.iter().filter(|v| v["kind"] == "private C view").count(), 1);
    assert_eq!(views.iter().filter(|v| v["kind"] == "private record").count(), 3);
    assert_eq!(p.stage, PARTIAL);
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
                "child notification failed in {program:?}: {output:?}"
            );
        }
    }
    labels.insert(name.into(), label);
    bindings["libc"].verify(&root, &graph, &labels, &BTreeMap::from([(name.into(), changes)]), &r, "libc")?;
    Ok(())
}
