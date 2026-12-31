use super::tests::package;
use super::*;

#[test]
fn inline_definitions_are_linked_to_both_rust_bodies() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let provider = package(
        root,
        "api",
        r#"
        mod data {
            unsafe extern "C" {pub fn getpid()->i32;}
            macro_rules! emit {
                ($name:ident,$x:ident,$term:expr)=>{#[inline] pub const extern "C" fn $name($x:i32)->bool{$term}};
            }
            emit!(marked,n,((n & 127)+1) as i8 >= 2);
            pub const fn packed(a:u32,b:u16)->u32{(a<<8)|(b as u32)}
            pub const fn used()->bool{true}
            pub const fn unrelated(x:i32)->i32{x+1}
            pub const fn branch(x:i32)->i32{if x==1{4}else{7}}
            pub const fn nested(x:i32)->i32{unrelated(x)}
            pub fn dynamic(x:i32)->i32{x*2}
            pub const unsafe fn opaque(x:i32)->i32{x}
        }
        pub use data::*;
    "#,
        true,
    )?;
    let mut g = Graph::from([("platform_bits".into(), provider)]);
    let client = r#"
        use platform_bits::{marked, packed, used};
        const FLAG:bool=marked(1);
        pub fn run(x:i32)->bool{let _=unsafe{platform_bits::getpid()}; FLAG && used() && marked(x) && packed(x as u32,1)!=0}
    "#;
    g.insert("client".into(), package(root, "client", client, false)?);
    for (name, body) in [
        ("branch", "platform_bits::branch(x)"),
        ("nested", "platform_bits::nested(x)"),
        ("dynamic", "platform_bits::dynamic(x)"),
        ("opaque", "platform_bits::opaque(x)"),
        ("address", "platform_bits::marked as usize as i32"),
    ] {
        let src = format!("pub fn run(x:i32)->i32{{unsafe{{platform_bits::getpid();{body}}}}}");
        g.insert(name.into(), package(root, name, &src, false)?);
    }
    let r = Resolver::new(&g)?;
    let surface = project(root, &g, &crate::graph::order(&g), &r, "platform_bits")?.context("no retained functions")?;
    assert_eq!(surface.allowed, BTreeSet::from(["client".into()]), "{:?}", surface.refused);
    assert_eq!(surface.refused.len(), 5);
    assert_eq!(surface.stage, PARTIAL);
    let items = &surface.report["bindings"]["declarations"];
    assert_eq!(items.as_object().unwrap().len(), 4);
    assert!(items["unrelated"].is_null());
    assert!(items["marked"]["inline"]["runtime_mir"].is_string());
    assert!(items["marked"]["inline"]["ctfe_mir"].is_string());
    assert_eq!(items["packed"]["inline"]["abi"], "Rust");
    assert_eq!(items["marked"]["inline"]["abi"], "C");
    assert_eq!(items["marked"]["modules"], json!(["data"]));
    let source = fs::read_to_string(root.join(surface.label.trim_start_matches("//")).join("src/lib.rs"))?;
    for bad in [
        source.replace("127i32", "126i32"),
        source.replace("v0 << 8i32", "v0 >> 8i32"),
        source.replace("extern \"C\" fn marked", "fn marked"),
        source.replace("#[inline]", ""),
        source.replace("{ true }", "{ false }"),
    ] {
        assert_ne!(bad, source);
        let changed = root.join("changed.rs");
        fs::write(&changed, bad)?;
        let lib = root.join("libchanged.rmeta");
        r.binding_metadata("platform_bits", &changed, &lib)?;
        let err = r.check_bindings("client", &g["client"], "platform_bits", &lib, false, View::Rust).unwrap_err();
        assert!(format!("{err:#}").contains("resolved declarations changed"), "{err:#}");
    }
    Ok(())
}

#[test]
fn direct_integer_wrappers_require_exact_calls() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let api = r#"
        mod os {
            unsafe extern "C" {
                pub fn getpid()->i32;
                pub fn getppid()->i32;
                pub fn getpgid(value:i32)->i32;
                pub fn dup2(a:i32,b:i32)->i32;
                #[link_name="getpid"] pub fn renamed()->i32;
                pub fn printf(fmt:*const u8,...)->i32;
                pub fn __unknown_link_test__()->i32;
                fn getpgrp()->i32;
            }
            macro_rules! wrap {
                ($name:ident,$callee:ident)=>{#[inline] pub extern "C" fn $name()->i32{unsafe{$callee()}}};
            }
            wrap!(process,getpid);
            wrap!(aliased,renamed);
            wrap!(private,getpgrp);
            wrap!(missing,__unknown_link_test__);
            #[inline] pub fn group(n:i32)->i32 {unsafe {getpgid(n)}}
            pub fn pair(a:i32,b:i32)->i32 {unsafe {dup2(a,b)}}
            pub fn swapped(a:i32,b:i32)->i32 {unsafe {dup2(b,a)}}
            pub fn repeated(a:i32,_b:i32)->i32 {unsafe {dup2(a,a)}}
            pub fn changed(a:i32)->i32 {unsafe {getpgid(a+1)}}
            pub fn extra()->i32 {unsafe {let _ = getppid(); getpid()}}
            pub fn narrowed()->i16 {unsafe {getpid() as i16}}
            pub fn nested()->i32 {process()}
            pub fn indirect()->i32 {unsafe {let p=getpid; p()}}
            pub fn retyped(n:u32)->i32 {unsafe {getpgid(n as i32)}}
            pub fn variadic()->i32 {unsafe {printf(b"abc\0".as_ptr())}}
            pub unsafe fn unchecked()->i32 {unsafe {getpid()}}
        }
        pub use os::*;
    "#;
    let mut graph = Graph::from([("platform_bits".into(), package(root, "platform_bits", api, true)?)]);
    let client = "pub fn check(a:i32,b:i32)->(i32,i32,i32){(platform_bits::process(),platform_bits::group(a),platform_bits::pair(a,b))}";
    graph.insert("client".into(), package(root, "client", client, false)?);
    for (i, body) in [
        "swapped(1,2)",
        "repeated(1,2)",
        "changed(1)",
        "aliased()",
        "private()",
        "missing()",
        "extra()",
        "narrowed()",
        "nested()",
        "indirect()",
        "retyped(1)",
        "variadic()",
        "unchecked()",
        "process as fnptr",
    ]
    .into_iter()
    .enumerate()
    {
        let name = format!("refused{i}");
        let source =
            format!("type fnptr=extern \"C\" fn()->i32;pub fn use_api(){{unsafe{{let _=platform_bits::{body};}}}}");
        graph.insert(name.clone(), package(root, &name, &source, false)?);
    }
    let r = Resolver::new(&graph)?;
    let surface = project(root, &graph, &crate::graph::order(&graph), &r, "platform_bits")?
        .context("missing wrapper projection")?;
    assert_eq!(surface.allowed, BTreeSet::from(["client".to_owned()]), "{:?}", surface.refused);
    assert_eq!(surface.refused.len(), graph.len() - 2);
    assert_eq!(surface.stage, PARTIAL);
    let declared = &surface.report["bindings"]["declarations"];
    assert_eq!(declared.as_object().unwrap().len(), 6);
    for (name, link, abi) in [("process", "getpid", "C"), ("group", "getpgid", "Rust"), ("pair", "dup2", "Rust")] {
        assert_eq!(declared[name]["inline"]["forwarded_symbol"], link);
        assert_eq!(declared[name]["inline"]["abi"], abi);
        assert!(declared[name]["symbol"].is_null() && declared[link]["symbol"].is_object());
    }
    let generated = fs::read_to_string(root.join(surface.label.trim_start_matches("//")).join("src/lib.rs"))?;
    for bad in [
        generated.replace("crate::dup2(v0, v1)", "crate::dup2(v1, v0)"),
        generated.replace("extern \"C\" fn process", "fn process"),
        generated.replace("crate::getpgid(v0)", "crate::getpgid(v0+1)"),
        generated.replace("crate::getpid()", "crate::getpgid(0)"),
        generated.replace("crate::getpid()", "{let _=crate::getpid();crate::getpid()}"),
        generated.replace("#[inline]", ""),
    ] {
        assert_ne!(bad, generated);
        let file = root.join("modified.rs");
        fs::write(&file, bad)?;
        let lib = root.join("libmodified.rmeta");
        r.binding_metadata("platform_bits", &file, &lib)?;
        let err = r.check_bindings("client", &graph["client"], "platform_bits", &lib, false, View::Rust).unwrap_err();
        ensure!(format!("{err:#}").contains("resolved declarations changed"), "{err:#}");
    }
    Ok(())
}

#[test]
#[ignore = "locked GNU/Linux bindings, rustc-dev, Rattle, Bazel and readelf"]
fn locked_dynamic_signal_bounds() -> Result<()> {
    let system = super::records::locked_libc()?;
    let tmp = tempfile::tempdir()?;
    let client = r#"pub fn run(){println!("{} {}",libc::SIGRTMIN(),libc::SIGRTMAX());}"#;
    let reference = super::records::control(tmp.path(), &system, client)?;
    let rust = std::process::Command::new(reference).output()?;
    ensure!(rust.status.success() && rust.stderr.is_empty(), "failed signal reference");
    let bounds =
        std::str::from_utf8(&rust.stdout)?.split_whitespace().map(str::parse::<i32>).collect::<Result<Vec<_>, _>>()?;
    ensure!(matches!(bounds.as_slice(),[lo,hi] if *lo>0 && lo<hi), "bad signal range");
    let graph = super::records::case(tmp.path(), system, client)?;
    let (root, _) = crate::staging::workspace()?;
    let r = Resolver::new(&graph)?;
    let name = "system_records";
    let p = project(&root, &graph, &crate::graph::order(&graph), &r, "libc")?.context("missing signal projection")?;
    ensure!(p.allowed.contains(name), "{:?}", p.refused);
    let declared = &p.report["bindings"]["declarations"];
    let symbols = [("SIGRTMIN", "__libc_current_sigrtmin"), ("SIGRTMAX", "__libc_current_sigrtmax")];
    for (key, link) in symbols {
        assert_eq!(declared[key]["inline"]["forwarded_symbol"], link);
        assert_eq!(declared[key]["inline"]["abi"], "C");
        assert!(declared[link]["symbol"].is_object());
    }
    let labels = BTreeMap::from([("libc".into(), p.label.clone())]);
    let bindings = BTreeMap::from([("libc".into(), p)]);
    let inputs = crate::emit::Inputs { contracts: None, bindings: &bindings };
    let (label, _) = crate::emit::generate_checked(&root, name, &graph[name], &labels, &r, inputs, &mut vec![])?;
    crate::compare::fixture::linked_client(
        &root,
        &label,
        "fn main(){system_records::run()}",
        &rust.stdout,
        "cc_deps=[],",
        |image| {
            let result = std::process::Command::new("readelf").args(["--dyn-syms", "--wide"]).arg(image).output()?;
            ensure!(result.status.success() && result.stderr.is_empty(), "could not inspect dynamic imports");
            let table = std::str::from_utf8(&result.stdout)?;
            for (_, link) in symbols {
                ensure!(
                    table.lines().any(|row| {
                        let fields = row.split_whitespace().collect::<Vec<_>>();
                        fields.get(6) == Some(&"UND")
                            && fields.get(7).is_some_and(|s| s.split('@').next() == Some(link))
                    }),
                    "missing runtime symbol {link}"
                );
            }
            Ok(())
        },
    )
}
