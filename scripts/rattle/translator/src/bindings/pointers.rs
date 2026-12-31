use super::tests::package;
use super::*;

const API: &str = r#"
pub use records::{Descriptor,Timeout};
pub const BUSY:i32=33;
pub const ABSENT:i32=-1;
pub const AGAIN:i32=36;
mod records {
    #[derive(Clone,Copy)]
    #[repr(C)]
    pub struct Descriptor {pub fd:i32, pub events:i16, pub revents:i16}
    #[derive(Clone,Copy)]
    #[repr(C)]
    pub struct Timeout {pub sec:i64,pub nsec:i64}
}
pub use native::*;
mod native {
    unsafe extern "C" {
        pub fn poll(desc:*mut super::Descriptor,n:u64,millis:i32)->i32;
        pub fn syscall(code:i64,...)->i64;
    }
}
"#;
const WAIT: &str = r#"
use std::sync::atomic::AtomicI32;
static FLAG:AtomicI32=AtomicI32::new(3);
pub fn poll()->i32 {
    unsafe {platform_bits::poll(core::ptr::null_mut(),0,0)}
}
pub fn categorize(code:i32)->i32 {
    match code {
        platform_bits::ABSENT => 1,
        platform_bits::BUSY..=platform_bits::AGAIN => 2,
        _ => 0,
    }
}
pub fn wait()->i64 {
    let timeout=core::ptr::null::<platform_bits::Timeout>();
    unsafe {platform_bits::syscall(202,&FLAG,128i32,2i32,timeout)}
}
pub fn wake()->i64 {
    unsafe {platform_bits::syscall(202,&FLAG,129i32,1i32)}
}
"#;

#[test]
fn promoted_atomic_and_record_arguments() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let mut g = Graph::from([
        ("platform_bits".into(), package(root, "api", API, true)?),
        ("client".into(), package(root, "client", WAIT, false)?),
    ]);
    let owner = root.join("client");
    fs::write(owner.join("guide"), "included from the test input")?;
    fs::write(owner.join("src/lib.rs"), format!("#![doc=include_str!(\"../guide\")]\n{WAIT}"))?;
    g.get_mut("client").unwrap().resource_root = Some(owner);
    let r = Resolver::new(&g)?;
    let input = inventory(&r, &Runtime::load()?, "client", &g["client"], "platform_bits", &Bodies::default())?;
    let request = &input.entries;
    let catalog = Catalog::new([request])?;
    let lib = source(root, &r, "platform_bits", &catalog.items)?;
    let client = variants::Client::new(&catalog, &input);
    assert_eq!(client.aliases.len(), 1);
    assert!(declarations::reborrows(request));
    trial(&r, "client", &g["client"], "platform_bits", &lib, &client)?;
    let rust = fs::read_to_string(root.join("rust/lib.rs"))?;
    let model = fs::read_to_string(root.join("model/lib.rt"))?;
    for code in [&model, &rust] {
        for pat in ["ABSENT: i32 = -1", "BUSY: i32 = 33", "AGAIN: i32 = 36"] {
            assert!(code.contains(pat));
        }
        assert!(code.contains("fn poll(v0: *mut crate::Descriptor, v1: u64, v2: i32)"));
        assert!(code.contains("offset_of!(Descriptor, revents) == 6"));
        assert!(code.contains("offset_of!(Timeout, nsec) == 8"));
        assert!(code.contains("align_of::<::core::sync::atomic::AtomicI32>()"));
    }
    assert!(rust.contains("fn syscall(v0: i64, ...)"));
    assert_eq!(model.matches("v1: &::core::sync::atomic::AtomicI32").count(), 2);
    assert!(model.contains("v4: *const crate::Timeout"));
    assert!(model.contains(r#"#[link_name = "syscall"]"#));
    // The same check must also cover a single variadic shape with
    // no renamed imports, including an ordinary alias for the atomic.
    let solo = WAIT
        .split_once("pub fn wake")
        .unwrap()
        .0
        .replace("use std::sync::atomic::AtomicI32;", "type AtomicI32 = core::sync::atomic::AtomicI32;");
    fs::write(g["client"].src.join("lib.rs"), &solo)?;
    let projected = project(root, &g, &crate::graph::order(&g), &r, "platform_bits")?.context("missing bindings")?;
    assert!(projected.allowed.contains("client"));
    let variants = projected.specializations.as_ref().unwrap();
    assert!(variants.clients["client"].aliases.is_empty());
    let src = root.join("copy");
    crate::emit::copy(&g["client"].src, &src)?;
    let check = crate::resolve::CallCheck {
        resolver: &r,
        name: "client",
        package: &g["client"],
        provider: "platform_bits",
        source: &src,
    };
    let report = projected.specialize(&check, None)?.unwrap();
    assert_eq!(report["sites"], json!([]));
    assert_eq!(report["static_reborrows"]["library"][0]["argument"], "&FLAG");
    assert_eq!(report["static_reborrows"]["library"], report["static_reborrows"]["tests"]);
    assert_eq!(fs::read_to_string(src.join("lib.rs"))?, solo);
    Ok(())
}

#[test]
fn no_substitutions_for_unchecked_pointees() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let mut g = Graph::from([("platform_bits".into(), package(root, "api", API, true)?)]);
    for (id, body) in [
        ("fake", "#[repr(C)]struct AtomicI32(i32); static FLAG:AtomicI32=AtomicI32(0);"),
        ("plain", "static FLAG:i32=0;"),
        ("shared", "static FLAG:std::sync::atomic::AtomicBool=std::sync::atomic::AtomicBool::new(false);"),
    ] {
        let source = format!("{body}\npub fn f()->i64{{unsafe{{platform_bits::syscall(202,&FLAG,128i32,1i32)}}}}");
        g.insert(id.into(), package(root, id, &source, false)?);
    }
    let unchanged = "pub fn bad()->i64{unsafe{platform_bits::syscall(202,&mut std::sync::atomic::AtomicI32::new(3))}}";
    g.insert("exclusive".into(), package(root, "exclusive", unchanged, false)?);
    for (id, operand) in
        [("temporary", "&std::sync::atomic::AtomicI32::new(2)"), ("indirect", "flag"), ("reborrow", "&*flag")]
    {
        let source = format!(
            "pub fn f(flag:&std::sync::atomic::AtomicI32)->i64{{unsafe{{platform_bits::syscall(202,{operand},128i32,1i32)}}}}"
        );
        g.insert(id.into(), package(root, id, &source, false)?);
    }
    let r = Resolver::new(&g)?;
    let runtime = Runtime::load()?;
    for name in ["fake", "plain", "shared", "exclusive", "temporary", "indirect", "reborrow"] {
        let err = inventory(&r, &runtime, name, &g[name], "platform_bits", &Bodies::default()).unwrap_err();
        assert!(format!("{err:#}").contains("more than C declarations"), "{name} {err:#}");
    }
    let good = "record\tdata\tRec\t4\t4\tvalue:i32:0\ncomplete\tapi\n";
    let mut items = Request::new();
    demand(&mut items, &runtime, "api", good, &Bodies::default())?;
    for facts in [
        "function\t\tpoll\t*mut crate::Rec,u64,i32\ti32\ncomplete\tapi\n".to_owned(),
        format!("function\t\tpoll\tcrate::Rec,u64,i32\ti32\n{good}"),
        // Pointer results are valid only for a record in this inventory.
        format!("function\t\tpoll\t*mut crate::Rec,u64,i32\t*mut crate::Other\n{good}"),
        format!("function\t\tpoll\t*mut crate::Rec,u64,i32\tcrate::Rec\n{good}"),
        format!("function\t\tpoll\t*mut *const crate::Unknown,u64,i32\ti32\n{good}"),
        "variadic\t\tsyscall\ti64\t&::core::sync::atomic::AtomicPtr<i32>\ti64\n{good}".to_owned(),
    ] {
        assert!(demand(&mut items.clone(), &runtime, "api", &facts, &Bodies::default()).is_err(), "{facts}");
    }
    Ok(())
}

#[test]
fn private_pointer_constants_must_only_be_called() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let supplier = package(
        root,
        "api",
        r#"
        unsafe extern "C" {pub fn getpid()->i32; pub fn printf(p:*const i8,...)->i32;}
    "#,
        true,
    )?;
    let mut graph = Graph::from([("platform_bits".into(), supplier)]);
    let init = r#"type F=unsafe extern "C" fn()->i32; const TARGET:F=platform_bits::getpid;"#;
    let direct = "pub fn run()->i32{unsafe{TARGET()}}";
    for (name, extra) in [
        ("only_calls", "pub fn more()->i32{unsafe{TARGET()}}"),
        ("also_returned", "pub fn leak()->F{TARGET}"),
        ("copied", "pub fn leak()->i32{let f=TARGET;unsafe{f()}}"),
        ("address_observed", "pub fn which()->usize{TARGET as usize}"),
        ("chained", "const NEXT:F=TARGET; pub fn more()->i32{unsafe{NEXT()}}"),
        ("test_escape", "#[cfg(test)] pub fn test_address()->F{TARGET}"),
    ] {
        graph.insert(name.into(), package(root, name, &format!("{init}\n{direct}\n{extra}"), false)?);
    }
    for (name, body) in [
        ("visible", format!("{}\n{direct}", init.replace("const TARGET", "pub const TARGET"))),
        ("unused", format!("{init}\npub fn run()->i32{{unsafe{{platform_bits::getpid()}}}}")),
        (
            "varargs",
            r#"const C:unsafe extern "C" fn(*const i8,...)->i32=platform_bits::printf;
                      pub fn run()->i32{unsafe{C(c"ok".as_ptr())}}"#
                .into(),
        ),
        ("delayed", format!("{}\n{direct}", init.replace("=platform_bits::getpid;", "={platform_bits::getpid};"))),
    ] {
        graph.insert(name.into(), package(root, name, &body, false)?);
    }
    let r = Resolver::new(&graph)?;
    let p = project(root, &graph, &crate::graph::order(&graph), &r, "platform_bits")?.context("no pointer consumer")?;
    assert_eq!(p.allowed, BTreeSet::from(["only_calls".into()]), "{:?}", p.refused);
    assert_eq!(p.refused.len(), 9);
    assert_eq!(p.indirect, p.allowed);
    let data = &p.report["bindings"]["consumers"]["only_calls"]["private_calls"];
    assert_eq!(data["library"], json!({"TARGET":{"symbol":"getpid","calls":2}}));
    assert_eq!(data["test"], data["library"]);
    for user in ["also_returned", "address_observed", "copied", "chained", "test_escape", "unused"] {
        assert!(p.refused[user].contains("must only call getpid"), "{user}: {}", p.refused[user]);
    }
    Ok(())
}

#[test]
fn private_call_evidence_needs_its_own_function_and_site_count() -> Result<()> {
    let runtime = Runtime::load()?;
    let call = "function\t\tgetpid\t\ti32";
    let usage = "private-call\traw::P\tgetpid\t1";
    let good = format!("{call}\n{usage}\ncomplete\tapi");
    let mut existing = Request::new();
    let facts = demand(&mut existing, &runtime, "api", &good, &Bodies::default())?;
    assert_eq!(facts.private_calls["raw::P"], json!({"symbol":"getpid","calls":1}));
    for bad in [
        good.replace("\t1\n", "\t0\n"),
        good.replace("\t1\n", "\t01\n"),
        good.replace("raw::P", "bad()"),
        good.replace("P\tgetpid", "P\tgetppid"),
        format!("{usage}\ncomplete\tapi"),
        format!("{usage}\n{good}"),
        "variadic\t\tsyscall\ti64\t\ti64\nprivate-call\tP\tsyscall\t1\ncomplete\tapi".to_owned(),
    ] {
        assert!(demand(&mut existing.clone(), &runtime, "api", &bad, &Bodies::default()).is_err(), "{bad}");
    }
    Ok(())
}
