//! A private marker can identify a C pointee but supplies no C storage.
use super::tests::package;
use super::*;
use std::process::Command;

const MARKER: &str = r#"
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Stream {
    tag: (),
    pinned: core::marker::PhantomData<(*mut u8, core::marker::PhantomPinned)>,
}
unsafe extern "C" { pub fn fflush(stream: *mut Stream) -> i32; }
"#;

fn inspect(text: &str) -> Result<String> {
    let dir = tempfile::tempdir()?;
    let provider = package(dir.path(), "platform_bits", text, true)?;
    let client = package(
        dir.path(),
        "other",
        "pub fn all()->i32 {unsafe{platform_bits::fflush(core::ptr::null_mut())}}",
        false,
    )?;
    let graph = Graph::from([("platform_bits".into(), provider), ("other".into(), client)]);
    Resolver::new(&graph)?.binding_uses("other", &graph["other"], "platform_bits", false)
}

#[test]
fn only_private_pinning_witnesses_from_core() -> Result<()> {
    let facts = inspect(MARKER)?;
    assert!(facts.contains("function\t\tfflush\t*mut crate::Stream\ti32"), "{facts}");
    assert!(facts.contains("\topaque\n"), "{facts}");
    for wrong in [
        MARKER.replace("tag: ()", "pub tag: ()"),
        MARKER.replace("pinned:", "pub pinned:"),
        MARKER.replace("*mut u8", "*const u8"),
        MARKER.replace("tag: ()", "tag: [u8; 0]"),
        MARKER.replace("repr(C)", "repr(C, packed)"),
        MARKER.replace("core::marker::PhantomPinned", "PhantomPinned")
            + "\n#[derive(Copy, Clone, Debug)] pub struct PhantomPinned;\n",
        MARKER.replace("core::marker::PhantomData", "PhantomData")
            + "\n#[derive(Copy, Clone, Debug)] struct PhantomData<T>(core::marker::PhantomData<T>);\n",
        MARKER.to_owned() + "unsafe impl Send for Stream {}",
        MARKER.to_owned() + "unsafe impl Sync for Stream {}",
        MARKER.to_owned() + "impl Unpin for Stream {}",
    ] {
        let log = inspect(&wrong)?;
        assert!(log.contains("unsupported\t") && !log.contains("\topaque\n"), "{wrong}: {log}");
    }
    Ok(())
}

#[test]
fn checked_marker_supplies_no_argument_storage() -> Result<()> {
    let runtime = Runtime::load()?;
    let check = |facts: &str| {
        let mut items = Request::new();
        demand(&mut items, &runtime, "platform_bits", facts, &Bodies::default())?;
        render(&Catalog::new([&items])?.items, View::Rust)
    };
    let raw = inspect(MARKER)?;
    let generated = check(&raw)?;
    assert!(generated.contains("pub fn fflush(v0: *mut crate::Stream) -> i32;"));
    assert!(generated.contains("pinned: ::core::marker::PhantomData<(*mut u8, ::core::marker::PhantomPinned)>"));
    let head = "function\t\tfflush\t*mut crate::Stream\ti32";
    for invalid in [
        raw.replace("\topaque\n", "\n"),
        raw.replace("\t0\t1\tprivate", "\t1\t1\tprivate"),
        raw.replace("\t0\t1\tprivate", "\t0\t2\tprivate"),
        raw.replace("tag:():0", "tag:():1"),
        raw.replace("private pinned:", "pinned:"),
        raw.replace("PhantomPinned", "Other"),
        raw.replace(head, "function\t\tfflush\tcrate::Stream\ti32"),
        raw.replace(head, "variadic\t\tprintf\t*const i8\t&mut crate::Stream\ti32"),
        format!("record\t\tContainer\t4\t4\tbase:crate::Stream:0,n:u32:0\n{raw}"),
    ] {
        assert_ne!(raw, invalid);
        assert!(check(&invalid).is_err(), "accepted {invalid}");
    }
    Ok(())
}

#[test]
#[ignore = "locked Linux libc graph and Rattle with Bazel"]
fn flush_one_and_all_streams() -> Result<()> {
    const CLIENT: &str = include_str!("../../fixtures/reach/opaque_streams.rs");
    let headers = Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/reach/opaque_streams.c");
    ensure!(
        Command::new("cc")
            .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-fsyntax-only"])
            .arg(headers)
            .status()?
            .success(),
        "incompatible stream ABI"
    );
    let system = records::locked_libc()?;
    let tmp = tempfile::tempdir()?;
    let rust = records::control(tmp.path(), &system, CLIENT)?;
    let graph = records::case(tmp.path(), system, CLIENT)?;
    let (root, tools) = crate::staging::workspace()?;
    let r = Resolver::new(&graph)?;
    let p = project(&root, &graph, &crate::graph::order(&graph), &r, "libc")?.context("missing stream declarations")?;
    let name = "system_records";
    assert!(p.allowed.contains(name), "{:?}", p.refused);
    let declarations = &p.report["bindings"]["declarations"];
    let marker = &declarations["FILE"]["layout"];
    assert_eq!(marker["opaque_pointee"], true);
    assert_eq!(marker["rust_marker"], json!({"size":0,"alignment":1}));
    assert!(marker.get("size").is_none() && marker.get("alignment").is_none());
    assert_eq!(marker["private_fields"], json!(["_data", "_marker"]));
    assert_eq!(declarations["fflush"]["item"], "unsafe extern \"C\" { pub fn fflush(v0: *mut crate::FILE) -> i32; }");
    assert_eq!(declarations["tmpfile"]["item"], "unsafe extern \"C\" { pub fn tmpfile() -> *mut crate::FILE; }");
    let labels = BTreeMap::from([("libc".into(), p.label.clone())]);
    let bindings = BTreeMap::from([("libc".into(), p)]);
    let inputs = crate::emit::Inputs { contracts: None, bindings: &bindings };
    let (label, _) = crate::emit::generate_checked(&root, name, &graph[name], &labels, &r, inputs, &mut vec![])?;
    let (_stage, image) = records::build(&root, &label)?;
    for _ in 0..2 {
        for program in [&rust, &image] {
            let output = Command::new(program).output()?;
            ensure!(
                output.status.success() && output.stdout.is_empty() && output.stderr.is_empty(),
                "stream check failed in {program:?}: {output:?}"
            );
        }
    }
    let mut generated = labels.clone();
    generated.insert(name.into(), label);
    bindings["libc"].verify(&root, &graph, &generated, &BTreeMap::new(), &r, "libc")?;

    let cases = [
        ("pub fn read(x: &libc::FILE) { let _ = x._data; }", "private", "has no visible field `_data`"),
        ("pub fn check() { fn need<T: Send>() {} need::<libc::FILE>() }", "Send", "doesn't implement `Send`"),
        ("pub fn check() { fn need<T: Sync>() {} need::<libc::FILE>() }", "Sync", "doesn't implement `Sync`"),
        ("pub fn check() { fn need<T: Unpin>() {} need::<libc::FILE>() }", "Unpin", "doesn't implement `Unpin`"),
    ];
    for (body, reason, _) in cases {
        fs::write(tmp.path().join("invalid.rs"), body)?;
        let output = Command::new("rustc")
            .current_dir(tmp.path())
            .args([
                "--target",
                crate::graph::TARGET,
                "--edition=2024",
                "--crate-type=lib",
                "--emit=metadata",
                "--extern",
                "libc=liblibc.rlib",
                "invalid.rs",
            ])
            .output()?;
        let message = String::from_utf8(output.stderr)?;
        let code = if reason == "private" { "E0616" } else { "E0277" };
        assert!(!output.status.success() && message.contains(code) && message.contains(reason), "{message}");
    }
    records::reject_clients(&root, &tools, &graph, &labels, &cases.map(|(body, _, reason)| (body, reason)))
}
