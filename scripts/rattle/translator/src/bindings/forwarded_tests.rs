//! Exercise actual C termination in an isolated child only.
use super::tests::package;
use super::*;
use std::process::Command;

#[test]
#[ignore = "Rust, native Rattle and Bazel on x86-64 Linux"]
fn preserve_a_nonreturning_c_call_in_a_subprocess() -> Result<()> {
    let system = records::locked_libc()?;
    let client = r#"
        fn leave(status:i32)->!{
            // SAFETY: this entire process is a disposable test child.
            unsafe{libc::_exit(status)}
        }
        pub fn run(){leave(42)}
    "#;
    let tmp = tempfile::tempdir()?;
    let rust = records::control(tmp.path(), &system, client)?;
    let graph = records::case(tmp.path(), system, client)?;
    let (root, _tools) = crate::staging::workspace()?;
    let r = Resolver::new(&graph)?;
    let p = project(&root, &graph, &crate::graph::order(&graph), &r, "libc")?.context("missing exit binding")?;
    let name = "system_records";
    assert!(p.allowed.contains(name), "{:?}", p.refused);
    assert!(
        p.report["bindings"]["declarations"]["_exit"]["item"].as_str().unwrap().contains("fn _exit(v0: i32) -> !;")
    );
    let mut labels = BTreeMap::from([("libc".into(), p.label.clone())]);
    let bindings = BTreeMap::from([("libc".into(), p)]);
    let inputs = crate::emit::Inputs { contracts: None, bindings: &bindings };
    let (label, changes) = crate::emit::generate_checked(&root, name, &graph[name], &labels, &r, inputs, &mut vec![])?;
    let (_stage, image) = records::build(&root, &label)?;
    for _ in 0..2 {
        for program in [&rust, &image] {
            let result = Command::new(program).output()?;
            ensure!(
                result.status.code() == Some(42) && result.stdout.is_empty() && result.stderr.is_empty(),
                "wrong child outcome {program:?} {result:?}"
            );
        }
    }
    labels.insert(name.into(), label);
    bindings["libc"].verify(&root, &graph, &labels, &BTreeMap::from([(name.into(), changes)]), &r, "libc")?;
    Ok(())
}

#[test]
fn nonreturning_functions_keep_their_checked_calling_convention() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let api = package(root, "api", r#"unsafe extern "C"{pub fn _exit(v:i32)->!;pub fn syscall(n:i64,...)->!;}"#, true)?;
    let mut graph = Graph::from([("platform_bits".to_owned(), api)]);
    for (name, body) in [
        ("stop", "pub fn f()->!{unsafe{platform_bits::_exit(42)}}"),
        ("expanded", "pub fn f()->!{unsafe{platform_bits::syscall(1,2u32)}}"),
        ("stored", "pub fn f()->unsafe extern \"C\" fn(i32)->!{platform_bits::_exit}"),
    ] {
        graph.insert(name.into(), package(root, name, body, false)?);
    }
    let r = Resolver::new(&graph)?;
    let projection =
        project(root, &graph, &crate::graph::order(&graph), &r, "platform_bits")?.context("no termination binding")?;
    assert_eq!(projection.allowed, BTreeSet::from(["stop".to_owned()]), "{:?}", projection.refused);
    let mut req = Request::new();
    assert!(
        demand(
            &mut req,
            &Runtime::load()?,
            "api",
            "variadic\t\tsyscall\ti64\ti32\t!\ncomplete\tapi",
            &Bodies::default()
        )
        .is_err()
    );
    Ok(())
}
