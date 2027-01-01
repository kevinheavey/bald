use super::*;
use crate::{emit, graph::Graph};

const PROVIDER: &str = r#"mod hidden {
    #[repr(C)]
    #[derive(Clone, Copy)]
    pub struct Mask {
        pub words: [u64; 16],
    }
    #[repr(transparent)]
    pub struct Process(i32);
    impl Process {
        pub fn new(value:i32) -> Self { Self(value) }
    }
    unsafe extern "C" {
        fn sched_setaffinity(pid:i32, len:usize, set:*const Mask) -> i32;
        fn __errno_location() -> *mut i32;
    }
    pub fn apply(pid:Process, mask:&Mask) -> i32 {
        let rc=unsafe{sched_setaffinity(pid.0, std::mem::size_of::<Mask>(), mask)};
        if rc == -1 {
            let _=unsafe{__errno_location()};
        }
        rc
    }
}
pub use hidden::{Mask, Process, apply};"#;
const CALLER: &str = r#"use std::{os::unix::process::CommandExt as _,process::Command};

pub fn invoke(cpu:usize)->std::io::Result<()> {
    use selection::{apply as install,Mask};
    let mut selected=Mask{words:[0;16]};
    if cpu<1024 {
        selected.words[cpu/64] |= 1u64<<(cpu%64);
    }
    let mut launch=Command::new("/bin/sh");
    launch.args(["-c","grep '^Cpus_allowed_list:' /proc/self/status"]);
    unsafe {
        launch.pre_exec(move || {
            let _ = install(selection::Process::new(0), &selected);
            Ok(())
        });
    }
    for _ in 0..2 {
        let status=launch.status()?;
        assert!(status.success());
    }
    Ok(())
}"#;

fn inputs(root: &Path, provider: &str, caller: &str) -> Result<Graph> {
    let p = tests::package(&root.join("provider"), provider)?;
    let mut c = tests::package(&root.join("consumer"), caller)?;
    c.deps.insert("selection".to_owned());
    Ok(Graph::from([("selection".into(), p), ("launch".into(), c)]))
}

fn generate(root: &Path, g: &Graph, r: &Resolver<'_>) -> Result<(String, Vec<Value>)> {
    let (provider, _) = emit::generate(root, "selection", &g["selection"], &BTreeMap::new(), r)?;
    emit::generate(root, "launch", &g["launch"], &BTreeMap::from([("selection".into(), provider)]), r)
}

#[test]
fn compiler_checks_mask_and_native_instructions() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = inputs(tmp.path(), PROVIDER, CALLER)?;
    let r = Resolver::new(&g)?;
    let (label, edits) = generate(tmp.path(), &g, &r)?;
    let code = fs::read_to_string(tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(code.contains("::rt_command::pre_exec_affinity!(launch, selected, move || {"), "{code}");
    assert!(code.contains("let _ = install(selection::Process::new(0), &selected);"));
    let change = edits.iter().find(|e| e["rule"] == "process command builder").context("missing process adapter")?;
    let checks = change["native_hook_comparisons"].as_array().unwrap();
    assert_eq!(checks.len(), 1);
    let check = &checks[0];
    assert_eq!(check["operation"]["function"], "::apply");
    assert_eq!(check["operation"]["record"], "::Mask");
    assert_eq!(check["operation"]["initializer"], "::Process::new");
    assert!(check["text_bytes"].as_u64().unwrap() > 0);
    assert_eq!(check["text_sha256"].as_str().unwrap().len(), 64);
    let symbols = check["relocations"].as_object().unwrap().values().filter_map(Value::as_str).collect::<BTreeSet<_>>();
    assert_eq!(symbols, BTreeSet::from(["__errno_location", "sched_setaffinity"]));
    assert_eq!(fs::read_to_string(g["launch"].src.join("lib.rs"))?, CALLER);
    Ok(())
}

#[test]
fn similar_callbacks_must_not_change_the_native_calls() -> Result<()> {
    for provider in [
        PROVIDER.replace("pid.0,", "pid.0.wrapping_add(1),"),
        PROVIDER.replace("if rc == -1", "if rc == 0"),
        PROVIDER.replace("let _=unsafe{__errno_location()};", ""),
        PROVIDER.replace("sched_setaffinity(", "sched_getaffinity("),
    ] {
        let tmp = tempfile::tempdir()?;
        let g = inputs(tmp.path(), &provider, CALLER)?;
        let r = Resolver::new(&g)?;
        let p = &g["launch"];
        let facts = r.discover("launch", p, &p.src)?;
        assert!(facts.contains("command_hook\t"), "{facts}");
        let err = apply(tmp.path(), &p.src, "launch", p, &BTreeMap::new(), &r).unwrap_err();
        let msg = format!("{err:#}");
        assert!(
            msg.contains("native process hook differs") || msg.contains("unexpected calls from native process hook"),
            "{msg}"
        );
        assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, CALLER);
    }
    Ok(())
}

#[test]
fn refuse_other_capture_and_callback_shapes() -> Result<()> {
    for (provider, caller) in [
        (PROVIDER.replace("#[repr(C)]", ""), CALLER.into()),
        (PROVIDER.replace("[u64; 16]", "[u64; 17]"), CALLER.replace("[0;16]", "[0;17]")),
        (PROVIDER.into(), CALLER.replace("new(0)", "new(1)")),
        (PROVIDER.into(), CALLER.replace("let _ = install", "let _=std::process::id();let _ = install")),
        (PROVIDER.into(), CALLER.replace("Ok(())\n        });", "Err(std::io::Error::other(\"no\"))\n        });")),
        (
            PROVIDER.into(),
            CALLER
                .replace("let _ = install", "let _=selected.words[0];let _ = install")
                .replace("&selected);", "&selected.clone());"),
        ),
    ] {
        let tmp = tempfile::tempdir()?;
        let g = inputs(tmp.path(), &provider, &caller)?;
        let p = &g["launch"];
        let facts = Resolver::new(&g)?.discover("launch", p, &p.src)?;
        assert!(facts.contains("command_refuse\t") && !facts.contains("command_hook\t"), "{caller}\n{facts}");
    }
    Ok(())
}

#[test]
#[ignore = "checks inherited and requested CPU lists across fork and exec on Linux"]
fn child_observes_the_original_affinity_policy() -> Result<()> {
    run_client(PROVIDER, CALLER)
}

#[test]
#[ignore = "runs the hook on a borrowed command with a direct raw PID"]
fn borrowed_command_keeps_the_installed_hook() -> Result<()> {
    let provider = PROVIDER.replace("pid:Process", "pid:i32").replace("pid.0,", "pid,");
    let (before, tail) = CALLER.split_once("    unsafe {").unwrap();
    let (body, after) = tail.split_once("    for _ in 0..2").unwrap();
    let caller = format!(
        "{before}    set(&mut launch, selected);\n    for _ in 0..2{after}\n\nfn set(launch: &mut Command, selected: selection::Mask) {{\n    use selection::apply as install;\n    unsafe {{{body}}}"
    ).replace("selection::Process::new(0)", "0").replace("use selection::{apply as install,Mask};", "use selection::Mask;");
    run_client(&provider, &caller)
}

fn run_client(provider: &str, caller: &str) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = inputs(tmp.path(), provider, caller)?;
    let r = Resolver::new(&g)?;
    let (root, _) = crate::staging::workspace()?;
    let (label, _) = generate(&root, &g, &r)?;
    let process = fs::read_to_string("/proc/self/status")?;
    let original = process.lines().find_map(|s| s.strip_prefix("Cpus_allowed_list:\t")).context("no affinity")?;
    let cpu = original.split([',', '-']).next().unwrap().parse::<usize>()?;
    ensure!(cpu < 1024, "CPU is outside the host mask");
    let client = format!("fn main(){{ launch::invoke({cpu}).unwrap(); launch::invoke(1024).unwrap(); }}");
    let expected = [cpu.to_string(), original.to_owned()]
        .iter()
        .map(|list| format!("Cpus_allowed_list:\t{list}\n").repeat(2))
        .collect::<String>();
    crate::compare::fixture::rust_graph_client(&g, &r, "launch", &client, expected.as_bytes())?;
    crate::compare::fixture::native_c_client(&root, &label, &client, expected.as_bytes())
}
