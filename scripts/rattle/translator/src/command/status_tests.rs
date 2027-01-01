use super::*;
use crate::{emit, graph::Graph};
const ADAPTER: &str = r#"pub trait Context<T> { fn context(self, label:u32)->Result<T,String>; }
impl<T,E:std::fmt::Display> Context<T> for Result<T,E> {
    #[inline] fn context(self, label:u32)->Result<T,String>{self.map_err(|e|annotate(label,e))}
}
fn annotate(label:u32,e:impl std::fmt::Display)->String{format!("{label}: {e}")}
"#;
const CALLER: &str = r#"use std::process::{Command,Stdio};
use demo_context::Context as _;
mod view {
    use std::process::ExitStatus;
pub(crate) fn classify(arg:u32,s:ExitStatus)->String {
    if s.success() {String::from("yes")}
    else if s.code()==Some(101){"special".into()}
    else {format!("unexpected outcome {arg} ({s})")}
}
}
pub fn interpret(program: &std::path::Path, args:&[&std::ffi::OsStr])->Result<String,String>{
    let mut command=Command::new(program);
    let s=command.args(args).stdin(Stdio::null()).status().context(42)?;
    Ok(view::classify(7,s))
}
pub fn direct(program:&str)->std::io::Result<String>{
    let s=Command::new(program).status()?;
    Ok(view::classify(9,s))
}
pub fn mapped(program:&str)->Result<String,u32>{
    let s=Command::new(program).status().map_err(|_|77_u32)?;
    Ok(view::classify(3,s))
}"#;
const CLIENT: &str = r#"use std::ffi::OsStr;
use std::path::Path;
fn main() {
    for command in ["exit 0","exit 101","exit 29","kill -TERM $$"] {
        let args = [OsStr::new("-c"), OsStr::new(command)];
        let message = caller::interpret(Path::new("/bin/sh"),&args).unwrap();
        println!("{}",message);
    }
    println!("{}",caller::direct("/bin/false").unwrap());
    assert!(matches!(caller::mapped("bad\0command"), Err(77)));
    println!("{}",caller::mapped("/bin/true").unwrap());
}
"#;
const EXPECTED:&[u8] = b"yes\nspecial\nunexpected outcome 7 (exit status: 29)\nunexpected outcome 7 (signal: 15 (SIGTERM))\nunexpected outcome 9 (exit status: 1)\nyes\n";

fn inputs(root: &Path, library: &str, caller: &str) -> Result<Graph> {
    let mut graph = Graph::new();
    for (name, source, dep) in [("demo_context", library, None), ("caller", caller, Some("demo_context"))] {
        let src = root.join(name);
        fs::create_dir_all(&src)?;
        fs::write(src.join("lib.rs"), source)?;
        graph.insert(
            name.into(),
            Package {
                src,
                edition: "2024".into(),
                deps: dep.into_iter().map(str::to_owned).collect(),
                profile: json!({"debug_assertions":false,"overflow_checks":false}),
                ..Default::default()
            },
        );
    }
    Ok(graph)
}

fn generate(root: &Path, graph: &Graph, r: &Resolver<'_>) -> Result<String> {
    let mut labels = BTreeMap::new();
    for key in crate::graph::order(graph) {
        let (label, _) = emit::generate(root, &key, &graph[&key], &labels, r)?;
        labels.insert(key, label);
    }
    Ok(labels["caller"].clone())
}

const WORDS: &str = r#"use std::{process::ExitStatus as Value, os::unix::process::ExitStatusExt as _};
pub fn observe(word:i32) -> (i32,bool,i32,i32,bool,i32,bool) {
    let status = Value::from_raw(word);
    (status.into_raw(), status.success(), status.code().unwrap_or(-1), status.signal().unwrap_or(-1),
        status.core_dumped(), status.stopped_signal().unwrap_or(-1), status.continued())
}"#;

#[test]
fn raw_wait_status_uses_the_resolved_unix_trait() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let graph = inputs(tmp.path(), ADAPTER, WORDS)?;
    let label = generate(tmp.path(), &graph, &Resolver::new(&graph)?)?;
    let dir = tmp.path().join(label.trim_start_matches("//"));
    let code = fs::read_to_string(dir.join("src/lib.rs"))?;
    assert!(code.contains("use ::rt_command::{ExitStatus as Value, ExitStatusExt as _};"), "{code}");
    let log: Value = serde_json::from_slice(&fs::read(dir.join(MANIFEST))?)?;
    let sites = log["sites"].as_array().unwrap();
    assert!(sites.iter().any(|s| s["method"] == "from_raw" && s["arguments"] == "i32"));
    for k in ["into_raw", "success", "code", "signal", "core_dumped", "stopped_signal", "continued"] {
        assert_eq!(sites.iter().filter(|s| s["wait"] == k).count(), 1, "{k}: {log}");
    }
    Ok(())
}

#[test]
fn raw_wait_status_rejects_lookalikes_and_layout_queries() -> Result<()> {
    let mock = r#"
trait Same {
    fn from_raw(word:i32) -> Self;
}
impl Same for Value {
    fn from_raw(word:i32) -> Self { panic!("mock") }
}
"#;
    for source in [
        WORDS.replace("status.success()", "std::mem::size_of_val(&status) == 4"),
        WORDS.replace("status.success()", "(|| status.success())()"),
        WORDS.replace("let status = Value::from_raw(word);", "let status = make(word);")
            + "\nfn make(word:i32)->Value{Value::from_raw(word)}",
        format!(
            "use std::process::ExitStatus as Value;{mock}\npub fn fake() -> bool {{let s=Value::from_raw(0);s.success()}}"
        ),
        WORDS.replace("ExitStatusExt as _", "ExitStatusExt") + "\nfn f<T:ExitStatusExt>(_: T) {}",
    ] {
        let tmp = tempfile::tempdir()?;
        let graph = inputs(tmp.path(), ADAPTER, &source)?;
        let err = generate(tmp.path(), &graph, &Resolver::new(&graph)?).unwrap_err();
        assert!(format!("{err:#}").contains("unsupported std::process::Command"), "{err:#}");
    }
    Ok(())
}

#[test]
#[ignore = "compares the complete 16-bit Unix wait space and high bits with Rust"]
fn compare_wait_words_and_all_unix_queries() -> Result<()> {
    use std::{io::Write, os::unix::process::ExitStatusExt, process::ExitStatus};
    let client = r#"fn show(raw:i32) {
    let (word,ok,code,signal,core,stop,continued) = caller::observe(raw);
    println!("{word} {ok} {code} {signal} {core} {stop} {continued}");
}
fn main() {
    for word in 0..65536 { show(word); }
    for word in [-1, i32::MIN, i32::MAX, 0x12340000, 0x1234ffff] { show(word); }
}
"#;
    let mut expected = Vec::new();
    for word in (0..65536).chain([-1, i32::MIN, i32::MAX, 0x12340000, 0x1234ffff]) {
        let status = ExitStatus::from_raw(word);
        writeln!(
            &mut expected,
            "{} {} {} {} {} {} {}",
            status.into_raw(),
            status.success(),
            status.code().unwrap_or(-1),
            status.signal().unwrap_or(-1),
            status.core_dumped(),
            status.stopped_signal().unwrap_or(-1),
            status.continued()
        )?;
    }
    let tmp = tempfile::tempdir()?;
    let graph = inputs(tmp.path(), ADAPTER, WORDS)?;
    let r = Resolver::new(&graph)?;
    let (root, _) = crate::staging::workspace()?;
    let label = generate(&root, &graph, &r)?;
    crate::compare::fixture::rust_graph_client(&graph, &r, "caller", client, &expected)?;
    crate::compare::fixture::native_c_client(&root, &label, client, &expected)
}

const MATCH: &str = r#"
pub trait Context<X>{
    fn context(self, tag:u32)->Result<X,String>;
}
trait Annotate {
    fn tagged(self,tag:u32)->String;
}
impl<E:std::fmt::Display> Annotate for E {
    fn tagged(self,tag:u32)->String {format!("{tag}: {self}")}
}
impl<X,E:std::fmt::Display> Context<X> for Result<X,E> {
    fn context(self, tag:u32)->Result<X,String>{
        match self {
            Ok(value) => Ok(value),
            Err(reason) => Err(reason.tagged(tag)),
        }
    }
}
"#;

#[test]
fn verify_both_branches_of_a_result_adapter() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = inputs(tmp.path(), MATCH, CALLER)?;
    generate(tmp.path(), &g, &Resolver::new(&g)?)?;
    for edit in [
        MATCH.replace("Ok(value),", "Ok(std::convert::identity(value)),"),
        MATCH.replace("Ok(value),", "Err(String::new()),"),
        MATCH.replace("Err(reason.tagged(tag)),", "Err(reason.tagged(tag+1)),"),
        MATCH.replace("match self {", "match self.map(|v|v) {"),
        MATCH.replace("Ok(value) =>", "Ok(value) if tag>0 => Ok(value), Ok(value) =>"),
    ] {
        let tmp = tempfile::tempdir()?;
        let g = inputs(tmp.path(), &edit, CALLER)?;
        let error = generate(tmp.path(), &g, &Resolver::new(&g)?).unwrap_err();
        ensure!(format!("{error:#}").contains("unchecked exit status adapter"), "{error:#}");
    }
    Ok(())
}

#[test]
fn reproduce_native_provider_and_bind_the_checked_method_to_its_file() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let package = "demo_context";
    let full = [
        include_str!("../../fixtures/reach/raw_views/lib.rs"),
        include_str!("../../fixtures/reach/callbacks.rs"),
        include_str!("../../fixtures/reach/dyn_deref.rs"),
        "mod adapter; pub use adapter::Context;",
    ]
    .join("\n");
    let g = inputs(root, &full, CALLER)?;
    let src = &g[package].src;
    fs::write(src.join("handles.rs"), include_str!("../../fixtures/reach/raw_views/handles.rs"))?;
    fs::write(src.join("adapter.rs"), MATCH)?;
    let r = Resolver::new(&g)?;
    let (label, changes) = emit::generate(root, package, &g[package], &BTreeMap::new(), &r)?;
    let dir = root.join(label.trim_start_matches("//"));
    ensure!(changes.iter().any(|e| e["rule"] == "checked Result adapters"));
    ensure!(dir.join("src/__rattle_callback.rt").is_file());
    let mut labels = BTreeMap::from([(package.into(), label)]);
    let n = provider::validate(root, package, &labels, &Resolver::new(&g)?)?;
    ensure!(n.len() == 1);
    emit::generate(root, "caller", &g["caller"], &labels, &r)?;
    // A self-consistently re-hashed package must still reproduce the
    // compiler-checked original. Even an unrelated changed module fails.
    for relative in ["src/adapter.rs", "src/__rattle_callback.rt", "command-results.json"] {
        let copy = tempfile::tempdir_in(root)?;
        let changed = copy.path().join("unit");
        fs::create_dir(&changed)?;
        for item in fs::read_dir(&dir)? {
            let item = item?;
            let dst = changed.join(item.file_name());
            if item.file_type()?.is_dir() {
                emit::copy(&item.path(), &dst)?;
            } else {
                fs::copy(item.path(), &dst)?;
            }
        }
        let file = changed.join(relative);
        if relative.ends_with(".json") {
            fs::remove_file(file)?;
        } else {
            let mut text = fs::read_to_string(&file)?;
            if relative.ends_with(".rs") {
                text = text.replace("Ok(value),", "Err(String::new()),");
            } else {
                text.push_str("\n// changed\n");
            }
            fs::write(&file, text)?;
        }
        let new = format!("//bald_translated/{}/{package}", emit::hash(&changed)?);
        let dst = root.join(new.trim_start_matches("//"));
        fs::create_dir_all(dst.parent().unwrap())?;
        fs::rename(changed, &dst)?;
        labels.insert(package.into(), new);
        let e = provider::validate(root, package, &labels, &Resolver::new(&g)?).unwrap_err();
        ensure!(format!("{e:#}").contains("adapter replay changed"), "{e:#}");
    }
    Ok(())
}

#[test]
#[ignore = "compares successful and failed process creation through a matched adapter on Linux"]
fn compare_matched_success_and_failure() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let graph = inputs(tmp.path(), MATCH, CALLER)?;
    let r = Resolver::new(&graph)?;
    let (root, _) = crate::staging::workspace()?;
    let label = generate(&root, &graph, &r)?;
    let client = CLIENT.replace(
        "fn main() {",
        r#"fn main() {
        let error = caller::interpret(Path::new("/dev/null/no-command"), &[]).unwrap_err();
        assert!(error.starts_with("42: "), "wrong annotation");
    "#,
    );
    crate::compare::fixture::rust_graph_client(&graph, &r, "caller", &client, EXPECTED)?;
    crate::compare::fixture::native_c_client(&root, &label, &client, EXPECTED)
}

#[test]
fn track_status_results_and_local_handoffs() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let graph = inputs(temp.path(), ADAPTER, CALLER)?;
    let r = Resolver::new(&graph)?;
    let label = generate(temp.path(), &graph, &r)?;
    let dir = temp.path().join(label.trim_start_matches("//"));
    let code = fs::read_to_string(dir.join("src/lib.rs"))?;
    assert_eq!(code, CALLER.replace("use std::process", "use ::rt_command"));
    let log: Value = serde_json::from_slice(&fs::read(dir.join(MANIFEST))?)?;
    let sites = log["sites"].as_array().unwrap();
    for k in ["success", "code", "display"] {
        assert_eq!(sites.iter().filter(|x| x["wait"] == k).count(), 1, "{log}");
    }
    for k in ["try", "try_map_err", "try_adapter"] {
        assert!(sites.iter().any(|x| x["method"] == "status" && x["arguments"] == k), "{log}");
    }
    assert_eq!(sites.iter().filter(|x| x["wait"] == "pass").count(), 3);
    assert!(sites.iter().any(|x| x["mapper"] == "context" && x["unit"] == "demo_context"));
    assert_eq!(fs::read_to_string(graph["caller"].src.join("lib.rs"))?, CALLER);
    Ok(())
}

#[test]
fn refuse_status_paths_that_expose_layout_or_unchecked_calls() -> Result<()> {
    for (adapter, source, reason) in [
        (ADAPTER.replace("self.map_err", "self.map(|v|v).map_err"), CALLER.into(), "unchecked exit status adapter"),
        (
            ADAPTER.into(),
            CALLER.replace("pub(crate) fn classify", "pub fn classify"),
            "unsupported exit status parameter",
        ),
        (ADAPTER.into(), CALLER.replace("({s})", "({s:?})"), "unsupported exit status formatting"),
        (ADAPTER.into(), CALLER.replace("if s.success()", "if std::mem::size_of_val(&s)==4"), "exit status escapes"),
        (ADAPTER.into(), CALLER.replace("if s.success()", "if (||s.success())()"), "exit status escapes"),
        (
            ADAPTER.into(),
            CALLER.replace("Ok(view::classify(7,s))", "let f=view::classify; Ok(f(7,s))"),
            "helper must receive",
        ),
    ] {
        let tmp = tempfile::tempdir()?;
        let graph = inputs(tmp.path(), &adapter, &source)?;
        let r = Resolver::new(&graph)?;
        let err = generate(tmp.path(), &graph, &r).unwrap_err();
        assert!(format!("{err:#}").contains(reason), "{reason} {err:#}");
    }
    Ok(())
}

#[test]
fn repeated_status_reads_and_transfers_use_the_copyable_word() -> Result<()> {
    for replacement in [
        "let _=view::classify(8,s); Ok(view::classify(7,s))",
        r#"for _ in 0..2 { let _=view::classify(7,s); } Ok(String::new())"#,
        r#"match (true,true) { (true,_) | (_,true) if view::classify(7,s).is_empty()=>(), _=>() } Ok(String::new())"#,
        "let _ = view::classify(8,s); if s.success() { return Ok(String::from(\"yes\")); } Ok(view::classify(7,s))",
    ] {
        let source = CALLER.replace("Ok(view::classify(7,s))", replacement);
        let tmp = tempfile::tempdir()?;
        let graph = inputs(tmp.path(), ADAPTER, &source)?;
        generate(tmp.path(), &graph, &Resolver::new(&graph)?)?;
    }
    Ok(())
}

#[test]
fn a_new_status_each_iteration_can_be_transferred_once() -> Result<()> {
    let source = CALLER
        .replace("let s=command.args(args)", "for _ in 0..2 { let s=command.args(args)")
        .replace("Ok(view::classify(7,s))", "let _ = view::classify(7,s); } Ok(String::new())");
    let tmp = tempfile::tempdir()?;
    let graph = inputs(tmp.path(), ADAPTER, &source)?;
    let r = Resolver::new(&graph)?;
    generate(tmp.path(), &graph, &r)?;
    Ok(())
}

#[test]
#[ignore = "runs local commands through Rust and a native Rattle client on Linux"]
fn compare_codes_and_signal_termination() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let graph = inputs(tmp.path(), ADAPTER, CALLER)?;
    let r = Resolver::new(&graph)?;
    let (root, _) = crate::staging::workspace()?;
    let label = generate(&root, &graph, &r)?;
    crate::compare::fixture::rust_graph_client(&graph, &r, "caller", CLIENT, EXPECTED)?;
    crate::compare::fixture::native_c_client(&root, &label, CLIENT, EXPECTED)
}

#[test]
fn recheck_adapter_with_target_error_witness() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let code = format!(
        "{ADAPTER}\npub fn has<T:std::error::Error+'static>(e:&(dyn std::error::Error+'static))->bool{{e.is::<T>()}}\n"
    );
    let g = inputs(root, &code, CALLER)?;
    let r = Resolver::new(&g)?;
    let name = "demo_context";
    let (label, _) = emit::generate(root, name, &g[name], &BTreeMap::new(), &r)?;
    let dir = root.join(label.trim_start_matches("//"));
    let src = dir.join("src");
    let path = src.join("lib.rs");
    let original = fs::read_to_string(&path)?;
    assert!(original.contains("::core::any::NotGeneric"));
    let before = emit::hash(&dir)?;
    generate(root, &g, &r)?;
    assert_eq!(before, emit::hash(&dir)?);
    for edit in [
        original.replace("::core::any::NotGeneric", "::core::marker::Sized as NotGeneric"),
        format!("{original}{original}"),
    ] {
        fs::write(&path, edit)?;
        let e = r.command_adapters(name, &src).unwrap_err();
        assert!(e.to_string().contains("changed target error identity witness"), "{e:#}");
    }
    fs::write(&path, original)?;
    let meta = dir.join("identity.json");
    let mut spec: serde_json::Value = serde_json::from_slice(&fs::read(&meta)?)?;
    spec["source_sha256"] = json!("stale");
    fs::write(meta, serde_json::to_vec(&spec)?)?;
    assert!(r.command_adapters(name, &src).unwrap_err().to_string().contains("different type identity provider"));
    Ok(())
}

#[test]
fn adapter_with_both_forwarded_methods_and_error_witnesses() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let src = root.join("origin");
    fs::create_dir(&src)?;
    fs::write(
        src.join("lib.rs"),
        r#"
pub struct Sample(pub u32);
impl Clone for Sample {
    fn clone(&self)->Self{Self(self.0)}
    fn clone_from(&mut self,src:&Self){self.0=src.0;}
}
"#,
    )?;
    let provider = format!(
        "{ADAPTER}\npub fn check_kind<T:std::error::Error+'static>(e:&(dyn std::error::Error+'static))->bool{{e.is::<T>()}}\npub fn sample(x:&origin::Sample)->u32{{x.0}}\n"
    );
    let mut g = inputs(root, &provider, CALLER)?;
    g.get_mut("demo_context").unwrap().deps.insert("origin".into());
    g.insert("origin".into(), Package { src, edition: "2024".into(), ..Default::default() });
    let r = Resolver::new(&g)?;
    let mut labels = BTreeMap::new();
    for key in ["origin", "demo_context", "caller"] {
        let (label, _) = emit::generate(root, key, &g[key], &labels, &r)?;
        labels.insert(key.to_owned(), label);
    }
    let dir = root.join(labels["demo_context"].trim_start_matches("//"));
    let code = fs::read_to_string(dir.join("src/lib.rs"))?;
    assert!(code.contains("::core::any::NotGeneric"));
    assert!(code.contains("::origin::__bald_dispatch"));
    let control = crate::identity::rust_control(&dir.join("src"), "demo_context", &g["demo_context"], &r)?.unwrap();
    assert_eq!(fs::read(dir.join("dispatch.json"))?, fs::read(control.path().join("dispatch.json"))?);
    Ok(())
}
