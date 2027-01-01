use super::*;
use crate::{emit, graph::Graph};

fn fixture(root: &Path) -> Result<Graph> {
    let src = root.join("subject/src");
    fs::create_dir_all(&src)?;
    Ok(Graph::from([("reader".into(), Package { src, edition: "2024".into(), ..Default::default() })]))
}

const ID: &str = "pub fn get(p: &std::process::Child) -> u32 {p.id()}\n";

#[test]
fn borrow_uses_only_the_foreign_inherent_method() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let g = fixture(root)?;
    let r = Resolver::new(&g)?;
    let p = &g["reader"];
    let source = format!("{ID}pub fn pair(p: &::std::process::Child) -> (u32,u32) {{(p.id(),p.id())}}\n");
    fs::write(p.src.join("lib.rs"), source)?;
    let (label, edits) = emit::generate(root, "reader", p, &BTreeMap::new(), &r)?;
    let dir = root.join(label.trim_start_matches("//"));
    let generated = fs::read_to_string(dir.join("src/lib.rs"))?;
    assert!(generated.starts_with(&ID.replace("std::process", "::rt_command")));
    assert!(generated.contains("&::rt_command  ::Child"));
    let libs = crate::support::libraries(root, &dir)?;
    assert_eq!(libs.len(), 1);
    assert_eq!(libs[0].name, NAME);
    assert_eq!(fs::read_to_string(root.join(libs[0].label.trim_start_matches("//")).join("src/lib.rt"))?, SOURCE);
    let record = edits.iter().find(|e| e["rule"] == "borrowed child process ID").context("missing handle")?;
    assert_eq!(record["classification"], "foreign");
    assert_eq!(record["sites"][1]["calls"], 2);
    Ok(())
}

#[test]
fn reject_escapes_lookalikes_and_inconsistent_borrows() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let g = fixture(root)?;
    let r = Resolver::new(&g)?;
    let p = &g["reader"];
    let file = p.src.join("lib.rs");
    for source in [
        format!("mod std {{pub mod process {{pub struct Child;impl Child {{pub fn id(&self)->u32 {{0}}}}}}}}\n{ID}"),
        ID.replace("&std", "&mut std"),
        ID.replace("&std", "std"),
        ID.replace("p.id()", "let _copy=p;p.id()"),
        ID.replace("p.id()", "(||p.id())()"),
        ID.replace("p.id()", "let _layout=||std::mem::size_of_val(p);p.id()"),
        ID.replace("p.id()", "std::process::Child::id(p)"),
        ID.replace("p.id()", "let _ = &p.stdout;p.id()"),
    ] {
        fs::write(&file, &source)?;
        assert!(!candidate(&r.discover("reader", p, &p.src)?), "{source}");
    }
    fs::write(&file, format!("{ID}#[cfg(test)]\n{}", ID.replace("get", "second")))?;
    let error = apply(root, &p.src, "reader", p, &BTreeMap::new(), &r).unwrap_err();
    assert!(format!("{error:#}").contains("differ under cfg(test)"), "{error:#}");
    Ok(())
}

const READER: &str = r#"
pub fn get(p: &std::process::Child) -> u32 { p.id() }
pub struct Reader;
impl Reader {
    pub fn pid(increment:u32, child:&std::process::Child) -> u32 {child.id()+increment}
}
"#;

const OWNER: &str = r#"
use std::process::Command;
pub fn stop() -> std::io::Result<()> {
    let mut child = Command::new("/bin/sleep").arg("60").spawn()?;
    let own = child.id();
    let first = reader::get(&child);
    let second = reader::Reader::pid(1,&child);
    child.kill()?;
    let result = child.wait()?;
    let repeated = child.wait()?;
    let code = result.code();
    let again = repeated.code();
    let success = repeated.success();
    assert!(own > 0);
    assert_eq!(own,first);
    assert_eq!(second,own+1);
    assert_eq!(code,None);
    assert_eq!(again,None);
    assert!(!success);
    Ok(())
}
pub fn launch(name:&str) -> std::io::Result<bool> {
    let mut child = Command::new(name).spawn()?;
    Ok(child.wait().is_ok_and(|s|s.success()))
}
pub fn multiple() -> bool {
    let mut first = Command::new("/bin/true").spawn().unwrap();
    let mut second = Command::new("/bin/true").spawn().unwrap();
    let a = reader::get(&first);
    let b = reader::get(&second);
    let y = second.wait().is_ok_and(|s| s.success());
    let x = first.wait().is_ok_and(|s| s.success());
    a != b && x && y
}
"#;

const MAIN: &str = r#"
fn main() {
    owner::stop().unwrap();
    assert!(owner::multiple());
    assert!(owner::launch("/bin/true").unwrap());
    assert!(!owner::launch("/bin/false").unwrap());
    let error = owner::launch("/dev/null/bad").unwrap_err();
    assert_eq!(error.raw_os_error(), Some(20));
}
"#;

fn programs(dir: &Path) -> Result<Graph> {
    let mut graph = fixture(dir)?;
    fs::write(graph["reader"].src.join("lib.rs"), READER)?;
    let src = dir.join("owner/src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), OWNER)?;
    graph.insert(
        "owner".into(),
        Package { src, edition: "2024".into(), deps: ["reader".to_owned()].into(), ..Default::default() },
    );
    Ok(graph)
}

fn generate(root: &Path, graph: &Graph) -> Result<(String, String)> {
    let r = Resolver::new(graph)?;
    let (label, changes) = emit::generate(root, "reader", &graph["reader"], &BTreeMap::new(), &r)?;
    let edit = changes.iter().find(|x| x["rule"] == "borrowed child process ID").context("missing provider edit")?;
    assert_eq!(edit["parameters"].as_array().unwrap().len(), 2);
    let labels = BTreeMap::from([("reader".into(), label)]);
    let (owner, changes) = emit::generate(root, "owner", &graph["owner"], &labels, &r)?;
    let caller = changes.iter().find(|x| x["rule"] == "process command builder").context("missing owner edit")?;
    let shared = caller["library"].as_str().context("missing helper")?;
    assert_eq!(edit["library"], shared);
    let sites = caller["sites"].as_array().unwrap();
    let parameters: Vec<_> = sites.iter().filter_map(|s| s.get("callee")).collect();
    assert_eq!(parameters.len(), 4);
    for (param, index) in parameters.iter().zip([0, 1, 0, 0]) {
        assert!(edit["parameters"].as_array().unwrap().contains(param));
        assert_eq!(param["handle"], "child");
        assert_eq!(param["index"], index);
    }
    let translated = fs::read_to_string(root.join(owner.trim_start_matches("//")).join("src/lib.rs"))?;
    assert_eq!(translated, OWNER.replace("std::process::Command", "::rt_command::Command"));
    Ok((owner, shared.to_owned()))
}

#[test]
fn spawn_and_borrow_bind_the_exact_provider_and_parameter() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    let graph = programs(root)?;
    generate(root, &graph)?;
    let r = Resolver::new(&graph)?;
    let err = emit::generate(root, "owner", &graph["owner"], &BTreeMap::new(), &r).unwrap_err();
    assert!(format!("{err:#}").contains("missing translated dependency reader for owner"), "{err:#}");
    let mut tests = graph["owner"].clone();
    tests.test_deps.insert("extra".into());
    let err = emit::generate(root, "owner", &tests, &BTreeMap::new(), &r).unwrap_err();
    assert!(format!("{err:#}").contains("missing translated dependency extra for owner"), "{err:#}");
    // A real, hashed translation of a different provider with the same crate
    // name and helper cannot authorize the second function.
    let alt = root.join("other");
    let other = fixture(&alt)?;
    fs::write(other["reader"].src.join("lib.rs"), ID)?;
    let (label, _) = emit::generate(root, "reader", &other["reader"], &BTreeMap::new(), &Resolver::new(&other)?)?;
    let err =
        emit::generate(root, "owner", &graph["owner"], &BTreeMap::from([("reader".into(), label)]), &r).unwrap_err();
    assert!(format!("{err:#}").contains("unchecked command parameter"), "{err:#}");
    Ok(())
}

#[test]
fn refuse_child_layout_aliases_escape_and_unspecified_consumers() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let graph = fixture(dir.path())?;
    let r = Resolver::new(&graph)?;
    let p = &graph["reader"];
    for use_site in [
        "let _ = &kid.stdout;",
        "let _ = std::mem::size_of_val(&kid);",
        "let alias=kid; let _=alias.id();",
        "let fun=move||kid.id(); let _=fun();",
        "let _ = kid.try_wait();",
        "let _ = kid.wait().unwrap();",
        "let _ = &kid;",
        "let sibling=&kid; let _=sibling.id();",
        "let _ = kid.wait_with_output();",
        "fn take<T>(_:&T){} take(&kid);",
        "trait Id{fn pid(&self)->u32;} impl<T> Id for T{fn pid(&self)->u32{0}} let _=kid.pid();",
        "trait Extras{fn extra(_: &std::process::Child);} struct A; impl Extras for A{fn extra(p:&std::process::Child){let _=p.id();}} A::extra(&kid);",
    ] {
        let source = format!(
            "use std::process::Command; pub fn f() {{ let mut kid=Command::new(\"unused\").spawn().unwrap(); {use_site} }}"
        );
        fs::write(p.src.join("lib.rs"), source)?;
        let facts = r.discover("reader", p, &p.src)?;
        assert!(
            facts.contains("command_refuse\tchild process escapes or has an unsupported use"),
            "{use_site}: {facts}"
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle, Bazel and the standard library"]
fn real_child_crosses_the_translated_borrow_and_is_reaped() -> Result<()> {
    use std::process::Command;
    let (root, _) = crate::staging::workspace()?;
    let dir = tempfile::tempdir()?;
    let graph = programs(dir.path())?;
    let (owner, helper) = generate(&root, &graph)?;
    let stage = tempfile::Builder::new().prefix("child_").tempdir_in(&root)?;
    let folder = stage.path();
    let name = folder.file_name().unwrap().to_str().unwrap();
    fs::create_dir(folder.join("src"))?;
    fs::write(folder.join("src/main.rs"), MAIN)?;
    fs::write(
        folder.join("BUILD.bazel"),
        format!(
            r#"load("//bazel:rules.bzl","rattle_binary")
rattle_binary(name="check", crate_edition="2024", const_eval=True, proved=False, fallback=False,
    debug_assertions=False, o3=True, rust_deps=[], deps=["//library/std","{owner}"])
"#
        ),
    )?;
    let rustc = |src: &Path, extra: &[&str]| -> Result<()> {
        let status = Command::new("rustc")
            .current_dir(dir.path())
            .args(["--edition=2024", "-O"])
            .arg(src)
            .args(extra)
            .status()?;
        ensure!(status.success(), "native build failed for {src:?}");
        Ok(())
    };
    rustc(&graph["reader"].src.join("lib.rs"), &["--crate-name", "reader", "--crate-type=lib"])?;
    rustc(
        &graph["owner"].src.join("lib.rs"),
        &["--crate-name", "owner", "--crate-type=lib", "--extern", "reader=libreader.rlib"],
    )?;
    rustc(&folder.join("src/main.rs"), &["--extern", "owner=libowner.rlib", "-L", "."])?;
    let native = dir.path().join("main");
    let run = |path: &Path| -> Result<()> {
        let result = Command::new(path).output()?;
        ensure!(
            result.status.success() && result.stdout.is_empty() && result.stderr.is_empty(),
            "child check failed {path:?} {result:?}"
        );
        Ok(())
    };
    run(&native)?;
    let status = Command::new("bazel")
        .current_dir(&root)
        .args(["build", "--jobs=1", &helper, &format!("//{name}:check")])
        .status()?;
    let program = root.join("bazel-bin").join(name).join("check");
    ensure!(
        status.success() && program.with_extension("unproved").is_file() && !program.with_extension("verdict").exists(),
        "missing unproved process client"
    );
    let base = root.join("bazel-bin").join(helper.trim_start_matches("//"));
    for suffix in ["theorem", "tests.theorem"] {
        ensure!(base.join(format!("{NAME}.{suffix}")).is_file(), "missing {suffix}");
    }
    run(&program)?;
    run(&program)?;
    run(&native)?;
    Ok(())
}
