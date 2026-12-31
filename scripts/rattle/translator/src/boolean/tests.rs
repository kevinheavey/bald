use super::*;
use crate::{emit, graph::Graph};

const SOURCE: &str = include_str!("../../fixtures/boolean/provider.rs");
const CONSUMER: &str = include_str!("../../fixtures/boolean/consumer.rs");

#[test]
fn inherited_unsigned_defaults_resolve_at_the_declaration() -> Result<()> {
    let d = tempfile::tempdir()?;
    let root = d.path();
    let graph = fixture(root)?;
    let provider = r#"
#![deny(dead_code)]
mod inner {
    pub trait Machine {
        const LARGE: bool;
        const OP: u32 = if Self::LARGE { BIG } else { SMALL };
        const OTHER: u32 = if Self::LARGE { SMALL } else { BIG };
    }
    const BIG:u32 = 0xe841_0028;
    const SMALL:u32 = BIG - 16;
}
pub use inner::Machine;
pub struct First;
impl Machine for First { const LARGE:bool=true; }
"#;
    let user = r#"
use middle::Machine as Interface;
pub struct Second;
impl Second {pub const LARGE:bool=true;}
pub const BIG:u32=99;
pub const SMALL:u32=11;
impl Interface for Second {const LARGE:bool=false;}
pub struct Explicit;
impl Interface for Explicit {const LARGE:bool=true;const OP:u32=7;}
const _:() = {
    assert!(Second::LARGE);
    assert!(Second::OP == 0xe841_0018 && Second::OTHER == 0xe841_0028);
    assert!(Explicit::OP == 7 && Explicit::OTHER == 0xe841_0018);
    assert!(middle::First::OP == 0xe841_0028 && middle::First::OTHER == 0xe841_0018);
};
"#;
    let path = graph["consumer"].src.join("lib.rs");
    fs::write(graph["settings"].src.join("lib.rs"), provider)?;
    fs::write(graph["middle"].src.join("lib.rs"), "pub use settings::{Machine,First};")?;
    fs::write(&path, user)?;
    let r = Resolver::new(&graph)?;
    let mut labels = BTreeMap::new();
    for name in ["settings", "middle", "consumer"] {
        let (label, _) = emit::generate(root, name, &graph[name], &labels, &r)?;
        let dir = root.join(label.trim_start_matches("//"));
        let text = fs::read_to_string(dir.join("src/lib.rs"))?;
        let info: Value = serde_json::from_slice(&fs::read(dir.join("boolean.json"))?)?;
        assert_eq!(info["settings::inner::Machine"].as_array().unwrap().len(), 2);
        assert!(!text.contains("if Self::LARGE"));
        if name == "consumer" {
            assert_eq!(text.matches("::core::primitive::u32 =").count(), 3);
            assert!(text.contains("const OP:u32=7"));
        }
        labels.insert(name.to_string(), label);
    }
    let replayed = Resolver::new(&graph)?;
    for name in ["settings", "middle", "consumer"] {
        replay(root, name, &graph[name], &labels[name], &labels, &replayed)?;
    }
    fs::write(&path, user.replace("LARGE:bool=false", "LARGE:bool=BIG==1"))?;
    let err = emit::generate(root, "consumer", &graph["consumer"], &labels, &r).unwrap_err();
    ensure!(format!("{err:#}").contains("nonliteral conditional flag"), "{err:#}");
    Ok(())
}

fn fixture(dir: &Path) -> Result<Graph> {
    let mut graph = Graph::new();
    for (name, text, dep) in [
        ("settings", SOURCE, None),
        ("middle", include_str!("../../fixtures/boolean/middle.rs"), Some("settings")),
        ("consumer", CONSUMER, Some("middle")),
    ] {
        let src = dir.join(name);
        fs::create_dir(&src)?;
        fs::write(src.join("lib.rs"), text)?;
        graph.insert(
            name.to_owned(),
            Package {
                src,
                edition: "2024".into(),
                deps: dep.into_iter().map(str::to_string).collect(),
                profile: json!({"debug_assertions":false,"overflow_checks":false}),
                ..Default::default()
            },
        );
    }
    Ok(graph)
}

fn packages(graph: &Graph, root: &Path, r: &Resolver<'_>) -> Result<BTreeMap<String, String>> {
    let mut labels = BTreeMap::new();
    for name in ["settings", "middle", "consumer"] {
        let (label, changes) = emit::generate(root, name, &graph[name], &labels, r)?;
        if name != "middle" {
            let rule = changes
                .iter()
                .find(|change| change["rule"] == "boolean trait constants")
                .context("missing boolean change")?;
            let events = rule["sites"].as_array().unwrap();
            assert_eq!(events.len(), if name == "settings" { 2 } else { 6 });
            if name == "consumer" {
                assert_eq!(events.iter().filter(|e| e["operation"] == "mapping function").count(), 3);
            }
        }
        labels.insert(name.to_string(), label);
    }
    Ok(labels)
}

fn mixed(dir: &Path) -> Result<Graph> {
    let graph = fixture(dir)?;
    let append = |name: &str, extra: &str| -> Result<()> {
        let path = graph[name].src.join("lib.rs");
        fs::write(&path, format!("{}\n{extra}", fs::read_to_string(&path)?))?;
        Ok(())
    };
    append(
        "settings",
        r#"
pub struct Meter<'a>(pub &'a std::cell::Cell<usize>, pub bool);
impl Iterator for Meter<'_> {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        self.0.set(self.0.get()+10);
        if self.1 { None } else { self.1 = true; Some(41) }
    }
    fn fold<B,F:FnMut(B,u32)->B>(self, initial:B, mut f:F) -> B {
        self.0.set(self.0.get()+1);
        if self.1 { initial } else { f(initial,41) }
    }
}
"#,
    )?;
    append("middle", "pub use settings::Meter;")?;
    append(
        "consumer",
        r#"
pub fn both<const B:bool>(m:middle::Meter<'_>) -> u32 {
    m.fold(1, |a,b| a + Switch::<B>::shuffle(b))
}
#[cfg(test)]
mod check;
#[cfg(not(test))]
pub mod standard;
"#,
    )?;
    fs::write(
        graph["consumer"].src.join("standard.rs"),
        r#"
use middle::{Mode,Transform};
pub fn select<const B:bool>(x:u32)->u32{Mode::<B>::shuffle(x)}
"#,
    )?;
    fs::write(
        graph["consumer"].src.join("check.rs"),
        r#"
use middle::{Mode,Transform};
fn select<const B:bool>(x:u32)->Option<u32>{Some(x).map(Mode::<B>::shuffle)}
#[test]
fn test_selector_in_external_module(){
    assert_eq!(select::<true>(23),Some(23<<24));
    assert_eq!(select::<false>(23),Some(23));
}
"#,
    )?;
    Ok(graph)
}

const MIXED_CLIENT: &str = r#"
use middle::{Mode,Meter,Transform};
fn call<const B:bool>(m:Meter<'_>)->u32 {
    Mode::<B>::shuffle(m.fold(1, |a,b| a+b))
}
fn main() {
    let count=std::cell::Cell::new(0);
    assert_eq!(call::<true>(Meter(&count,false)),42<<24);
    assert_eq!(consumer::both::<false>(Meter(&count,false)),42);
    assert_eq!(consumer::mapped::<true>(Some(2),Ok(3)),(2<<24,3<<24,Some(2<<24)));
    assert_eq!(consumer::mapped::<false>(None,Err(4)),(7,4,None));
    assert_eq!(consumer::standard::select::<true>(23),23<<24);
    assert_eq!(consumer::standard::select::<false>(23),23);
    assert_eq!(count.get(),2);
    println!("{} {}",42,count.get());
}
"#;

#[test]
fn recheck_both_edits_in_reexports_clients_and_replay() -> Result<()> {
    let d = tempfile::tempdir()?;
    let root = d.path();
    let graph = mixed(root)?;
    let r = Resolver::new(&graph)?;
    let mut labels = BTreeMap::new();
    let names = ["settings", "middle", "consumer"];
    for name in names {
        let (label, changes) = emit::generate(root, name, &graph[name], &labels, &r)?;
        let dir = root.join(label.trim_start_matches("//"));
        ensure!(dir.join("dispatch.json").is_file() && dir.join("boolean.json").is_file());
        if name == "consumer" {
            let sites =
                changes.iter().find(|c| c["rule"] == "boolean trait constants").unwrap()["sites"].as_array().unwrap();
            let modes = sites
                .iter()
                .filter(|v| v.get("configuration").is_some())
                .map(|v| json!([v["file"], v["configuration"], v["operation"]]))
                .collect::<Vec<_>>();
            assert_eq!(
                modes,
                vec![json!(["check.rs", "test", "mapping function"]), json!(["standard.rs", "library", "static call"])]
            );
            for file in ["check.rs", "standard.rs"] {
                assert!(fs::read_to_string(dir.join("src").join(file))?.contains("Mode::<B>::__rt_select_"));
                assert!(fs::read_to_string(graph[name].src.join(file))?.contains("Mode::<B>::shuffle"));
            }
        }
        labels.insert(name.to_owned(), label);
    }
    let replayed = Resolver::new(&graph)?;
    for name in names {
        replay(root, name, &graph[name], &labels[name], &labels, &replayed)?;
    }
    let mut args = Vec::new();
    let search = format!("dependency={}", root.display());
    for name in names {
        let path = root.join(format!("lib{name}.rmeta"));
        let mut cmd = std::process::Command::new("rustc");
        cmd.args(["--edition=2024", "--emit=metadata", "--crate-type=lib", "--crate-name", name, "-L", &search]);
        for arg in &args {
            cmd.arg("--extern").arg(arg);
        }
        ensure!(cmd.arg(graph[name].src.join("lib.rs")).arg("-o").arg(&path).status()?.success());
        args.push(format!("{name}={}", path.display()));
    }
    let deps = names.map(|n| (n, labels[n].as_str()));
    let client = root.join("client");
    fs::create_dir(&client)?;
    let check = |body: &str| -> Result<_> {
        fs::write(client.join("main.rs"), body)?;
        crate::forward::client(root, &deps, &args, &search, &client, &replayed)
    };
    let checked = check(MIXED_CLIENT)?;
    let methods = checked.dispatch.unwrap();
    ensure!(
        methods["concrete"].as_object().unwrap().iter().any(|(k, v)| k.ends_with("Iterator::fold") && v == 2),
        "missing optimized instances {methods}"
    );
    assert_eq!(checked.selection.unwrap()["sites"].as_array().unwrap().len(), 1);
    let hidden = MIXED_CLIENT.replace("m.fold(", "m.filter(|_| true).fold(");
    let err = check(&hidden).unwrap_err();
    ensure!(format!("{err:#}").contains("unforwarded call"), "{err:#}");
    let missing =
        format!("{MIXED_CLIENT}\nfn use_trait<T:Transform>(){{}} fn require<const B:bool>(){{use_trait::<Mode<B>>()}}");
    let err = check(&missing).unwrap_err();
    ensure!(format!("{err:#}").contains("trait bound"), "{err:#}");
    Ok(())
}

#[test]
#[ignore = "uses the pinned Rattle workspace and Bazel"]
fn run_combined_override_and_boolean_client() -> Result<()> {
    let d = tempfile::tempdir()?;
    let graph = mixed(d.path())?;
    let r = Resolver::new(&graph)?;
    let (root, _) = crate::staging::workspace()?;
    let mut labels = BTreeMap::new();
    let names = ["settings", "middle", "consumer"];
    for name in names {
        let (label, _) = emit::generate(&root, name, &graph[name], &labels, &r)?;
        labels.insert(name.to_owned(), label);
    }
    let driver = d.path().join("caller.rs");
    fs::write(&driver, MIXED_CLIENT)?;
    let units = names.map(|n| (n.to_owned(), &graph[n], labels[n].as_str()));
    let options = crate::compare::Options { application: Some(d.path().to_owned()), ..Default::default() };
    crate::compare::run_units(&root, &units, &driver, options, d.path(), &r)?;
    let consumer = &labels["consumer"];
    let status = std::process::Command::new("bazel")
        .current_dir(&root)
        .args(["test", "--jobs=2", &format!("{consumer}:check")])
        .status()?;
    ensure!(status.success(), "selector in cfg(test) did not run");
    let log =
        fs::read_to_string(root.join("bazel-testlogs").join(consumer.trim_start_matches("//")).join("check/test.log"))?;
    ensure!(log.contains("test_selector_in_external_module") && log.contains("1 passed, 0 failed"), "{log}");
    Ok(())
}

#[test]
fn resolved_boolean_aliases_and_unexpressible_bounds() -> Result<()> {
    let d = tempfile::tempdir()?;
    let root = d.path();
    let graph = fixture(root)?;
    let r = Resolver::new(&graph)?;
    let labels = packages(&graph, root, &r)?;
    let text = fs::read_to_string(root.join(labels["consumer"].trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(text.contains("Other::<B>::shuffle("));
    assert!(!text.contains("Switch::<B>::shuffle("));
    assert!(text.contains("const FLIP: bool = false;"));
    // A comparison may reopen the report in another translator process.
    // Resolve the client against the old library, then check its edited
    // source against the reconstructed dependencies in the new resolver.
    let fresh = Resolver::new(&graph)?;
    for name in ["settings", "middle", "consumer"] {
        replay(root, name, &graph[name], &labels[name], &labels, &fresh)?;
    }
    let metadata = root.join(labels["settings"].trim_start_matches("//")).join("boolean-sites.json");
    let expected = fs::read(&metadata)?;
    fs::write(&metadata, "[]")?;
    ensure!(
        replay(root, "settings", &graph["settings"], &labels["settings"], &labels, &fresh)
            .unwrap_err()
            .to_string()
            .contains("rewrite differs")
    );
    fs::write(metadata, expected)?;
    let client_src = root.join("driver");
    fs::create_dir(&client_src)?;
    let original = root.join("libsettings.rmeta");
    ensure!(
        std::process::Command::new("rustc")
            .args(["--edition=2024", "--crate-name=settings", "--crate-type=lib", "--emit=metadata"])
            .arg(graph["settings"].src.join("lib.rs"))
            .arg("-o")
            .arg(&original)
            .status()?
            .success()
    );
    let args = [format!("settings={}", original.display())];
    let search = format!("dependency={}", root.display());
    fs::write(
        client_src.join("main.rs"),
        "use settings::{Mode as Alias,Transform}; fn x<const B:bool>(v:u32)->u32{Alias::<B>::shuffle(v)} fn main(){assert_eq!(x::<true>(1),1<<24)}",
    )?;
    let result =
        client(root, &client_src, std::iter::once(labels["settings"].as_str()), &args, &search, &fresh)?.unwrap();
    assert_eq!(result["sites"].as_array().unwrap().len(), 1);
    assert!(fs::read_to_string(client_src.join("main.rs"))?.contains("__rt_select_"));
    fs::write(
        client_src.join("main.rs"),
        "fn require<T:settings::Transform>() {} fn hidden<const B:bool>(){require::<settings::Mode<B>>()} fn main(){}",
    )?;
    let reason =
        client(root, &client_src, std::iter::once(labels["settings"].as_str()), &args, &search, &fresh).unwrap_err();
    assert!(reason.to_string().contains("trait bound"), "{reason:#}");
    let consumer = &graph["consumer"];
    fs::write(
        consumer.src.join("also.rs"),
        "use middle::{Mode,Transform}; fn choose<const B:bool>()->u32{Mode::<B>::shuffle(7)}",
    )?;
    for (extra, why) in [
        (
            r#"#[cfg(test)] mod also;
               #[cfg(not(test))] pub const OBSERVED: &[u8] = include_bytes!("also.rs");"#,
            "vary under cfg(test)",
        ),
        ("fn pointer<const B:bool>() -> fn(u32)->u32 {Switch::<B>::shuffle}", "unsupported generic use"),
        (
            "struct Fake; impl Fake{fn map_or(self,_:u32,_:impl FnOnce(u32)->u32) {}}
          fn store<const B:bool>() { Fake.map_or(0,Switch::<B>::shuffle); }",
            "unsupported generic use",
        ),
        (
            "fn escape<const B:bool>() { let _ = None::<u32>.map_or(Switch::<B>::shuffle, |_| Switch::<B>::shuffle); }",
            "unsupported generic use",
        ),
        ("fn other<const B:bool>(x:u32)->u32 {<Switch<B> as Transform>::shuffle(x)}", "unsupported generic use"),
        ("fn flag<const B:bool>() -> bool {Switch::<B>::FLIP}", "unsupported generic use"),
        (
            "fn requires<T:Transform>(){} fn f<const B:bool>() { requires::<Switch<B>>() }",
            "the trait bound `Mode<B>: Transform` is not satisfied",
        ),
        ("#[cfg(test)] fn f<const B:bool>()->u32 {Switch::<B>::shuffle(2)}", "vary under cfg(test)"),
    ] {
        fs::write(consumer.src.join("lib.rs"), format!("{CONSUMER}\n{extra}"))?;
        let e = emit::generate(root, "consumer", consumer, &labels, &r).unwrap_err();
        assert!(format!("{e:#}").contains(why), "{e:#}");
    }
    let provider = &graph["settings"];
    let independent = SOURCE
        .replace("if B { Direction::Flipped } else { Direction::Straight }", "Direction::Straight")
        .replace("matches!(Self::WAY, Direction::Flipped)", "false");
    fs::write(provider.src.join("lib.rs"), independent)?;
    let (_, changes) = emit::generate(root, "settings", provider, &labels, &r)?;
    assert!(!changes.iter().any(|c| c["rule"] == "boolean trait constants"));
    fs::write(provider.src.join("lib.rs"), format!("macro_rules! matches {{ ($($a:tt)*) => {{true}} }}\n{SOURCE}"))?;
    let e = emit::generate(root, "settings", provider, &labels, &r).unwrap_err();
    assert!(format!("{e:#}").contains("unresolved core variant test"), "{e:#}");
    Ok(())
}

#[test]
#[ignore = "uses the pinned Rattle workspace"]
fn stage_boolean_family() -> Result<()> {
    let d = tempfile::tempdir()?;
    let graph = fixture(d.path())?;
    let r = Resolver::new(&graph)?;
    let (root, toolchain) = crate::staging::workspace()?;
    let labels = packages(&graph, &root, &r)?;
    crate::probe::run(
        &root,
        &toolchain,
        &graph,
        &["settings".into(), "middle".into(), "consumer".into()],
        &labels,
        d.path(),
    )?;
    for (name, label) in &labels {
        let digest = crate::reports::digest(&graph[name].src.join("lib.rs"))?;
        println!("boolean evidence {name} {digest} {label}");
    }
    Ok(())
}
