use super::*;
#[test]
fn zero_is_rejected() -> Result<()> {
    let mut index = Index::default();
    index.extend("G\twire::width@0\tN\tx:8\tx:45\nC\twire::width@0\t0")?;
    assert!(index.family(index.guards.first().unwrap()).is_err());
    Ok(())
}

const WIRE: &str = r#"
#![no_std]
use core::num::NonZeroUsize;
pub struct Window;
impl Window {
    pub fn stride<const N:usize>(&self)->usize {
        self.scale(const { NonZeroUsize::new(N).expect("positive width") })
    }
    pub fn twice<const N:usize>(&self)->usize {
        2 * self.stride::<N>()
    }
    fn scale(&self,n:NonZeroUsize)->usize{ 100 / n }
}
#[cfg(test)]
#[test] fn extra(){
    assert_eq!(Window.stride::<11>(),9);
}
"#;

const BRIDGE: &str = r#"
pub use wire::Window;
pub fn forward<const SIZE:usize>()->usize {
    wire::Window.stride::<SIZE>()
}
pub fn independent()->usize { 17 }
"#;

const MAIN: &str = r#"
fn main(){
    let w = bridge::Window;
    let f = bridge::Window::stride::<3>;
    assert_eq!(f(&w),33);
    assert_eq!(w.twice::<4>(),50);
    assert_eq!(bridge::forward::<7>(),14);
    assert_eq!(bridge::independent(),17);
    println!("checked");
}
"#;

fn fixture(base: &Path) -> Result<PathBuf> {
    let dir = base.join("repo");
    fs::create_dir(&dir)?;
    fs::write(dir.join("Cargo.toml"), "[workspace]\nresolver='3'\nmembers=['reader','bridge','wire']\n")?;
    for (name, lib, deps) in
        [("wire", WIRE, ""), ("bridge", BRIDGE, "wire={path='../wire'}"), ("reader", MAIN, "bridge={path='../bridge'}")]
    {
        let root = dir.join(name);
        fs::create_dir_all(root.join("src"))?;
        fs::write(
            root.join("Cargo.toml"),
            format!("[package]\nname='{name}'\nversion='1.0.0'\nedition='2024'\n[dependencies]\n{deps}\n"),
        )?;
        fs::write(root.join(if name == "reader" { "src/main.rs" } else { "src/lib.rs" }), lib)?;
    }
    ensure!(
        Command::new("cargo").current_dir(&dir).args(["generate-lockfile", "--offline"]).status()?.success(),
        "fixture lock"
    );
    Ok(dir)
}

fn check_synthetic(strict: bool) -> Result<()> {
    let temp = tempfile::tempdir()?;
    let base = temp.path();
    let repo = fixture(base)?;
    let wrapper = base.join("capture");
    build_wrapper(&wrapper)?;
    let flags = ["--release".into(), "--bin".into(), "reader".into()];
    let before = base.join("before");
    fs::create_dir(&before)?;
    fs::write(before.join("observe-widths"), "")?;
    trace(&repo, &wrapper, &before, "reader", &flags)?;
    let mut graph = graph::load(&repo, &["reader".into()], false, &flags)?;
    let standalone = graph.clone();
    let order = graph::order(&graph);
    let mut report = json!({});
    let changes = prepare(&before, &mut graph, &order, base, &mut report)?;
    ensure!(changes.len() == 2, "{report}");
    assert_eq!(changes["wire"].patch.report["selected_widths"], json!([3, 4, 7]));
    assert_eq!(changes["wire"].patch.report["additional_test_widths"], json!([11]));
    assert_eq!(changes["bridge"].patch.report["bounds"][0]["parameter"], "SIZE");
    let after = base.join("after");
    for change in changes.values() {
        let path = after.join("overlay").join(change.patch.path.strip_prefix("/")?);
        fs::create_dir_all(path.parent().unwrap())?;
        fs::copy(&change.patch.file, path)?;
    }
    fs::write(after.join("bindings-only"), "")?;
    trace(&repo, &wrapper, &after, "reader", &flags)?;
    let edits = changes
        .into_iter()
        .map(|(n, edit)| {
            let name = order.iter().find(|s| **s == n).unwrap();
            (ident(name), (name, Layout::Width(Box::new(edit))))
        })
        .collect();
    let validate = || layout::validate(&before, &after, &BTreeMap::new(), &edits);
    validate()?;
    let file = after.join("wire.reach");
    let original = fs::read_to_string(&file)?;
    for (from, to) in
        [("::scale\t", "::elsewhere\t"), ("::new\tusize", "::new\tu8"), ("Bound::VALUE\t", "Bound::OTHER\t")]
    {
        let wrong = original.replace(from, to);
        assert_ne!(original, wrong);
        fs::write(&file, wrong)?;
        assert!(validate().is_err(), "accepted mutated {from}");
    }
    fs::write(&file, original)?;
    validate()?;
    assert_eq!(fs::read_to_string(standalone["wire"].src.join("lib.rs"))?, WIRE);

    let compile = |g: &Graph, n: usize, tag: &str| -> Result<std::process::Output> {
        let folder = base.join(tag);
        fs::create_dir(&folder)?;
        let lib = folder.join("libwire.rlib");
        ensure!(
            Command::new("rustc")
                .args(["--edition=2024", "--crate-type=rlib", "--crate-name=wire"])
                .arg(g["wire"].src.join("lib.rs"))
                .arg("-o")
                .arg(&lib)
                .status()?
                .success(),
            "wire"
        );
        let client = folder.join("main.rs");
        fs::write(&client, format!("fn main(){{println!(\"{{}}\",wire::Window.stride::<{n}>());}}"))?;
        Ok(Command::new("rustc")
            .arg("--edition=2024")
            .arg(&client)
            .arg("--extern")
            .arg(format!("wire={}", lib.display()))
            .arg("-o")
            .arg(folder.join("client"))
            .output()?)
    };
    assert!(compile(&standalone, 19, "open")?.status.success());
    let invalid = compile(&standalone, 0, "invalid")?;
    assert!(!invalid.status.success() && String::from_utf8_lossy(&invalid.stderr).contains("positive width"));
    for n in [0, 19] {
        let missing = compile(&graph, n, &format!("closed-{n}"))?;
        ensure!(
            !missing.status.success() && String::from_utf8_lossy(&missing.stderr).contains("E0277"),
            "unexpected missing witness"
        );
    }
    if strict {
        let (root, _) = crate::staging::workspace()?;
        let r = Resolver::new(&graph)?;
        let mut labels = BTreeMap::new();
        let names = ["wire", "bridge"];
        for name in names {
            let (label, _) = crate::emit::generate(&root, name, &graph[name], &labels, &r)?;
            labels.insert(name.into(), label);
        }
        let units = names.iter().map(|&n| (n.to_owned(), &standalone[n], labels[n].as_str())).collect::<Vec<_>>();
        let client = repo.join("reader/src/main.rs");
        let original = Resolver::new(&standalone)?;
        crate::compare::run_units(&root, &units, &client, Default::default(), base, &original)?;
    }
    Ok(())
}

#[test]
fn concrete_arguments_follow_generic_callers_and_reject_drift() -> Result<()> {
    check_synthetic(false)
}

#[test]
#[ignore = "requires installed Rattle and Bazel"]
fn strict_positive_constants() -> Result<()> {
    check_synthetic(true)
}

const SLIDING: &str = r#"
pub trait Size { fn total(&self)->usize; }
pub trait Index:Size { fn count(&self)->usize; }
pub struct Sliding<const Z:usize>(pub usize);
impl<const M:usize> Size for Sliding<M> {
    fn total(&self)->usize { self.count() }
}
impl<const N:usize> Index for Sliding<N> {
    fn count(&self)->usize {
        assert!(N >= 1);
        self.0.saturating_sub(const { N - 1 })
    }
}
pub fn extra()->usize { Sliding::<3>(7).count() }
#[cfg(test)]
#[test] fn extra_positive(){
    assert_eq!(Sliding::<11>(32).count(),22);
}
"#;

const WINDOW_CLIENT: &str = r#"
use bridge::{Index,Size,Sliding};
fn main(){
    let small:Sliding<2> = Sliding(100);
    let more:Sliding<9> = Sliding(4);
    assert_eq!(small.count(),99);
    assert_eq!(small.total(),99);
    assert_eq!(more.count(),0);
    assert_eq!(Sliding::<1>(usize::MAX).count(),usize::MAX);
    assert_eq!(bridge::extra(),5);
    println!("{} {}", small.total(), more.count());
}
"#;

fn predecessor_case(strict: bool) -> Result<()> {
    let scratch = tempfile::tempdir()?;
    let base = scratch.path();
    let repo = fixture(base)?;
    let src = repo.join("wire/src");
    fs::write(src.join("lib.rs"), "mod slider; pub use slider::{Index,Size,Sliding,extra};\n")?;
    fs::write(src.join("slider.rs"), SLIDING)?;
    fs::write(repo.join("bridge/src/lib.rs"), "pub use wire::{Index,Size,Sliding,extra};\n")?;
    let driver = repo.join("reader/src/main.rs");
    fs::write(&driver, WINDOW_CLIENT)?;
    let wrapper = base.join("capture");
    build_wrapper(&wrapper)?;
    let flags = ["--release".into(), "--bin".into(), "reader".into()];
    let before = base.join("before");
    fs::create_dir(&before)?;
    fs::write(before.join("observe-widths"), "")?;
    trace(&repo, &wrapper, &before, "reader", &flags)?;
    let mut graph = graph::load(&repo, &["reader".into()], false, &flags)?;
    let standalone = graph.clone();
    let order = graph::order(&graph);
    let mut report = json!({});
    let mut changes = prepare(&before, &mut graph, &order, base, &mut report)?;
    ensure!(changes.len() == 1, "{report}");
    let applied = changes.remove("wire").unwrap();
    let change = &applied.patch;
    let data = &change.report;
    assert_eq!(data["rule"], "checked const predecessor");
    let mut projection = json!({"widths":{"wire":data}});
    let checked_file = change.file.clone();
    assert_eq!(data["selected_widths"], json!([1, 2, 3, 9]));
    assert_eq!(data["additional_test_widths"], json!([11]));
    assert_eq!(data["parameter"], "wire::slider::Sliding@0");
    assert_eq!(data["bounds"].as_array().unwrap().len(), 2);
    let staged = fs::read_to_string(&change.file)?;
    assert!(staged.contains("assert!(N >= 1);"));
    assert!(!staged.contains("const { N - 1 }"));
    assert_eq!(staged.matches("const VALUE:usize = ").count(), 5);
    assert_eq!(fs::read_to_string(src.join("slider.rs"))?, SLIDING);
    let after = base.join("after");
    let output = after.join("overlay").join(change.path.strip_prefix("/")?);
    fs::create_dir_all(output.parent().unwrap())?;
    fs::copy(&change.file, &output)?;
    fs::write(after.join("bindings-only"), "")?;
    trace(&repo, &wrapper, &after, "reader", &flags)?;
    let name = "wire".to_owned();
    let edits = BTreeMap::from([(name.clone(), (&name, Layout::Width(Box::new(applied))))]);
    let validate = || layout::validate(&before, &after, &BTreeMap::new(), &edits);
    validate()?;
    let wrong = staged.replace("2 - 1;", "2 - 2;");
    assert_ne!(wrong, staged);
    fs::write(&checked_file, wrong)?;
    ensure!(validate().is_err(), "changed literal arithmetic");
    fs::write(&checked_file, &staged)?;
    for file in [before.join("wire.reach"), after.join("wire.reach")] {
        let rows = fs::read_to_string(&file)?;
        for (from, to) in [
            ("::saturating_sub", "::wrapping_sub"),
            ("::N\tN", "::M\tN"),
            ("Bound::VALUE", "Bound::WRONG"),
            ("<2> as", "<7> as"),
        ] {
            let altered = rows.replace(from, to);
            if rows != altered {
                fs::write(&file, altered)?;
                ensure!(validate().is_err(), "accepted {from} changed to {to}");
                fs::write(&file, &rows)?;
            }
        }
    }
    validate()?;
    // A previously unseen positive width remains legal in the original
    // library, and both zero and that width fail in the projected one.
    for (tag, package) in [("open", &standalone["wire"]), ("closed", &graph["wire"])] {
        let lib = base.join(format!("lib{tag}.rlib"));
        ensure!(
            Command::new("rustc")
                .args(["--edition=2024", "--crate-name=wire", "--crate-type=rlib", "-O"])
                .arg(package.src.join("lib.rs"))
                .arg("-o")
                .arg(&lib)
                .status()?
                .success(),
            "rustc wire"
        );
        let caller = base.join("caller.rs");
        for n in [0, 1, 43] {
            fs::write(
                &caller,
                format!("fn main(){{ use wire::Index; println!(\"{{}}\",wire::Sliding::<{n}>(7).count()); }}"),
            )?;
            let out = Command::new("rustc")
                .args(["--edition=2024", "-O", "--extern"])
                .arg(format!("wire={}", lib.display()))
                .arg(&caller)
                .arg("-o")
                .arg(base.join("caller"))
                .output()?;
            let errors = String::from_utf8(out.stderr)?;
            if n == 1 || (tag == "open" && n == 43) {
                ensure!(out.status.success(), "{errors}");
            } else {
                ensure!(
                    !out.status.success() && errors.contains(if tag == "open" { "E0080" } else { "E0599" }),
                    "{errors}"
                );
            }
        }
    }
    projection["widths"]["wire"]["validated"] = json!(true);
    let root = if strict { crate::staging::workspace()?.0 } else { base.to_path_buf() };
    let resolver = Resolver::new(&graph)?;
    let mut labels = BTreeMap::new();
    let names = ["wire", "bridge"];
    for name in names {
        let (label, _) = crate::emit::generate(&root, name, &graph[name], &labels, &resolver)?;
        labels.insert(name.into(), label);
    }
    let saved = labels.clone();
    let units = names.map(str::to_owned);
    let client = base.join("external.rs");
    let prepare = |current: &mut BTreeMap<String, String>| {
        client::specialize(&root, &standalone, &units, &projection, current, &client)
    };
    fs::write(&client, WINDOW_CLIENT.replace("Sliding<9>", "Sliding<0>"))?;
    let failure = prepare(&mut labels).unwrap_err();
    ensure!(format!("{failure:#}").contains("zero-width"), "{failure:#}");
    assert_eq!(saved, labels);
    fs::write(&client, WINDOW_CLIENT.replace("Sliding<9>", "Sliding<43>"))?;
    let projection = prepare(&mut labels)?.context("missing predecessor evidence")?;
    let evidence = projection.evidence;
    assert_eq!(evidence["providers"]["wire"]["added"], json!([43]));
    assert_eq!(evidence["providers"]["wire"]["used"], json!([1, 2, 43]));
    assert_eq!(evidence["captured_labels"], json!(saved));
    assert_eq!(evidence["labels"], json!(labels));
    for id in names {
        assert_ne!(saved[id], labels[id]);
        let path = root.join(saved[id].trim_start_matches("//"));
        assert_eq!(crate::emit::hash(&path)?, saved[id].split('/').nth(3).unwrap());
    }
    let source = |map: &BTreeMap<String, String>| root.join(map["wire"].trim_start_matches("//")).join("src/slider.rs");
    assert!(!fs::read_to_string(source(&saved))?.contains("43 - 1;"));
    assert!(fs::read_to_string(source(&labels))?.contains("43 - 1;"));
    let replay = Resolver::new(&projection.graph)?;
    for id in &names {
        let (regenerated, _) = crate::emit::generate(&root, id, &projection.graph[*id], &labels, &replay)?;
        assert_eq!(regenerated, labels[*id], "regeneration lost the client-only widths");
    }
    assert!(!fs::read_to_string(standalone["wire"].src.join("slider.rs"))?.contains("43 - 1;"));
    if strict {
        let units = names.iter().map(|&n| (n.to_owned(), &standalone[n], labels[n].as_str())).collect::<Vec<_>>();
        let options = crate::compare::Options {
            application: Some(base.to_owned()),
            client_widths: Some(evidence),
            ..Default::default()
        };
        crate::compare::run_units(&root, &units, &client, options, base, &replay)?;
    }
    Ok(())
}
#[test]
fn predecessor_preserves_positive_callers_and_diagnoses_zero() -> Result<()> {
    predecessor_case(false)
}
#[test]
#[ignore = "requires installed Rattle and Bazel"]
fn strict_predecessor() -> Result<()> {
    predecessor_case(true)
}
