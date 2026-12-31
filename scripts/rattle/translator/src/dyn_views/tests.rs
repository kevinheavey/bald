use super::*;
use crate::graph::Graph;
use std::process::Command;

fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<Vec<Value>> {
    let records = r.discover(id, p, src)?;
    let mut changes = as_refs(src, id, p, r, &records)?;
    if candidate(&records) {
        changes.extend(dereferences(src, id, p, r, src)?);
    }
    Ok(changes)
}

const SAMPLE: &str = include_str!("../../fixtures/reach/dyn_deref.rs");

#[test]
fn resolution_and_refusals() -> Result<()> {
    let graph = Graph::new();
    let resolver = Resolver::new(&graph)?;
    let dir = tempfile::tempdir()?;
    let src = dir.path();
    let file = src.join("lib.rs");
    let pkg = Package { src: src.to_owned(), edition: "2024".into(), ..Default::default() };
    let adapt = |source: &str| -> Result<_> {
        fs::write(&file, source)?;
        let changes = apply(src, "sample", &pkg, &resolver)?;
        Ok((changes, fs::read_to_string(&file)?))
    };
    let (changes, output) = adapt(SAMPLE)?;
    assert_eq!(changes.len(), 2);
    assert!(output.contains("::core::ops::DerefUnsized<") && output.contains("::core::ops::DerefUnsizedMut<"));
    assert!(output.ends_with(SAMPLE.split_once("pub fn view(").unwrap().1));
    assert!(!output.contains("Self::Target"));
    let (single, _) = SAMPLE.split_once("impl DerefMut for Owner").unwrap();
    let input = single.replace(" + 'static", "") + "fn fresh<'__bald_view>(r:&'__bald_view u8){}";
    let (changes, output) = adapt(&input)?;
    assert_eq!(changes.len(), 1);
    assert!(output.contains("type Ref = &'__bald_view_ (dyn Register + Send + Sync + 'static);"));
    let shadow = single.replace(
        "use core::ops::{Deref as View, DerefMut};",
        "trait View { type Target: ?Sized; fn deref(&self) -> &Self::Target; }",
    );
    assert_eq!(adapt(&shadow)?, (vec![], shadow));
    let reject = |input: &str, why: &str| -> Result<()> {
        let err = adapt(input).unwrap_err();
        ensure!(format!("{err:#}").contains(why), "expected {why}, got {err:#}");
        Ok(())
    };
    for call in ["o.deref()", "o.deref_mut()", "<Owner as View>::deref", "DerefMut::deref_mut(&mut o)"] {
        reject(&format!("{SAMPLE}\nfn direct(mut o:Owner){{let _ = {call};}}"), "explicit call")?;
    }
    reject(&format!("{SAMPLE}\n#[cfg(test)] fn direct(o:Owner){{let _ = o.deref();}}"), "explicit call")?;
    reject(&single.replace("impl View", "#[cfg(not(test))] impl View"), "differ in test mode")?;
    reject(&single.replace("&self.0", "let x:&Self::Target=&self.0; x"), "associated type use")?;
    fs::write(src.join("module.rs"), single)?;
    reject("#[path=\"module.rs\"] mod a; #[path=\"module.rs\"] mod b;", "ambiguous dereference owner")?;
    Ok(())
}

const VIEWS: &str = include_str!("../../fixtures/reach/dyn_as_ref.rs");
const PATHS: &str = include_str!("../../fixtures/reach/unsized_path.rs");

#[test]
fn replay_saved_dereferences_and_identity() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    fs::create_dir(&src)?;
    let name = "replay";
    let p = Package { src: src.clone(), package_id: "fixture@1".into(), edition: "2024".into(), ..Default::default() };
    let identity = "pub fn has<T:std::error::Error+'static>(e:&(dyn std::error::Error+'static))->bool{e.is::<T>()}";
    fs::write(src.join("lib.rs"), format!("mod paths;\n{identity}\n"))?;
    fs::write(src.join("paths.rs"), PATHS)?;
    fs::write(src.join("side.txt"), b"original")?;
    let (label, _) = crate::emit::generate(tmp.path(), name, &p, &BTreeMap::new(), &r)?;
    let root = tmp.path().join(label.trim_start_matches("//"));
    let target = root.join("src");
    let reference = root.join("rust-reference/src");
    let control = root.join(CONTROL);
    let evidence: Value = serde_json::from_slice(&fs::read(&control)?)?;
    let reopen = || crate::identity::rust_control(&target, name, &p, &r);
    let actual = reopen()?.context("did not recover the generated Rust input")?;
    let rust = actual.path().join("src");
    assert_eq!(crate::emit::hash(&rust)?, crate::emit::hash(&reference)?);
    assert_eq!(fs::read_to_string(rust.join("paths.rs"))?, PATHS);
    assert!(fs::read_to_string(target.join("paths.rs"))?.contains("DerefUnsized"));
    assert!(fs::read_to_string(target.join("lib.rs"))?.contains("::core::any::NotGeneric"));
    assert!(fs::read_to_string(rust.join("lib.rs"))?.contains("Sized as NotGeneric"));
    for test in [false, true] {
        r.check_lints(name, &p, &rust, test)?;
    }
    let mut wrong = p.clone();
    wrong.package_id.push('2');
    assert!(crate::identity::rust_control(&target, name, &wrong, &r).is_err());
    for tree in [&src, &reference, &target] {
        fs::write(tree.join("side.txt"), b"edited")?;
        assert!(reopen().is_err(), "used changed file in {}", tree.display());
        fs::write(tree.join("side.txt"), b"original")?;
    }
    // Forging the matching input hash and all recorded per-edit hashes
    // must still fail when lowering no longer reproduces the target tree.
    fs::write(reference.join("side.txt"), b"edited")?;
    let mut stale = evidence.clone();
    let hash = crate::emit::hash(&reference)?;
    stale["rust_sha256"] = json!(hash);
    for edit in stale["edits"].as_array_mut().unwrap() {
        edit["rust_reference_sha256"] = json!(hash);
    }
    crate::save_json(&control, &stale)?;
    let err = reopen().unwrap_err();
    ensure!(format!("{err:#}").contains("Rust dereference replay differs"), "{err:#}");
    fs::write(reference.join("side.txt"), b"original")?;
    let mut edited = evidence.clone();
    edited["edits"][0]["owner"] = json!("Other");
    crate::save_json(&control, &edited)?;
    assert!(reopen().is_err());
    crate::save_json(&control, &evidence)?;
    assert!(reopen()?.is_some());
    assert_eq!(label, format!("//bald_translated/{}/{name}", crate::emit::hash(&root)?));
    Ok(())
}

#[test]
fn named_forms_follow_definitions_and_reject_other_uses() -> Result<()> {
    let graph = Graph::new();
    let resolver = Resolver::new(&graph)?;
    let dir = tempfile::tempdir()?;
    let src = dir.path();
    let file = src.join("lib.rs");
    let pkg = Package { src: src.to_owned(), edition: "2024".into(), ..Default::default() };
    let adapt = |source: &str| -> Result<_> {
        fs::write(&file, source)?;
        let changes = apply(src, "sample", &pkg, &resolver)?;
        Ok((changes, fs::read_to_string(&file)?))
    };
    let (changes, output) = adapt(PATHS)?;
    assert_eq!(changes.len(), 2);
    for (form, alias) in [("Path", "Borrowed"), ("OsStr", "std::ffi::OsStr")] {
        assert!(changes.iter().any(|c| c["form"] == form && c["target"] == alias && c["mutable"] == false));
        assert!(output.contains(&format!("type Ref = &'__bald_view {alias};")));
    }
    assert!(output.ends_with(PATHS.split_once("pub fn path(").unwrap().1));
    let local = "struct Path; struct X(Path); impl core::ops::Deref for X { type Target=Path; fn deref(&self)->&Path{&self.0} }";
    assert_eq!(adapt(local)?, (vec![], local.to_owned()));
    let fake = "trait View { type Target: ?Sized; fn deref(&self) -> &Self::Target; } struct X(std::path::PathBuf); impl View for X { type Target=std::path::Path; fn deref(&self)->&Self::Target{&self.0} }";
    assert_eq!(adapt(fake)?, (vec![], fake.to_owned()));
    let reject = |input: &str, why: &str| -> Result<()> {
        let err = adapt(input).unwrap_err();
        ensure!(format!("{err:#}").contains(why), "expected {why}, got {err:#}");
        Ok(())
    };
    reject(&format!("{PATHS}\n#[cfg(test)] fn direct(f:&FileName){{let _=f.deref();}}"), "explicit call")?;
    reject(
        &format!(
            "{PATHS}\nimpl core::ops::DerefMut for FileName {{ fn deref_mut(&mut self) -> &mut Self::Target {{ &mut self.0 }} }}"
        ),
        "mutable Path",
    )?;
    reject(&PATHS.replace("&self.0\n", "let p:&Self::Target=&self.0; p\n"), "associated type use")?;
    reject(&PATHS.replace("Path {\n        &self.0", "Path { &self.0"), "separate line")?;
    let base = PATHS.split_once("pub struct Word").unwrap().0;
    reject(&base.replace("impl View", "#[cfg(not(test))] impl View"), "differ in test mode")?;
    Ok(())
}

#[test]
fn as_ref_respects_method_selection() -> Result<()> {
    let graph = Graph::new();
    let resolver = Resolver::new(&graph)?;
    let dir = tempfile::tempdir()?;
    let src = dir.path();
    let file = src.join("lib.rs");
    let pkg = Package { src: src.to_owned(), edition: "2024".into(), ..Default::default() };
    let adapt = |source: &str| -> Result<_> {
        fs::write(&file, source)?;
        let changes = apply(src, "sample", &pkg, &resolver)?;
        Ok((changes, fs::read_to_string(&file)?))
    };
    let (changes, output) = adapt(VIEWS)?;
    assert_eq!(changes.len(), 2);
    assert_eq!(output.matches("pub fn as_ref").count(), 1);
    assert_eq!(output.matches("fn __bald_borrow").count(), 3);
    assert!(output.contains("&self.0") && output.contains("&self.1"));
    let (head, _) = VIEWS.split_once("#[inline(never)]").unwrap();
    let shadow =
        head.replace("use core::convert::AsRef as Borrow;", "trait Borrow<T:?Sized> { fn as_ref(&self) -> &T; }");
    assert_eq!(adapt(&shadow)?, (vec![], shadow));
    let reject = |input: &str, why: &str| -> Result<()> {
        let err = adapt(input).unwrap_err();
        ensure!(format!("{err:#}").contains(why), "expected {why}, got {err:#}");
        Ok(())
    };
    reject(&format!("{VIEWS} impl AsRef<u8> for Pair {{fn as_ref(&self)->&u8{{&self.0}}}}"), "mixed dyn")?;
    reject(&format!("{VIEWS} fn direct(){{let _ = <Pair as AsRef<dyn Read>>::as_ref;}}"), "explicit AsRef")?;
    reject(
        &format!(
            "{VIEWS} fn uses_generic(){{fn receive<T: AsRef<dyn Read>>(_: T){{}}
        receive(Pair(1,2));}}"
        ),
        "rechecking dyn AsRef callers",
    )?;
    reject(&head.replace("impl Borrow<dyn Read>", "#[cfg(test)] impl Borrow<dyn Read>"), "differ in test mode")?;
    reject(&format!("{VIEWS} struct __BaldDynViewForPair;"), "name collision")?;
    Ok(())
}

#[test]
#[ignore = "requires a configured Rattle workspace"]
fn views_and_identity_on_both_compilers() -> Result<()> {
    let graph = Graph::new();
    let resolver = Resolver::new(&graph)?;
    let dir = tempfile::tempdir()?;
    let src = dir.path().join("src");
    fs::create_dir(&src)?;
    let file = src.join("lib.rs");
    let input = format!("{SAMPLE}\nmod views;\nmod keys;\nmod paths;\n");
    let keys = include_str!("../../fixtures/reach/identity.rs");
    fs::write(src.join("keys.rs"), keys)?;
    fs::write(src.join("paths.rs"), PATHS)?;
    fs::write(&file, &input)?;
    fs::write(src.join("views.rs"), VIEWS)?;
    let test = dir.path().join("native");
    ensure!(
        Command::new("rustc")
            .args(["--test", "--edition=2024", "-O"])
            .arg(&file)
            .arg("-o")
            .arg(&test)
            .status()?
            .success(),
        "building original"
    );
    let native = Command::new(test).output()?;
    ensure!(native.status.success() && String::from_utf8(native.stdout)?.contains("4 passed"), "native tests failed");
    let p = Package { src, edition: "2024".into(), test: true, ..Default::default() };
    let (workspace, _) = crate::staging::workspace()?;
    let (label, changes) = crate::emit::generate(&workspace, "dyn_views", &p, &BTreeMap::new(), &resolver)?;
    assert_eq!(changes.iter().filter(|c| c["rule"] == "dyn dereference").count(), 2);
    let root = workspace.join(label.trim_start_matches("//"));
    let reference = root.join("rust-reference/src");
    let hash = crate::emit::hash(&reference)?;
    assert_eq!(
        changes
            .iter()
            .filter(|c| c["rule"] == "standard unsized dereference" && c["rust_reference_sha256"] == hash)
            .count(),
        2
    );
    assert_eq!(fs::read_to_string(reference.join("paths.rs"))?, PATHS);
    assert_eq!(fs::read_to_string(p.src.join("paths.rs"))?, PATHS);
    assert_eq!(changes.iter().filter(|c| c["rule"] == "dyn AsRef").count(), 2);
    assert_eq!(changes.iter().filter(|c| c["rule"] == "type identity").count(), 5);
    assert_eq!(fs::read_to_string(p.src.join("keys.rs"))?, keys);
    assert_eq!(fs::read_to_string(file)?, input);
    assert_eq!(fs::read_to_string(p.src.join("views.rs"))?, VIEWS);
    ensure!(
        Command::new("bazel")
            .current_dir(&workspace)
            .args(["test", "--jobs=2", "--test_output=all", &format!("{label}:check")])
            .status()?
            .success(),
        "Rattle test failed"
    );
    let log = fs::read_to_string(
        workspace.join("bazel-testlogs").join(label.trim_start_matches("//")).join("check/test.log"),
    )?;
    ensure!(
        log.contains("dyn_views::same_owner")
            && log.contains("views::client::choose_view")
            && log.contains("keys::identity_not_size")
            && log.contains("paths::client::borrowed_bytes")
            && log.contains("4 passed, 0 failed"),
        "expected all four Rattle tests, got {log}"
    );
    Ok(())
}
