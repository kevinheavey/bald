use super::*;
use crate::{emit, graph::Graph};
use std::fs;

const SOURCE: &str = r#"
use core::ops::{Range,Index,IndexMut};
#[derive(Clone,Copy)]
pub struct Portion { pub lower: usize, pub upper: usize }
impl Portion {
    #[inline]
    fn bounds(&self)->Range<usize>{ Range::from(*self) }
}
impl From<Portion> for Range<usize> {
    #[inline]
    fn from(p:Portion)->Range<usize>{ Range{end:p.upper,start:p.lower} }
}
impl Index<Portion> for [u8] {
    type Output=[u8];
    #[inline]
    fn index(&self,k:Portion)->&[u8]{&self[k.bounds()]}
}
impl IndexMut<Portion> for [u8] {
    #[inline(always)]
    fn index_mut(&mut self,k:Portion)->&mut [u8]{&mut self[k.bounds()]}
}
impl Index<Portion> for str {
    type Output=str;
    #[inline]
    fn index(&self,k:Portion)->&str{&self[k.bounds()]}
}
"#;

fn generate(root: &Path, text: &str) -> Result<(String, Vec<Value>)> {
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), text)?;
    let graph = Graph::from([(
        "portions".to_owned(),
        Package { src: src.clone(), edition: "2024".into(), ..Default::default() },
    )]);
    let resolver = Resolver::new(&graph)?;
    let result = emit::generate(root, "portions", &graph["portions"], &BTreeMap::new(), &resolver);
    assert_eq!(fs::read_to_string(src.join("lib.rs"))?, text);
    result
}

#[test]
fn direct_range_and_library_and_test_callers() -> Result<()> {
    let root = tempfile::tempdir()?;
    let code = SOURCE.replace("Range::from(*self)", "self.lower..self.upper")
        + r#"
pub fn pick(buf:&[u8],i:Portion)->&[u8]{ &buf[i] }
#[cfg(test)] pub fn pick_mut(buf:&mut [u8],i:Portion)->&mut [u8]{ &mut buf[i] }
"#;
    let (_, changes) = generate(root.path(), &code)?;
    let report = changes.iter().find(|e| e["rule"] == "borrowed range selectors").unwrap();
    assert_eq!(report["brackets"], json!({"library":1,"tests":2}));
    assert_eq!(report["modules"][0]["selectors"][0]["conversion"], "fields");
    Ok(())
}

#[test]
fn nontrivial_indices_and_explicit_calls_are_rejected() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    for (source, why) in [
        (SOURCE.replace("start:p.lower", "start:p.lower.saturating_add(1)"), "computed range endpoint"),
        (SOURCE.replace("start:p.lower", "start:p.upper"), "two different fields"),
        (SOURCE.replace("Range::from(*self)", "{let value=*self;Range::from(value)}"), "range conversion"),
        (
            SOURCE.replace("k.bounds()", "Portion{lower:k.lower,upper:k.upper}.bounds()"),
            "unexpected selector forwarding",
        ),
        (format!("{SOURCE}\npub fn explicit(x:&[u8],i:Portion)->&[u8]{{Index::index(x,i)}}"), "explicit"),
        (format!("{SOURCE}\n#[cfg(test)] pub fn call(x:&str,i:Portion)->&str{{x.index(i)}}"), "explicit method"),
    ] {
        let err = generate(tmp.path(), &source).unwrap_err();
        assert!(format!("{err:#}").contains(why), "{why}: {err:#}");
    }
    Ok(())
}

const CLIENT: &str = r#"
use portions::Portion;
fn main() {
    let mut bytes = [9u8, 12, 30, 74, 255];
    let middle=Portion{lower:1,upper:3};
    let left=&bytes[middle];
    assert_eq!(left, &[12,30]);
    let right=&mut bytes[middle];
    right[1]=40;
    assert_eq!(bytes[2],40);
    let text="AøZ";
    assert_eq!(&text[middle],"ø");
    assert_eq!(&bytes[Portion{lower:5,upper:5}],&[]);
    println!("ok {}",bytes[2]);
}
"#;

#[test]
fn explicit_calls_across_a_library_boundary_require_review() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), SOURCE)?;
    let rlib = tmp.path().join("libportions.rlib");
    ensure!(
        std::process::Command::new("rustc")
            .args(["--edition=2024", "--crate-name=portions", "--crate-type=lib"])
            .arg(src.join("lib.rs"))
            .arg("-o")
            .arg(&rlib)
            .status()?
            .success(),
        "invalid Rust control"
    );
    let graph = Graph::from([("portions".to_owned(), Package { src, edition: "2024".into(), ..Default::default() })]);
    let resolver = Resolver::new(&graph)?;
    let search = format!("dependency={}", tmp.path().display());
    let externs = [format!("portions={}", rlib.display())];
    let main = tmp.path().join("main.rs");
    fs::write(&main, CLIENT)?;
    resolver.check_selector_client(&externs, &search, &main)?;
    for call in ["core::ops::Index::index(&bytes[..],middle)", "&bytes[..].index(middle)[..]"] {
        let body = CLIENT.replace("use portions", "use core::ops::Index; use portions").replace("&bytes[middle]", call);
        fs::write(&main, body)?;
        let err = resolver.check_selector_client(&externs, &search, &main).unwrap_err();
        ensure!(err.to_string().contains("direct client calls"), "{err:#}");
    }
    Ok(())
}

fn negative_proofs(root: &Path, positive: &Path) -> Result<()> {
    use std::process::Command;
    let original = fs::read_to_string(positive.join("src/lib.rt"))?;
    for (before, after, goal) in [
        (
            "Range{end:p.upper,start:p.lower}",
            "Range{end:p.lower,start:p.upper}",
            "impl-From-Portion-for-Range-usize-from",
        ),
        (
            "::get(self.bounds(), slice)",
            "::get(self.lower..self.lower, slice)",
            "impl-core-slice-SliceIndex-a-u8-for-Portion-get",
        ),
        (
            "::index(self.bounds(), slice)",
            "::index(self.lower..self.lower, slice)",
            "impl-core-slice-SliceIndex-a-u8-for-Portion-index",
        ),
    ] {
        let modified = original.replacen(before, after, 1);
        ensure!(modified != original, "missing negative control for {goal}");
        let tmp = tempfile::Builder::new().prefix("selector_invalid_").tempdir_in(root)?;
        let site = tmp.path().join("portions");
        fs::create_dir_all(site.join("src"))?;
        fs::create_dir_all(site.join("proofs"))?;
        for file in ["BUILD.bazel", "proofs/Lib.antt"] {
            fs::copy(positive.join(file), site.join(file))?;
        }
        fs::write(site.join("src/lib.rt"), modified)?;
        let target = format!("//{}/portions", tmp.path().file_name().unwrap().to_string_lossy());
        let output = Command::new("bazel").current_dir(root).args(["build", "--jobs=1", &target]).output()?;
        let log = String::from_utf8(output.stderr)?;
        let expected = format!("error: `{goal}` has goals that its tactic doesn't prove");
        ensure!(
            output.status.code() == Some(1)
                && log.lines().filter(|s| s.starts_with("error:")).eq([expected.as_str()])
                && log.lines().any(|s| s == "found 1 error"),
            "control for {goal} did not fail its own proof: {log}"
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn strict_selector_and_caller() -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), SOURCE)?;
    let graph = Graph::from([("portions".to_owned(), Package { src, edition: "2024".into(), ..Default::default() })]);
    let resolver = Resolver::new(&graph)?;
    let p = &graph["portions"];
    let (label, _) = emit::generate(&root, "portions", p, &BTreeMap::new(), &resolver)?;
    let client = tmp.path().join("client.rs");
    fs::write(&client, CLIENT)?;
    crate::compare::run_units(
        &root,
        &[("portions".into(), p, &label)],
        &client,
        Default::default(),
        tmp.path(),
        &resolver,
    )?;
    negative_proofs(&root, &root.join(label.trim_start_matches("//")))?;
    Ok(())
}

#[test]
fn shared_exclusive_and_text_use_the_same_conversion() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (label, changes) = generate(tmp.path(), SOURCE)?;
    let selector = changes.iter().find(|c| c["rule"] == "borrowed range selectors").context("no selector report")?;
    let evidence = &selector["modules"][0]["selectors"][0];
    assert_eq!(evidence["start"], "lower");
    assert_eq!(evidence["end"], "upper");
    assert_eq!(evidence["conversion"], "From");
    assert_eq!(evidence["implementations"].as_array().unwrap().len(), 3);
    let stage = tmp.path().join(label.trim_start_matches("//"));
    let target = fs::read_to_string(stage.join("src/lib.rt"))?;
    assert!(target.starts_with("#![dialect(Rust)]"));
    assert!(target.contains("Range::from(*self)"));
    assert!(target.contains("Range{end:p.upper,start:p.lower}"));
    assert_eq!(target.matches("::get(self.bounds(), slice)").count(), 3);
    assert_eq!(target.matches("::index(self.bounds(), slice)").count(), 3);
    assert!(!stage.join("src/lib.rs").exists());
    assert!(stage.join("proofs/Lib.antt").is_file());
    Ok(())
}
