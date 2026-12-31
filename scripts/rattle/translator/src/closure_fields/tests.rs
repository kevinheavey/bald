use super::*;
use crate::{emit, graph::Graph, projection};

const INPUT: &str = r#"
#![deny(warnings)]
pub struct Choices<'a> {
    pub selected: &'a (dyn Fn(u32) -> u32 + Sync),
    pub other: &'a (dyn Fn(u32) -> u32 + Sync),
    pub serial: &'a dyn Fn(u32) -> u32,
}
fn parallel(f: impl Fn(u32) -> u32 + Sync + Send, n: u32) -> u32 { f(f(n)) }
pub fn evaluate(c: &Choices<'_>, mask: u32, n: u32) -> u32 {
    let v = parallel(|i| (c.selected)(i ^ mask), n);
    (c.serial)(v)
}
"#;

fn graph(root: &Path, source: &str) -> Result<Graph> {
    let src = root.join("inputs/src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), source)?;
    Ok(Graph::from([("choices".into(), Package { src, edition: "2024".into(), ..Default::default() })]))
}

fn translate(root: &Path, strict: bool) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let out = tmp.path();
    let g = graph(out, INPUT)?;
    let r = Resolver::new(&g)?;
    let p = &g["choices"];
    let (label, edits) = emit::generate(root, "choices", p, &BTreeMap::new(), &r)?;
    let edit = edits.iter().find(|e| e["rule"] == "disjoint callback captures").context("missing callback")?;
    assert_eq!(edit["edits"].as_array().unwrap().len(), 1);
    assert_eq!(edit["edits"][0]["field"], "c.selected");
    assert_eq!(edit["comparisons"].as_array().unwrap().len(), 2);
    let file = root.join(label.trim_start_matches("//")).join("src/lib.rs");
    let staged = fs::read_to_string(file)?;
    assert_eq!(
        staged,
        INPUT.replace(
            "|i| (c.selected)(i ^ mask)",
            "{ let __bald_callback = &*c.selected; |i| (__bald_callback)(i ^ mask) }"
        )
    );
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, INPUT);
    if strict {
        let client = out.join("client.rs");
        fs::write(
            &client,
            r#"
fn main() {
    let x=13u32;
    let first=|i: u32| i.wrapping_add(x);
    let second=|i: u32| i.rotate_left(7);
    let serial=|i: u32| i ^ 0xbeef;
    let c=choices::Choices{selected:&first, other:&second, serial:&serial};
    for n in [0u32, 17, 4096, u32::MAX] {
        let result=choices::evaluate(&c, 5, n);
        assert_eq!(result, serial(first(first(n ^ 5) ^ 5)));
        println!("{}",result);
    }
}
"#,
        )?;
        crate::compare::run_units(root, &[("choices".into(), p, &label)], &client, Default::default(), out, &r)?;
    }
    Ok(())
}

#[test]
fn shared_field_preserves_typed_capture() -> Result<()> {
    translate(tempfile::tempdir()?.path(), false)
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn callback_with_non_sync_sibling() -> Result<()> {
    translate(&crate::staging::workspace()?.0, true)
}

#[test]
fn require_actual_projection_and_sync_argument() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph(tmp.path(), INPUT)?;
    let p = &g["choices"];
    let r = Resolver::new(&g)?;
    let file = p.src.join("lib.rs");
    for source in [
        INPUT.replace("+ Sync + Send", "+ Send"),
        // A move closure captures the outer reference. Make the parent
        // Sync for this control so rustc accepts the original call.
        INPUT
            .replace("serial: &'a dyn Fn(u32) -> u32", "serial: &'a (dyn Fn(u32) -> u32 + Sync)")
            .replace("|i| (c.selected)", "move |i| (c.selected)"),
        INPUT.replace(" + Sync + Send", "").replace(" + Sync)", ")"),
        INPUT
            .replace("let v = parallel", "let chosen = c.selected; let v = parallel")
            .replace("(c.selected)", "(chosen)"),
        INPUT.replace("i ^ mask", "(c.other)(i ^ mask)"),
        INPUT
            .replace("let v = parallel", "macro_rules! make { () => { |i| (c.selected)(i ^ mask) } } let v = parallel")
            .replace("parallel(|i| (c.selected)(i ^ mask), n)", "parallel(make!(), n)"),
    ] {
        fs::write(&file, &source)?;
        assert!(plan(&p.src, &r.discover("choices", p, &p.src)?)?.is_empty(), "{source}");
    }
    // A different field can have precisely the same type.
    fs::write(&file, INPUT)?;
    let old = r.executable_fingerprints("choices", p, &p.src, false, false, BodyRule::Closure)?;
    fs::write(&file, INPUT.replace("c.selected", "c.other"))?;
    let new = r.executable_fingerprints("choices", p, &p.src, false, false, BodyRule::Closure)?;
    assert!(projection::comparison(&old, &new, &old, &new).is_err());
    Ok(())
}

#[test]
fn reject_collisions_and_different_test_captures() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph(tmp.path(), INPUT)?;
    let p = &g["choices"];
    let r = Resolver::new(&g)?;
    for (source, expected) in [
        (INPUT.replace("let v =", "let __bald_callback = n; let v ="), "reserved callback binding"),
        (
            format!("{INPUT}\n#[cfg(test)] pub fn test_only(c:&Choices<'_>)->u32{{parallel(|n|(c.other)(n),0)}}"),
            "callback captures differ under cfg(test)",
        ),
    ] {
        fs::write(p.src.join("lib.rs"), &source)?;
        let error = emit::generate(tmp.path(), "choices", p, &BTreeMap::new(), &r).unwrap_err();
        ensure!(format!("{error:#}").contains(expected), "{error:#}");
        assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, source);
    }
    Ok(())
}
