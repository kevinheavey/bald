use super::*;
use crate::{emit, graph::Graph};

const SOURCE: &str = r#"
#![deny(warnings)]
enum Sequence<'z,U:?Sized> { First(&'z U), Pair { first:&'z U, other:&'z U } }
impl<S:?Sized> Sequence<'_,S> {
    fn attempt<D: Copy,T>(self,dirs:impl IntoIterator<Item=D>,mut check:impl FnMut(D,&S)->Option<T>)->Option<T>{
        let mut it=dirs.into_iter();
        match self{
            Self::First(name)=>it.find_map(|d|check(d,name)),
            Self::Pair{first,other}=>it.find_map(|d|check(d,first).or_else(||check(d,other))),
        }
    }
}
// λ
fn drive<Q:?Sized,D:Copy,T>(dirs:impl IntoIterator<Item=D>,a:&Q,b:Option<&Q>,cb:impl FnMut(D,&Q)->Option<T>)->Option<T>{
    let names=match b{Some(second)=>Sequence::Pair{first:a,other:second},None=>Sequence::First(a)};
    names.attempt(dirs,cb)
}
pub fn ascii(a:&str,b:Option<&str>,f:impl FnMut(u8,&str)->Option<u8>)->Option<u8>{
    drive([1u8,2],a,b,f)
}
pub fn unix(a:&std::ffi::OsStr,b:Option<&std::ffi::OsStr>,f:impl FnMut(u8,&std::ffi::OsStr)->Option<u8>)->Option<u8>{
    drive([1u8,2],a,b,f)
}
"#;

fn graph(root: &Path, text: &str) -> Result<Graph> {
    let src = root.join("attempts/src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), text)?;
    Ok(Graph::from([("attempts".into(), Package { src, edition: "2024".into(), ..Default::default() })]))
}

fn translate(root: &Path, text: &str) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph(tmp.path(), text)?;
    let p = &g["attempts"];
    let r = Resolver::new(&g)?;
    let (_, edits) = emit::generate(root, "attempts", p, &BTreeMap::new(), &r)?;
    let report =
        edits.iter().find(|e| e["rule"] == "specialize private borrowed enum").context("missing specialization")?;
    assert_eq!(report["sites"].as_object().unwrap().len(), 2);
    for level in report["comparisons"].as_array().unwrap() {
        for entry in level["implementations"].as_array().unwrap() {
            for tag in ["str", "os"] {
                assert_eq!(entry["body_fingerprints"][tag].as_object().unwrap().len(), 5);
                assert_eq!(entry["size_alignment"][tag], json!([32, 8]));
            }
        }
    }
    Ok(())
}

#[test]
fn independent_type_names_and_nested_callbacks() -> Result<()> {
    translate(tempfile::tempdir()?.path(), SOURCE)
}

#[test]
fn rejects_changed_callbacks_and_incomplete_evidence() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph(tmp.path(), SOURCE)?;
    let p = &g["attempts"];
    let r = Resolver::new(&g)?;
    let rows = r.discover("attempts", p, &p.src)?;
    let plan = source::plan(&p.src, SOURCE, &rows)?.context("missing test plan")?;
    let spec = format!("--bald-family={},{},{}", plan.fun, plan.data, plan.param);
    let inspect = |input: &str| -> Result<String> {
        fs::write(p.src.join("lib.rs"), input)?;
        r.body_fingerprints("attempts", p, &p.src, false, false, (0, &spec))
    };
    let valid = inspect(&plan.control)?;
    split(&p.src, &plan, &valid)?;
    for row in ["family_layout", "family_body", "family_route", "family_add", "family_remove"] {
        let partial = valid.split_inclusive('\n').filter(|s| !s.starts_with(row)).collect::<String>();
        assert!(split(&p.src, &plan, &partial).is_err(), "{row}");
        let first = valid.split_inclusive('\n').find(|s| s.starts_with(row)).unwrap();
        assert!(split(&p.src, &plan, &valid.replacen(first, "", 1)).is_err(), "lost one {row}");
        assert!(split(&p.src, &plan, &valid.replacen(first, &first.repeat(2), 1)).is_err(), "repeated one {row}");
    }
    let tail = &plan.control[SOURCE.len()..];
    for (a, b) in [("check(d,other)", "check(d,first)"), ("first:a,other:second", "first:second,other:a")] {
        assert!(tail.contains(a));
        let wrong = inspect(&format!("{SOURCE}{}", tail.replacen(a, b, 1)))?;
        assert!(split(&p.src, &plan, &wrong).is_err(), "{a}");
    }
    Ok(())
}

#[test]
fn rejects_observable_nominal_type() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let text = SOURCE.replace("names.attempt", "let _=std::any::type_name_of_val(&names); names.attempt");
    let g = graph(tmp.path(), &text)?;
    let p = &g["attempts"];
    let r = Resolver::new(&g)?;
    let rows = r.discover("attempts", p, &p.src)?;
    let plan = source::plan(&p.src, &text, &rows)?.context("expected a candidate")?;
    let spec = format!("--bald-family={},{},{}", plan.fun, plan.data, plan.param);
    fs::write(p.src.join("lib.rs"), &plan.control)?;
    let raw = r.body_fingerprints("attempts", p, &p.src, false, false, (0, &spec))?;
    let reason = split(&p.src, &plan, &raw).unwrap_err().to_string();
    assert!(reason.contains("type_name_of_val"), "{reason}");
    Ok(())
}

#[test]
fn slices_paths_and_repeated_calls() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let text = SOURCE
        .replace("&str", "&[u8]")
        .replace("std::ffi::OsStr", "std::path::Path")
        .replace("drive([1u8,2],a,b,f)", "if b.is_some(){drive([1u8,2],a,b,f)}else{drive([3u8,4],a,b,f)}");
    let g = graph(tmp.path(), &text)?;
    let p = &g["attempts"];
    let r = Resolver::new(&g)?;
    let rows = r.discover("attempts", p, &p.src)?;
    let edit = apply(&p.src, "attempts", p, &r, &rows)?.context("expected concrete slices and paths")?;
    let sites = edit["sites"].as_object().unwrap();
    for name in ["bytes", "path"] {
        assert_eq!(sites.values().filter(|v| **v == name).count(), 2);
    }
    Ok(())
}

#[test]
fn declines_exported_mutable_and_unknown_calls() -> Result<()> {
    let root = tempfile::tempdir()?;
    let file = root.path().join("lib.rs");
    for (old, new) in [
        ("enum Sequence", "pub enum Sequence"),
        ("fn drive", "pub fn drive"),
        ("&'z U", "&'z mut U"),
        ("first:&'z U", "first:&'z str"),
        ("fn attempt", "unsafe fn attempt"),
    ] {
        let changed = SOURCE.replacen(old, new, 1);
        fs::write(&file, &changed)?;
        let name = changed.find("drive<").unwrap();
        let call = changed.find("drive([").unwrap();
        let rows = format!("family_call\t{}:{name}\t{}:{call}\t0\tstr\n", file.display(), file.display());
        assert!(source::plan(root.path(), &changed, &rows)?.is_none(), "{old}");
    }
    assert!(source::plan(root.path(), SOURCE, "")?.is_none());
    Ok(())
}

#[test]
fn rejects_hidden_items_cfg_changes_and_indirect_uses() -> Result<()> {
    for (edit, expected) in
        [("let _=line!();", "unsupported type use"), ("static FLAG:bool=false; let _=FLAG;", "unsupported type use")]
    {
        let text = SOURCE.replace("let names=", &format!("{edit}let names="));
        let tmp = tempfile::tempdir()?;
        let g = graph(tmp.path(), &text)?;
        let p = &g["attempts"];
        let r = Resolver::new(&g)?;
        let rows = r.discover("attempts", p, &p.src)?;
        assert!(source::plan(&p.src, &text, &rows).unwrap_err().to_string().contains(expected));
    }
    for suffix in [
        "#[cfg(test)] pub fn extra(){let _=drive([1u8],\"a\",None,|_,_|Some(3));}",
        "pub fn extra(){let alias=drive;let _=alias([1u8],\"a\",None,|_:u8,_:&str|Some(3));}",
    ] {
        let tmp = tempfile::tempdir()?;
        let g = graph(tmp.path(), &format!("{SOURCE}{suffix}"))?;
        let p = &g["attempts"];
        let r = Resolver::new(&g)?;
        let rows = r.discover("attempts", p, &p.src)?;
        assert!(apply(&p.src, "attempts", p, &r, &rows).is_err());
    }
    Ok(())
}

fn search(root: &Path, runtime: bool) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    // Isolate the real search API from the independent Wasm argument parser
    // and its parallel dependencies. The application audit retains both.
    let original = fs::read_to_string(repo.join("crates/bald-input-selection/src/lib.rs"))?;
    assert_eq!(original.matches("pub mod wasm;").count(), 1);
    let text = original.replace("pub mod wasm;", "");
    let name = "bald-input-selection";
    let mut g = graph(tmp.path(), &text)?;
    let entry = g.remove("attempts").unwrap();
    g.insert(name.into(), entry);
    let p = &g[name];
    let r = Resolver::new(&g)?;
    let (label, edits) = emit::generate(root, name, p, &BTreeMap::new(), &r)?;
    for rule in ["specialize private borrowed enum", "collect borrowed OS strings"] {
        assert!(edits.iter().any(|e| e["rule"] == rule), "{rule}");
    }
    let generated = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert_eq!(generated.matches("mod __bald_borrow_").count(), 2);
    assert!(!generated.contains("?Sized"));
    assert!(generated.contains("OsString::__rt_join("));
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, text);
    if runtime {
        let client = Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/reach/input_selection.rs");
        crate::compare::run_units(
            root,
            &[(crate::graph::ident(name), p, &label)],
            &client,
            Default::default(),
            tmp.path(),
            &r,
        )?;
    }
    Ok(())
}

#[test]
fn real_search_composes_with_os_collection() -> Result<()> {
    search(tempfile::tempdir()?.path(), false)
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn strict_search_runtime() -> Result<()> {
    search(&crate::staging::workspace()?.0, true)
}
