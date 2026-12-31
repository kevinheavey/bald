use super::*;
use crate::graph::Graph;

fn check(main: &str, body: &str) -> Result<(String, Vec<Value>)> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let src = root.join("src");
    fs::create_dir_all(src.join("files"))?;
    fs::write(src.join("lib.rs"), main)?;
    fs::write(src.join("files/data.rs"), body)?;
    let pkg = Package { src: src.clone(), edition: "2024".into(), ..Default::default() };
    let g = Graph::from([("module_trial".into(), pkg)]);
    let r = Resolver::new(&g)?;
    let edits = stage(&src, "module_trial", &g["module_trial"], &r)?;
    Ok((fs::read_to_string(src.join("lib.rs"))?, edits))
}

const CALLER: &str = r#"
pub fn project(i:i64)->i64{
    #[path = "files/data.rs"]
    mod local;
    local::Cell(i).get()
}
pub struct Outer;
impl Outer {
    pub fn helper()->i64 { project(-4) }
}
"#;
const BODY: &str = r#"
pub(super) struct Cell(pub(super) i64);
impl Cell {
    #[inline(always)]
    pub(super) fn get(self)->i64 { self.0.wrapping_add(1) }
}
"#;

#[test]
fn compiled_file_and_methods_keep_their_identities() -> Result<()> {
    let (code, edits) = check(CALLER, BODY)?;
    assert_eq!(edits.len(), 1);
    assert_eq!(edits[0]["input"], "files/data.rs");
    assert!(code.contains(BODY) && !code.contains("#[path") && code.contains("mod local {"));
    let (code, edits) = check(
        &format!("#[cfg(any())]{CALLER}")
            .replace("pub struct Outer", "#[cfg(any())] pub struct Outer")
            .replace("impl Outer", "#[cfg(any())] impl Outer"),
        BODY,
    )?;
    assert!(edits.is_empty() && code.contains("#[path"));
    Ok(())
}

#[test]
fn tracked_or_conditional_local_module_is_not_moved() {
    for (main, body, why) in [
        (CALLER.to_owned(), BODY.replace("self.0.wrapping_add(1)", "i64::from(line!())"), "location-dependent"),
        (
            CALLER.replace("    #[path", "    #[cfg(test)]\n    #[path").replace("    local::Cell(i).get()", "    i"),
            BODY.to_owned(),
            "differs under cfg(test)",
        ),
        (CALLER.to_owned(), BODY.replace("#[inline(always)]", "#[track_caller]"), "location-dependent"),
    ] {
        let err = check(&main, &body).unwrap_err();
        assert!(format!("{err:#}").contains(why), "{err:#}");
    }
}

#[test]
fn expansion_can_lose_only_the_resolved_attribute() -> Result<()> {
    let input = "#[path = \"file.rs\"]\nmod m {\n    pub const C:u8=1;\n}\n";
    let after = input.split_once('\n').unwrap().1;
    let compare = |s: &str| expansion(input, s, BTreeSet::from([("file.rs".into(), "m".into())]));
    compare(after)?;
    for modified in [after.replace("C:", "D:"), after.replace("m {", "n {"), after.replace("1;", "2;"), input.into()] {
        assert!(compare(&modified).is_err());
    }
    Ok(())
}
