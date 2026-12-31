use super::*;

const RUST: &str = r#"
#[repr(C)] pub struct Job { empty:[u8;0] }
#[repr(C)] pub struct Options { pub count:usize, pub action:Option<unsafe extern "C" fn(u32)->u32> }
#[repr(u32)] pub enum Mode { Slow=0, Fast=7 }
#[repr(C)] pub struct Answer { pub first:u32, pub last:i32 }
extern "C" {
    pub fn execute(job:*mut Job, options:*const Options, mode:Mode) -> Answer;
}
"#;

const C: &str = r#"
struct Job { int value; };
struct Options { unsigned long count; unsigned int (*action)(unsigned int); };
enum Mode { Slow=0, Fast=7 };
struct Answer { unsigned int first; int last; };
extern int optional(void) __attribute__((weak));
int counter;
int other(int value) { return value + 3; }
struct Answer execute(struct Job *job, const struct Options *options, enum Mode mode) {
    int value = job->value + (optional ? optional() : 0);
    counter++;
    return (struct Answer){options->action(options->count), value + mode};
}
"#;

fn extended(dir: &Path) -> Result<Graph> {
    fs::create_dir(dir.join("src"))?;
    fs::write(
        dir.join("Cargo.toml"),
        format!("[workspace]\n[package]\nname={NAME:?}\nversion=\"0.1.0\"\nedition=\"2021\"\n[features]\nother=[]\n"),
    )?;
    fs::write(
        dir.join("src/lib.rs"),
        r#"
#[cfg(feature="other")]
include!(concat!(env!("OUT_DIR"),"/unavailable.rs"));
#[cfg(not(feature="other"))]
include!("selected.rs");
"#,
    )?;
    fs::write(dir.join("src/selected.rs"), RUST)?;
    fs::write(dir.join("code.c"), C)?;
    fs::write(
        dir.join("build.rs"),
        r#"
use std::{process::Command, path::PathBuf};
fn main(){
    let dir = PathBuf::from(std::env::var_os("OUT_DIR").unwrap()).join("nested/objects");
    std::fs::create_dir_all(&dir).unwrap();
    assert!(Command::new("cc").args(["-c","-O2","-fPIC","-gdwarf-4","-fvisibility=hidden","-fno-common","code.c","-o"])
        .arg(dir.join("member.o")).status().unwrap().success());
    assert!(Command::new("ar").current_dir(&dir).args(["crs","libnative.a","member.o"]).status().unwrap().success());
    println!("cargo::rustc-link-lib=static=native");
    println!("cargo::rustc-link-search=native={}",dir.display());
}"#,
    )?;
    graph(dir)
}

#[test]
fn verify_full_signature_of_the_defining_object() -> Result<()> {
    let scratch = tempfile::tempdir()?;
    let dir = scratch.path();
    let graph = extended(dir)?;
    let p = &graph[NAME];
    let r = Resolver::new(&graph)?;
    let (label, changes) = crate::emit::generate(dir, NAME, p, &BTreeMap::new(), &r)?;
    let package = dir.join(label.trim_start_matches("//"));
    let spec: Value = serde_json::from_slice(&fs::read(package.join("native.json"))?)?;
    assert_eq!(spec["inventory"]["relative_search_path"], "nested/objects");
    assert_eq!(spec["inventory"]["data_objects"]["counter"], "member.o");
    assert_eq!(spec["inventory"]["weak_undefined"], json!(["optional"]));
    assert_eq!(spec["type_checks"]["execute"]["source"], "C DWARF and Rust");
    assert_eq!(spec["unbound_functions"], json!(["other"]));
    assert!(changes.iter().any(|v| v["rule"] == "selected binding includes" && v["inactive"] == 1));
    let text = fs::read_to_string(package.join("src/lib.rs"))?;
    assert!(text.contains("unsafe extern \"C\" {") && !text.contains("include!"));
    let archive = p.script.as_ref().unwrap().archive.as_ref().unwrap();
    let data = fs::read(package.join("native.a"))?;
    for (a, b) in [
        ("*const Options", "*mut Options"),
        ("pub count:usize", "pub count:i64"),
        ("fn(u32)->u32", "fn(u32)->i32"),
        ("Fast=7", "Fast=8"),
        ("pub last:i32", "pub last:u32"),
        ("job:*mut Job", "job:usize"),
        ("Job", "Wrong"),
        (", mode:Mode", ""),
    ] {
        assert!(RUST.contains(a));
        fs::write(p.src.join("selected.rs"), RUST.replace(a, b))?;
        let bindings = declarations(archive, &r.imports(NAME, p, &p.src, false)?)?;
        let err = dwarf::check(&data, archive, &bindings).unwrap_err();
        assert!(err.to_string().contains("native signature of execute"), "{a} -> {b}: {err:#}");
    }
    for wrong in ["counter", "optional", "missing"] {
        fs::write(p.src.join("selected.rs"), RUST.replace("execute", wrong))?;
        assert!(declarations(archive, &r.imports(NAME, p, &p.src, false)?).is_err());
    }
    Ok(())
}

#[test]
fn confinement_applies_at_every_search_path_component() -> Result<()> {
    let scratch = tempfile::tempdir()?;
    let root = scratch.path();
    let dir = root.join("out");
    fs::create_dir_all(dir.join("one/two"))?;
    fs::create_dir(root.join("outside"))?;
    std::os::unix::fs::symlink(root.join("outside"), dir.join("one/link"))?;
    std::os::unix::fs::symlink(dir.join("one"), dir.join("alias"))?;
    for invalid in ["one/link", "alias/two", "../outside", "one/../one", "/"] {
        assert!(archive_dir(&dir, Path::new(invalid)).is_err(), "{invalid}");
    }
    assert_eq!(archive_dir(&dir, Path::new("one/two"))?, dir.join("one/two"));
    Ok(())
}
