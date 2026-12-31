use super::*;
use crate::graph::Graph;

fn translate(text: &str) -> Result<(String, Option<Value>)> {
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    fs::create_dir(&src)?;
    let file = src.join("lib.rs");
    fs::write(&file, text)?;
    let package = Package { src: src.clone(), edition: "2024".into(), ..Default::default() };
    let g = Graph::from([("unix_trial".into(), package)]);
    let r = Resolver::new(&g)?;
    let p = &g["unix_trial"];
    let rows = r.discover("unix_trial", p, &src)?;
    let edit = candidate(&rows).then(|| apply(&src, "unix_trial", p, &r, &rows)).transpose()?;
    Ok((fs::read_to_string(file)?, edit))
}

const EXAMPLE: &str = r#"
use std::ffi::{OsStr,OsString};
use std::os::unix::ffi::OsStrExt as Unix;
pub fn shared(bytes:&[u8])->&OsStr {std::os::unix::ffi::OsStrExt::from_bytes(bytes)}
pub fn owned(bytes:Vec<u8>)->OsString {::std::os::unix::ffi::OsStringExt::from_vec(bytes)}
pub fn short(bytes:&[u8])->&OsStr {Unix::from_bytes(bytes)}
pub fn full(bytes:&[u8])->&OsStr {<OsStr as Unix>::from_bytes(bytes)}
pub fn already(bytes:&[u8])->&OsStr {OsStr::from_bytes(bytes)}
"#;

#[test]
fn direct_calls_and_aliases() -> Result<()> {
    let (code, log) = translate(EXAMPLE)?;
    assert_eq!(log.unwrap()["sites"].as_array().unwrap().len(), 4);
    assert!(code.contains("{ use ::std::os::unix::ffi::OsStringExt as _; ::std::ffi::OsString::from_vec(bytes) }"));
    assert!(code.contains("{OsStr::from_bytes(bytes)}"));
    Ok(())
}

#[test]
fn native_borrows_and_vector_allocation_survive() -> Result<()> {
    let (code, _) = translate(EXAMPLE)?;
    let main = r#"
fn main() {
    for length in [0usize,1,2,32,4096] {
        let mut bytes=Vec::with_capacity(length+13);
        for n in 0..length { bytes.push([0xff,0,b'/',b'x'][n%4]); }
        let ptr=bytes.as_ptr();
        let cap=bytes.capacity();
        for s in [shared(&bytes),short(&bytes),full(&bytes),already(&bytes)] {
            assert_eq!(s.as_encoded_bytes(),bytes.as_slice());
            assert_eq!(s.as_encoded_bytes().as_ptr(),ptr);
        }
        let v=owned(bytes).into_encoded_bytes();
        assert_eq!(v.len(),length);
        assert_eq!(v.as_ptr(),ptr);
        assert_eq!(v.capacity(),cap);
    }
}
"#;
    let tmp = tempfile::tempdir()?;
    let source = tmp.path().join("run.rs");
    let program = tmp.path().join("run");
    for body in [EXAMPLE, &code] {
        fs::write(&source, format!("{body}\n{main}"))?;
        let result = std::process::Command::new("rustc")
            .args(["--edition=2024", "-O", "-Dwarnings"])
            .arg(&source)
            .arg("-o")
            .arg(&program)
            .output()?;
        ensure!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
        ensure!(std::process::Command::new(&program).status()?.success());
    }
    Ok(())
}

#[test]
fn skip_namesakes_and_constructor_values() -> Result<()> {
    let text = r#"
pub struct OsStr;
impl OsStr {pub fn from_bytes(_: &[u8])->Self {OsStr}}
pub fn local(x:&[u8])->OsStr {OsStr::from_bytes(x)}
pub fn value()->for<'a> fn(&'a [u8])->&'a std::ffi::OsStr {
    std::os::unix::ffi::OsStrExt::from_bytes
}
pub fn already(x:&[u8])->&std::ffi::OsStr {
    use std::os::unix::ffi::OsStrExt as _;
    std::ffi::OsStr::from_bytes(x)
}
"#;
    assert_eq!(translate(text)?, (text.to_owned(), None));
    Ok(())
}

#[test]
fn reject_expansions_configurations_and_shadowing() {
    for (code, why) in [
        (EXAMPLE.replace("pub fn shared", "#[cfg(not(test))]\npub fn shared"), "differs under cfg(test)"),
        (
            EXAMPLE.replace("Unix::from_bytes(bytes)", "Unix::/* keep */from_bytes(bytes)"),
            "unsupported Unix constructor syntax",
        ),
        (
            format!(
                "{EXAMPLE}\nmacro_rules! extra {{() => {{pub fn again(x:&[u8])->&OsStr{{Unix::from_bytes(x)}}}}}} extra!();"
            ),
            "expanded",
        ),
        (format!("{EXAMPLE}\nfn other()->u32{{column!()}}"), "location-dependent"),
        (
            r#"use std::ffi::OsStr;
            trait Rival { fn from_bytes(b:&[u8])->&OsStr; }
            impl Rival for OsStr {fn from_bytes(_: &[u8])->&OsStr { OsStr::new("wrong") }}
            pub fn path(b:&[u8])->&OsStr {std::os::unix::ffi::OsStrExt::from_bytes(b)}
        "#
            .to_owned(),
            "multiple applicable items",
        ),
    ] {
        let e = translate(&code).unwrap_err();
        assert!(format!("{e:#}").contains(why), "expected {why}, got {e:#}");
    }
}

#[test]
fn file_shared_by_two_modules_with_distinct_imports_is_ambiguous() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    fs::create_dir(&src)?;
    fs::write(
        src.join("lib.rs"),
        r#"
mod real{
    use std::os::unix::ffi::OsStrExt as Op;
    include!("same.rs");
}
mod other {
    struct Op;
    impl Op {fn from_bytes(b:&[u8])->&std::ffi::OsStr {use std::os::unix::ffi::OsStrExt as _;std::ffi::OsStr::from_bytes(b)}}
    include!("same.rs");
}
"#,
    )?;
    fs::write(src.join("same.rs"), "pub fn path(x:&[u8])->&std::ffi::OsStr{Op::from_bytes(x)}")?;
    let g =
        Graph::from([("reused".into(), Package { src: src.clone(), edition: "2024".into(), ..Default::default() })]);
    let r = Resolver::new(&g)?;
    let rows = r.discover("reused", &g["reused"], &src)?;
    assert!(candidate(&rows));
    assert!(sites(&src, &rows, false).is_err());
    Ok(())
}
