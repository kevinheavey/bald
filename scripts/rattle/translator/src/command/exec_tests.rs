//! The exec tests replace only the two disposable clients. Do not call
//! exec from the test runner, including on the expected failure paths.
use super::*;
use crate::{emit, graph::Graph};

const LIB: &str = r##"use std::os::unix::process::CommandExt as _;
use std::ffi::OsStr;
use std::path::Path;
pub fn replace(program:&Path, name:&OsStr, script:&str, pid:&str, fd:&str)->std::io::Result<()>{
    let mut command=std::process::Command::new(program);
    command.arg("-c").arg(script);
    command.arg0(name).env("LAUNCH_PID",pid).env("OUTPUT_FD",fd);
    Err(command.exec())
}
"##;
const RECORDED: &str = r##"
use std::ffi::{OsStr,OsString};
use std::path::{Path,PathBuf};
enum Failure { Launch { path: PathBuf, source:std::io::Error } }
fn execute(command:&mut std::process::Command,path:PathBuf)->Result<(),Failure>{
    use std::os::unix::process::CommandExt as _;
    let source=command.exec();
    Err(Failure::Launch{path,source})
}
pub fn replace(program:&Path, name:&OsStr, script:&str, pid:&str, fd:&str)->std::io::Result<()>{
    use std::os::unix::process::CommandExt as _;
    let mut command=std::process::Command::new(program);
    let arguments=vec![OsString::from("-c"),OsString::from(script)];
    command.args(arguments).arg0(name).env("LAUNCH_PID",pid).env("OUTPUT_FD",fd);
    match execute(&mut command,program.to_owned()){
        Ok(())=>Ok(()),
        Err(Failure::Launch{path,source})=>{assert_eq!(path.as_path(),program);Err(source)}
    }
}
"##;
const CLIENT: &str = r##"use std::ffi::OsString;
use std::path::Path;
unsafe extern "C" {
    fn dup(fd:i32)->i32;
}
fn main(){
    let name=std::env::args_os().nth(1).unwrap_or_else(||OsString::from("replacement name"));
    let id=std::process::id().to_string();
    // SAFETY: duplicate this disposable client's output. The new
    // descriptor has FD_CLOEXEC clear. Its owner is the replaced image.
    let out=unsafe{dup(1)};
    assert!(out>2);
    let fd=out.to_string();
    for (path,invalid) in [("/dev/null/not-a-program",false),("bad\0path",true)]{
        let e=launch::replace(Path::new(path),&name,"exit 99",&id,&fd).unwrap_err();
        if invalid{
            assert_eq!(e.kind(),std::io::ErrorKind::InvalidInput);
            assert_eq!(e.raw_os_error(),None);
        }else{
            assert_eq!(e.raw_os_error(),Some(20));
        }
    }
    let action=r#"set -eu
test "$$" = "$LAUNCH_PID"
test -e "/proc/self/fd/$OUTPUT_FD"
printf 'replacement [%s]\n' "$0" > "/proc/self/fd/$OUTPUT_FD"
"#;
    let e=launch::replace(Path::new("/bin/sh"),&name,action,&id,&fd).unwrap_err();
    panic!("exec failed: {}",e);
}
"##;
const EXPECTED: &[u8] = b"replacement [replacement name]\n";

pub(super) fn generate(out: &Path, dir: &Path, body: &str) -> Result<String> {
    let src = dir.join("launch-src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), body)?;
    let graph = Graph::from([(
        "launch".into(),
        Package {
            src,
            edition: "2024".into(),
            profile: json!({"debug_assertions":false,"overflow_checks":false}),
            ..Default::default()
        },
    )]);
    let resolver = Resolver::new(&graph)?;
    let (label, _) = emit::generate(out, "launch", &graph["launch"], &BTreeMap::new(), &resolver)?;
    Ok(label)
}

#[test]
fn follows_the_resolved_unix_trait_at_its_exact_import() -> Result<()> {
    for source in
        [LIB.to_owned(), LIB.replace("std::os::unix::process::CommandExt as _", "::std::os::unix::process::CommandExt")]
    {
        let tmp = tempfile::tempdir()?;
        let label = generate(tmp.path(), tmp.path(), &source)?;
        let dir = tmp.path().join(label.trim_start_matches("//"));
        let code = fs::read_to_string(dir.join("src/lib.rs"))?;
        assert_eq!(code.len(), source.len());
        assert!(code.contains("use ::rt_command") && code.contains("::CommandExt"));
        assert!(code.contains("Err(command.exec())"));
        assert!(code.contains("::rt_command::Command::new(program)"));
        let report: Value = serde_json::from_slice(&fs::read(dir.join(MANIFEST))?)?;
        let sites = report["sites"].as_array().unwrap();
        assert_eq!(sites.iter().filter(|s| s["role"] == "unix_import").count(), 1);
        for (method, ty) in [("arg0", "OsStr"), ("exec", "Err")] {
            let site = sites.iter().find(|s| s["method"] == method).unwrap();
            assert_eq!(site["arguments"], ty);
            let at = site["byte"].as_u64().unwrap() as usize;
            assert!(source[at..].starts_with(method));
        }
    }
    Ok(())
}

#[test]
fn checks_the_last_move_of_an_exec_error() -> Result<()> {
    for (body, kind) in [
        (LIB.replace("Err(command.exec())", "let source=command.exec();Err(source)"), "Err(local)"),
        (RECORDED.to_owned(), "Err(record)"),
        (
            RECORDED
                .replace(
                    "enum Failure { Launch { path: PathBuf, source:std::io::Error } }",
                    "struct Failure { path:PathBuf, source:std::io::Error }",
                )
                .replace("Failure::Launch", "Failure"),
            "Err(record)",
        ),
    ] {
        let tmp = tempfile::tempdir()?;
        let label = generate(tmp.path(), tmp.path(), &body)?;
        let dir = tmp.path().join(label.trim_start_matches("//"));
        let code = fs::read_to_string(dir.join("src/lib.rs"))?;
        assert_eq!(code.len(), body.len());
        assert!(code.contains("let source=command.exec();"));
        let report: Value = serde_json::from_slice(&fs::read(dir.join(MANIFEST))?)?;
        let sites = report["sites"].as_array().unwrap();
        let exec = sites.iter().find(|s| s["method"] == "exec").unwrap();
        assert_eq!(exec["arguments"], kind);
        if kind == "Err(record)" {
            let args = sites.iter().find(|s| s["method"] == "args").unwrap();
            assert_eq!(args["arguments"], "vec(OsString)");
        }
    }
    Ok(())
}

#[test]
fn refuse_other_traits_public_imports_and_unchecked_exec_uses() -> Result<()> {
    let custom = r#"
        use std::process::Command;
        trait Other {fn arg0(&mut self,value:&str);}
        impl Other for Command {fn arg0(&mut self,_:&str){}}
        pub fn run(){let mut x=Command::new("/bin/sh");x.arg0("different");}
    "#;
    for body in [
        custom.to_owned(),
        LIB.replace("use std::os::", "pub use std::os::").replace("CommandExt as _", "CommandExt"),
        LIB.replace("Err(command.exec())", "let error=command.exec();let _=error.kind();Err(error)"),
        LIB.replace("Err(command.exec())", "let mut error=command.exec();Err(error)"),
        LIB.replace("Err(command.exec())", "let error=command.exec();let use_error=||error.kind();Err(error)"),
        RECORDED.replacen("path,source})", "path:path.clone(),source})", 1),
        RECORDED.replace("Err(Failure::Launch{path,source})\n}", "Err(Failure::Launch{path,source:source.into()})\n}"),
        RECORDED.replace("command.args(arguments)", "command.args(arguments.into_iter())"),
        RECORDED.replace("command.args(arguments)", "command.args(Fake(arguments))")
            + "\nstruct Fake(Vec<OsString>);impl IntoIterator for Fake{type Item=OsString;type IntoIter=std::vec::IntoIter<OsString>;fn into_iter(self)->Self::IntoIter{self.0.into_iter()}}",
        LIB.replace("Err(command.exec())", "Err(fake(command.exec()))")
            + "\nfn fake(e:std::io::Error)->std::io::Error{e}",
        LIB.to_owned() + "\nfn Err(e:std::io::Error)->std::io::Result<()>{std::result::Result::Err(e)}",
        LIB.replace("command.arg0(name)", "command.arg0(Wrapper(name))")
            + "\nstruct Wrapper<'a>(&'a OsStr);impl AsRef<OsStr> for Wrapper<'_>{fn as_ref(&self)->&OsStr{self.0}}",
        LIB.replace("command.arg0(name)", "command.uid(7).arg0(name)"),
        LIB.replace("CommandExt as _", "CommandExt") + "\npub fn unrelated<T:CommandExt>(_:T){}",
        LIB.replace("CommandExt as _", "{CommandExt,ExitStatusExt}")
            + "\nfn depends_on_original_trait<T: ExitStatusExt>(_: T) {}",
        LIB.replace("CommandExt as _", "*"),
        LIB.to_owned() + "\n#[cfg(test)] fn extra(c:&mut std::process::Command){c.gid(100);}",
    ] {
        let tmp = tempfile::tempdir()?;
        let err = generate(tmp.path(), tmp.path(), &body).unwrap_err();
        assert!(format!("{err:#}").contains("unsupported std::process::Command"), "{body}\n{err:#}");
    }
    Ok(())
}

#[test]
#[ignore = "replaces disposable Rust and Rattle clients with /bin/sh on Linux"]
fn unix_exec_keeps_identity_and_inherited_descriptors() -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    let byte_argument = |image: &Path| -> Result<()> {
        use std::os::unix::ffi::OsStrExt;
        let input = std::ffi::OsStr::from_bytes(b"non-UTF-8-\xff");
        let output = std::process::Command::new(image).arg(input).output()?;
        ensure!(
            output.status.success() && output.stderr.is_empty() && output.stdout == b"replacement [non-UTF-8-\xff]\n",
            "{output:?}"
        );
        Ok(())
    };
    for body in [LIB, RECORDED] {
        let temp = tempfile::tempdir()?;
        let dir = temp.path();
        let label = generate(&root, dir, body)?;
        let src = dir.join("launch-src/lib.rs");
        crate::compare::fixture::rust_client(dir, &src, "launch", CLIENT, EXPECTED)?;
        byte_argument(&dir.join("caller"))?;
        crate::compare::fixture::linked_client(&root, &label, CLIENT, EXPECTED, "cc_deps=[],", byte_argument)?;
    }
    Ok(())
}
