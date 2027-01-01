use super::*;
use crate::{emit, graph::Graph};
use std::{collections::BTreeMap, process::Command};

const INPUT: &str = r#"
use std::process::Command;
use std::ffi::OsString;
use std::path::PathBuf;
pub fn configure(cmd: &mut Command, program: Option<&OsString>, path: &PathBuf) {
    cmd.arg("--request").arg(path)
       .env("REQUEST", format!("unit:{}", 42)).env("RESULT", path);
    cmd.env_remove("DISCARD");
    if let Some(value) = program {
        cmd.env("PROGRAM", value);
    } else {
        cmd.env_remove("PROGRAM");
    }
}
pub fn capture(cmd: &mut Command) -> std::io::Result<std::process::Output> {
    cmd.output()
}
pub fn retry(cmd: &mut Command) -> std::io::Result<::std::process::Output> {
    cmd.output().or_else(|err| {
        if err.kind() != std::io::ErrorKind::NotFound {
            return Err(err);
        }
        let tool = std::path::Path::new("/bin").join(cmd.get_program());
        if !tool.is_file() {
            return Err(err);
        }
        Command::new(tool).args(cmd.get_args()).output()
    })
}
pub fn text(exe:&str, args:&[&str])->Option<String>{
    let output=Command::new(exe).args(args).output().ok()?;
    if !output.status.success(){return None}
    Some(std::str::from_utf8(&output.stdout).ok()?.trim().to_owned())
}
pub fn succeeds(program: &str) -> bool {
    ::std::process::Command::new(program).status().is_ok_and(|status| status.success())
}
pub fn ran(program: &str) -> bool {
    let mut cmd = Command::new(program);
    cmd.status().is_ok()
}
pub fn rejected(program: &str) -> bool {
    Command::new(program).arg("bad\0argument").status().is_err()
}
#[cfg(test)]
mod tests {
    pub fn probe(path: &std::path::Path) -> bool {
        std::process::Command::new("/bin/true").arg(path).status().is_ok_and(|s| s.success())
    }
}
"#;

pub(super) fn package(dir: &Path, source: &str) -> Result<Package> {
    let src = dir.join("original/src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), source)?;
    Ok(Package { src, edition: "2024".into(), ..Default::default() })
}

#[test]
fn translate_verified_command_chains_and_test_module() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    let p = package(root, INPUT)?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let (label, changes) = emit::generate(root, "commands", &p, &BTreeMap::new(), &r)?;
    let output = root.join(label.trim_start_matches("//"));
    let translated = fs::read_to_string(output.join("src/lib.rs"))?;
    assert_eq!(
        translated,
        INPUT
            .replace("::std::process::Output", "::rt_command  ::Output")
            .replace("std::process::Output", "::rt_command::Output")
            .replace("::std::process::Command", "::rt_command  ::Command")
            .replace("std::process::Command", "::rt_command::Command")
    );
    let edit = changes.iter().find(|x| x["rule"] == "process command builder").context("missing command edit")?;
    assert_eq!(edit["classification"], "foreign");
    assert_eq!(edit["separate"][0]["only"], "test");
    assert_eq!(edit["separate"][0]["sites"], 4);
    assert_eq!(edit["sites"].as_array().unwrap().iter().filter(|x| x["method"] == "status").count(), 4);
    let libs = crate::support::libraries(root, &output)?;
    let [helper] = libs.as_slice() else { bail!("expected one command helper") };
    assert_eq!(helper.label, edit["library"]);
    let dir = root.join(helper.label.trim_start_matches("//"));
    assert_eq!(fs::read_to_string(dir.join("src/lib.rt"))?, SOURCE);
    assert_eq!(fs::read_to_string(dir.join("host.rs"))?, HOST);
    let proof = dir.join("proofs/Lib.antt");
    assert_eq!(fs::read_to_string(&proof)?, PROOFS);
    assert_eq!(edit["proofs_sha256"], digest_bytes(PROOFS.as_bytes()));
    fs::write(&proof, "")?;
    assert!(crate::support::libraries(root, &output).is_err());
    fs::write(proof, PROOFS)?;
    fs::write(dir.join("host.rs"), "// modified")?;
    assert!(crate::support::libraries(root, &output).is_err());
    Ok(())
}

#[test]
fn command_handoffs_bind_the_function_and_parameter() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let server = package(
        root,
        r#"
        use std::process::Command;
        pub struct Writer;
        impl Writer { pub fn set(&self, c:&mut Command) { c.env_remove("X"); } }
        pub fn fill(c:&mut Command) { c.arg("value"); }
    "#,
    )?;
    let mut caller = package(
        &root.join("calling"),
        r#"
        use std::process::Command;
        fn local(c:&mut Command) { c.arg("a"); }
        pub fn go(path: &str) -> bool {
            let mut cmd = Command::new(path);
            local(&mut cmd);
            commands::Writer.set(&mut cmd);
            commands::fill(&mut cmd);
            cmd.status().is_ok()
        }
    "#,
    )?;
    caller.deps.insert("commands".into());
    let g = Graph::from([("commands".into(), server), ("calling".into(), caller)]);
    let r = Resolver::new(&g)?;
    let (label, _) = emit::generate(root, "commands", &g["commands"], &BTreeMap::new(), &r)?;
    let provider = support::checked_package(root, &label, "commands")?;
    let check = |dependency| {
        emit::generate(root, "calling", &g["calling"], &BTreeMap::from([("commands".into(), dependency)]), &r)
    };
    let (_, edits) = check(label.clone())?;
    let sites =
        &edits.iter().find(|e| e["rule"] == "process command builder").context("missing command edit")?["sites"];
    assert_eq!(sites.as_array().unwrap().iter().filter(|s| s["callee"].is_object()).count(), 3);
    let mutate = |key: &str, value: Value| -> Result<String> {
        let stage = tempfile::tempdir_in(root)?;
        emit::copy(&provider.join("src"), &stage.path().join("src"))?;
        fs::copy(provider.join("BUILD.bazel"), stage.path().join("BUILD.bazel"))?;
        let mut info: Value = serde_json::from_slice(&fs::read(provider.join(MANIFEST))?)?;
        info["parameters"][0][key] = value;
        crate::save_json(&stage.path().join(MANIFEST), &info)?;
        emit::publish(root, "commands", stage)
    };
    for (key, value) in [
        ("unit", json!("wrong")),
        ("function", json!("::elsewhere")),
        ("index", json!(27)),
        ("result", json!("output")),
    ] {
        let error = check(mutate(key, value)?).unwrap_err();
        assert!(format!("{error:#}").contains("unchecked command parameter"), "{error:#}");
    }
    fs::write(provider.join(MANIFEST), "{}")?;
    let error = check(label).unwrap_err();
    assert!(format!("{error:#}").contains("modified commands package"), "{error:#}");
    Ok(())
}

#[test]
fn file_and_owned_descriptor_sites_are_resolved_before_transfer() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let src = r#"
use std::process::{Command, Stdio};
use std::fs::File as Input;
use std::os::fd::OwnedFd;
pub fn assign(c: &mut Command, input: Input, output: OwnedFd, log: Input, err: OwnedFd) {
    c.stdin(Stdio::from(input)).stdout(output).stderr(log);
    c.stderr(Stdio::from(err));
}
"#;
    let p = package(root, src)?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let (label, changes) = emit::generate(root, "commands", &p, &BTreeMap::new(), &r)?;
    let output = root.join(label.trim_start_matches("//"));
    assert_eq!(fs::read_to_string(output.join("src/lib.rs"))?, src.replace("std::process", "::rt_command"));
    let edit = changes.iter().find(|x| x["rule"] == "process command builder").context("missing command edit")?;
    let methods: Vec<_> = edit["sites"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|site| Some((site["method"].as_str()?, site["arguments"].as_str()?)))
        .collect();
    assert_eq!(
        methods,
        [
            ("stdin", "Stdio"),
            ("from", "File"),
            ("stdout", "OwnedFd"),
            ("stderr", "File"),
            ("stderr", "Stdio"),
            ("from", "OwnedFd")
        ]
    );
    Ok(())
}

#[test]
fn command_rejects_escapes_wrong_methods_and_ambiguous_uses() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    for extra in [
        "fn saved(c:&mut Command){let input=c.get_args();let _=input.count();}",
        "fn returned(c:&mut Command)->std::process::CommandArgs<'_>{c.get_args()}",
        "fn count(c:&mut Command)->usize{c.get_args().count()}",
        "fn adapt(a:&mut Command,b:&mut Command){b.args(a.get_args().skip(1));}",
        "fn pass(a:&mut Command){struct Other;impl Other{fn args<T>(&self,_:T){}} Other.args(a.get_args());}",
        "fn owned(){let mut c=Command::new(\"x\"); c.arg(\"a\"); let _f=move||c.get_program().len();}",
        "fn saved(c:&mut Command){let fd=std::process::Stdio::null();c.stdin(fd);}",
        "struct File; impl From<File> for std::process::Stdio {fn from(_:File)->Self {Self::null()}} fn file(c:&mut Command,f:File){c.stdin(f);}",
        "struct OwnedFd; impl From<OwnedFd> for std::process::Stdio {fn from(_:OwnedFd)->Self {Self::null()}} fn fd(c:&mut Command,f:OwnedFd){c.stdin(std::process::Stdio::from(f));}",
        "fn save(c:&mut Command,f:std::fs::File){let input=std::process::Stdio::from(f); c.stdin(input);}",
        "fn unrelated(c:&mut Command){c.env_remove(\"x\");let _=std::mem::size_of::<std::process::Stdio>();}",
        "mod extra { use std::process::{Command as Cmd,Child};fn f(c:&mut Cmd){c.arg(\"x\");}}",
        "fn move_vec(c:&mut Command)->Vec<u8>{let out=c.output().unwrap();out.stdout}",
        "fn size(c:&mut Command)->usize{let out=c.output().unwrap();std::mem::size_of_val(&out)}",
        "fn size_buf(c:&mut Command)->usize{let out=c.output().unwrap();std::mem::size_of_val(&out.stderr)}",
        "fn size_status(c:&mut Command)->usize{let out=c.output().unwrap();std::mem::size_of_val(&out.status)}",
        "fn inner(c:&mut Command){let out=c.output().unwrap();let _f=move||std::str::from_utf8(&out.stdout).is_ok();}",
        "fn from_utf8(_: &[u8]){} fn custom(c:&mut Command){let out=c.output().unwrap();from_utf8(&out.stderr)}",
        "fn returned(c:&mut Command)->std::io::Result<std::process::Output>{c.output().map(|o|o)}",
        "fn layout_of(c:&mut Command)->usize{let out=capture(c).unwrap();std::mem::size_of_val(&out)}",
        "fn stored(c:&mut Command){let _o=capture(c);}",
        "fn leak(c:&mut Command)->Vec<u8>{let out=capture(c).unwrap();out.stderr}",
        "fn opaque(c:&mut Command){let f=capture;let _=f(c).is_ok();}",
        "fn payload(cmd:&mut Command)->std::io::Result<std::process::Output>{cmd.output().or_else(|err|Err(err))}",
        "fn outside()->std::io::Result<std::process::Output>{Command::new(\"x\").output()}",
        "fn untyped(c:&mut Command)->std::io::Result<std::process::Output>{let f=Command::output;f(c)}",
        "fn early(c:&mut Command,o:std::process::Output)->std::io::Result<std::process::Output>{if true{return Ok(o)} c.output()}",
        "fn streams(_: &mut std::process::Stdio){}",
        "fn ret(c:&mut Command)->std::io::Result<std::process::Output>{macro_rules! get{()=>{c.output()}} get!()}",
        "fn collect(c:&mut Command){let it=std::iter::once(\"x\");c.args(it);}",
        "fn named(c:&mut Command){let out:std::process::Output=c.output().unwrap();let _=out.status.success();}",
        "fn annotated(c:&mut Command){let out=c.output().ok().unwrap();let _=out.status.success();}",
        "pub fn output(c: &mut Command) { let _ = c.output(); }",
        "pub fn escape(c: &mut Command) -> &mut Command { c.arg(\"a\") }",
        "pub fn pointer(c: &mut Command) { let _ = c as *mut Command; }",
        "pub fn layout() -> usize { std::mem::size_of::<Command>() }",
        "pub struct Exposed(pub Command);",
        "pub extern \"C\" fn foreign(c:&mut Command){ c.arg(\"x\"); }",
        "pub fn owned() -> Command { Command::new(\"x\") }",
        "pub fn observe() { let _ = Command::new(\"x\").status().unwrap(); }",
        "pub fn use_alias(c: &mut Command) { let q = c; q.arg(\"x\"); }",
        "pub fn captured(c: &mut Command) { let mut f = || { c.arg(\"x\"); }; f(); }",
        "pub fn captured_size() -> usize { let mut c=Command::new(\"x\"); let f = move || { c.arg(\"y\"); }; std::mem::size_of_val(&f) }",
        "pub fn indirect() { let _ = Command::new::<&str>; }",
        "trait Ext{fn do_it(&mut self);} impl Ext for Command{fn do_it(&mut self){}} pub fn use_it(c:&mut Command){ c.do_it(); }",
        "struct V; impl AsRef<std::ffi::OsStr> for V {fn as_ref(&self) -> &std::ffi::OsStr{std::ffi::OsStr::new(\"x\")}} fn v(c: &mut Command){c.arg(V);}",
        "macro_rules! act { ($e:expr) => { $e.arg(\"z\") } } fn m(c:&mut Command){act!(c);}",
        "pub fn cfg(c: &mut Command) { c.arg(\"x\"); #[cfg(test)] c.env_remove(\"y\"); }",
        "#[cfg(test)] mod hidden {use super::Command; fn run(c:&mut Command){ let _ = c.spawn(); }}",
    ] {
        let p = package(root, &format!("{INPUT}\n{extra}"))?;
        // Both source modes must compile before checking the refusal.
        for test in [false, true] {
            r.discover_mode("commands", &p, &p.src, test)?;
        }
        let error = apply(root, &p.src, "commands", &p, &BTreeMap::new(), &r).unwrap_err();
        let reason = format!("{error:#}");
        assert!(
            reason.contains("unsupported std::process::Command") || reason.contains("command uses"),
            "{extra}: {reason}"
        );
        assert!(!p.src.parent().unwrap().join(MANIFEST).exists());
    }
    let fake = package(
        root,
        r#"mod std {pub mod process {pub struct Command; impl Command { pub fn arg(&mut self,_:&str){} }}}
fn demo(c:&mut std::process::Command){c.arg("x");}"#,
    )?;
    assert!(!candidate(&r.discover("commands", &fake, &fake.src)?));
    Ok(())
}

// The OS must see the pre-existing arguments, mutations and subsequent
// arguments, including bytes that can't round-trip through Unicode.
const CHILD: &str = r#"
use std::{env, os::unix::ffi::OsStrExt};
fn main() {
    let args = env::args_os().skip(1).collect::<Vec<_>>();
    if args.first().is_some_and(|s|s=="forwarded") {
        use std::io::Read;
        assert_eq!(args.len(),4);
        assert_eq!(args[1].as_bytes(),b"tool-\xfe");
        assert_eq!(args[2].as_bytes(),b"dir-\xff");
        assert!(args[3].is_empty());
        assert_eq!(std::io::stdin().read(&mut [0;1]).unwrap(),0);
        println!("verbatim");
        eprintln!("hidden");
        return;
    }
    if args.first().is_some_and(|s|s=="capture") {
        use std::io::Write;
        assert_eq!(args.len(),2);
        assert_eq!(args[1].as_bytes(),b"tool-\xfe");
        assert_eq!(env::current_dir().unwrap(),std::path::Path::new("/"));
        std::io::stdout().write_all(&vec![b'a';131072]).unwrap();
        std::io::stdout().write_all(b"\0end").unwrap();
        std::io::stderr().write_all(&vec![b'b';131072]).unwrap();
        std::io::stderr().write_all(b"\xff").unwrap();
        std::process::exit(7);
    }
    assert_eq!(args.len(), 4);
    assert_eq!(args[0], "already");
    assert_eq!(args[1], "--request");
    assert_eq!(args[2].as_bytes(), b"dir-\xff");
    assert_eq!(env::var_os("RESULT").as_deref(), Some(args[2].as_os_str()));
    assert_eq!(env::var("REQUEST").unwrap(), "unit:42");
    assert_eq!(env::var("KEEP").unwrap(), "still");
    assert_eq!(env::var_os("DISCARD"), None);
    if args[3] == "present" {
        assert_eq!(env::var_os("PROGRAM").unwrap().as_bytes(), b"tool-\xfe");
    } else {
        assert_eq!(args[3], "absent");
        assert_eq!(env::var_os("PROGRAM"), None);
    }
    println!("child {}", args[3].to_str().unwrap());
}
"#;

const CLIENT: &str = r#"
use std::{
    fs::File,
    io::{Read,Write},
    net::Shutdown,
    os::{fd::OwnedFd,unix::{net::UnixStream,process::CommandExt as _}},
    process::{Command, Stdio},
};
fn through_parameter(c: &mut Command) -> bool {
    let received = commands::capture(c).unwrap();
    received.status.success()
}
fn through_closure(c:&mut Command)->bool{
    let launch=||Command::new(c.get_program()).args(c.get_args())
        .stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null())
        .status().is_ok_and(|status|status.success());
    launch()
}
use std::path::PathBuf;
pub fn run() {
    let mut args = std::env::args_os();
    let _ = args.next();
    let child = args.next().unwrap();
    let program = args.next().unwrap();
    let path = PathBuf::from(args.next().unwrap());
    for present in [true, false] {
        let mut cmd = Command::new(&child);
        cmd.arg("already").env("KEEP", "still").env("PROGRAM", "fallback");
        let arg = if present { Some(&program) } else { None };
        commands::configure(&mut cmd, arg, &path);
        cmd.arg(if present { "present" } else { "absent" });
        let ok = cmd.status().is_ok_and(|s| s.success());
        assert!(ok);
    }
    assert!(commands::succeeds("/bin/true"));
    assert!(!commands::succeeds("/bin/false"));
    assert!(commands::ran("/bin/false"));
    assert!(!commands::ran("/dev/null/missing"));
    assert!(commands::rejected("/bin/true"));
    assert_eq!(commands::text("/bin/echo",&["one","two"]).as_deref(),Some("one two"));
    assert!(commands::text("/dev/null/missing",&[]).is_none());
    assert!(commands::text("/bin/false",&[]).is_none());
    assert!(commands::text("/bin/echo",&["bad\0argument"]).is_none());
    let cwd = PathBuf::from("/");
    let output = Command::new(&child).current_dir(&cwd).args(["capture"]).arg(&program).output().unwrap();
    assert!(!output.status.success());
    let text=std::str::from_utf8(&output.stdout).unwrap();
    assert_eq!(text.len(),131076);
    assert!(text.ends_with("a\0end"));
    assert!(std::str::from_utf8(&output.stderr).is_err());
    let lossy=String::from_utf8_lossy(&output.stderr);
    assert_eq!(lossy.len(),131075);
    assert!(lossy.ends_with("b\u{fffd}"));
    let mut first = Command::new(&child);
    first.arg("forwarded").arg(&program).arg(&path).arg("");
    assert!(through_closure(&mut first));
    let next = Command::new(first.get_program()).args(first.get_args())
        .stdin(Stdio::null()).stdout(Stdio::piped()).stderr(::std::process::Stdio::null()).output().unwrap();
    assert!(next.status.success());
    assert_eq!(std::str::from_utf8(&next.stdout).unwrap(),"verbatim\n");
    assert_eq!(std::str::from_utf8(&next.stderr).unwrap(),"");
    assert!(Command::new("/bin/true").stdin(Stdio::inherit()).status().is_ok());
    {
        let (mut reader, worker) = UnixStream::pair().unwrap();
        reader.write_all(b"socket\0payload").unwrap();
        reader.shutdown(Shutdown::Write).unwrap();
        {
            let mut copier = Command::new("/bin/cat");
            copier.stdin(Stdio::from(File::from(OwnedFd::from(worker))));
            let copied = copier.output().unwrap();
            assert!(copied.status.success());
            assert_eq!(std::str::from_utf8(&copied.stdout).unwrap(), "socket\0payload");
        }
        // After the builder drops, no copy of the socket may remain open.
        reader.set_nonblocking(true).unwrap();
        assert_eq!(reader.read(&mut [0u8; 1]).unwrap(), 0);
        let (mut rx, tx) = UnixStream::pair().unwrap();
        let (mut log, err) = UnixStream::pair().unwrap();
        assert!(Command::new("/bin/sh").arg0("redirected").args(["-c", "test \"$0\" = redirected || exit 9; printf out; printf err >&2"])
            .stdout(OwnedFd::from(tx)).stderr(File::from(OwnedFd::from(err)))
            .status().is_ok_and(|s|s.success()));
        rx.set_nonblocking(true).unwrap();
        log.set_nonblocking(true).unwrap();
        let mut bytes = [0u8; 3];
        rx.read_exact(&mut bytes).unwrap();
        assert_eq!(&bytes, b"out");
        log.read_exact(&mut bytes).unwrap();
        assert_eq!(&bytes, b"err");
        assert_eq!(rx.read(&mut bytes).unwrap(), 0);
        assert_eq!(log.read(&mut bytes).unwrap(), 0);
        let (mut peer, child) = UnixStream::pair().unwrap();
        assert!(Command::new("/dev/null/not-an-executable").stdin(Stdio::from(OwnedFd::from(child))).status().is_err());
        peer.set_nonblocking(true).unwrap();
        assert_eq!(peer.read(&mut bytes).unwrap(), 0);
    }
    let mut direct = Command::new("/bin/false");
    assert!(!through_parameter(&mut direct));
    let mut original = Command::new("./echo");
    original.args(["first", "", "last"]);
    let received = commands::retry(&mut original).unwrap();
    assert!(received.status.success());
    assert_eq!(std::str::from_utf8(&received.stdout).unwrap(), "first  last\n");
    assert!(commands::capture(&mut original).is_err());
    let mut wrong = Command::new("/dev/null/not-a-tool");
    let path = commands::retry(&mut wrong).err().unwrap();
    assert_eq!(path.kind(), std::io::ErrorKind::NotADirectory);
    assert_eq!(path.raw_os_error(), Some(20));
    assert_eq!(path.to_string(), "Not a directory (os error 20)");
    let mut invalid = Command::new("/bin/echo");
    invalid.arg("x\0y");
    let nul = commands::capture(&mut invalid).err().unwrap();
    assert_eq!(nul.kind(), std::io::ErrorKind::InvalidInput);
    assert_eq!(nul.raw_os_error(), None);
    assert_eq!(nul.to_string(), "nul byte found in provided data");
    println!("status ok");
}
"#;

#[test]
fn grouped_aliases_keep_their_unrelated_imports_and_locations() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let source = r#"
mod own {pub struct Command;}
use ::std::{io,process::{Command as Job,Stdio as Stream},fs::File};
use own::Command as Unrelated;
pub fn configure(input:File) -> io::Result<bool> {
    let _other=Unrelated;
    let mut tool=Job::new("/bin/true");
    tool.stdin(Stream::from(input));
    Ok(tool.status().is_ok_and(|s|s.success()))
}
#[cfg(test)]
mod tests {
    use std::{fs::File,process::Command as Builder};
    fn check(c:&mut Builder,f:File) { c.stdin(f); }
}
"#;
    let p = package(root, source)?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let (label, changes) = emit::generate(root, "grouped", &p, &BTreeMap::new(), &r)?;
    let new = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(new.contains("use own::Command as Unrelated;"), "{new}");
    assert!(new.contains("::{std::{io, fs::File}"), "{new}");
    assert!(new.contains("rt_command::{Command as Job, Stdio as Stream}"), "{new}");
    assert!(new.contains("rt_command::{Command as Builder}"), "{new}");
    for text in ["pub fn configure", "fn check", "tool.stdin"] {
        let position =
            |s: &str| s.lines().enumerate().find_map(|(row, line)| line.find(text).map(|column| (row, column)));
        assert_eq!(position(source), position(&new));
    }
    let edit = changes.iter().find(|x| x["rule"] == "process command builder").context("missing grouped import")?;
    assert_eq!(edit["sites"].as_array().unwrap().iter().filter(|e| e["role"] == "group").count(), 2);
    assert_eq!(edit["fixed_width"], false);
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle, Bazel and the standard library"]
fn real_commands_preserve_os_bytes_status_and_child_environment() -> Result<()> {
    use std::{ffi::OsStr, os::unix::ffi::OsStrExt};
    let (root, _) = crate::staging::workspace()?;
    let dir = tempfile::tempdir()?;
    let tmp = dir.path();
    let p = package(tmp, INPUT)?;
    let mut caller = package(&tmp.join("sender"), CLIENT)?;
    caller.deps.insert("commands".to_owned());
    let g = Graph::from([("commands".into(), p), ("sender".into(), caller)]);
    let r = Resolver::new(&g)?;
    let (label, _) = emit::generate(&root, "commands", &g["commands"], &BTreeMap::new(), &r)?;
    let labels = BTreeMap::from([("commands".into(), label.clone())]);
    let (sender, changes) = emit::generate(&root, "sender", &g["sender"], &labels, &r)?;
    let handoff = changes.iter().find(|x| x["rule"] == "process command builder").context("missing caller edit")?;
    ensure!(
        handoff["sites"]
            .as_array()
            .unwrap()
            .iter()
            .any(|item| item["callee"] == json!({"unit":"commands","function":"::configure","index":0})),
        "missing command handoff {handoff}"
    );
    ensure!(
        handoff["sites"].as_array().unwrap().iter().any(|item| item["callee"]
            == json!({"unit":"commands","function":"::capture","index":0,"result":"output"})
            && item["reborrow"] == true
            && item["received"] == "unwrap"),
        "missing returned output handoff"
    );
    let dependencies = crate::support::libraries(&root, &root.join(label.trim_start_matches("//")))?;
    let [helper] = dependencies.as_slice() else { bail!("missing command helper") };
    let stage = tempfile::Builder::new().prefix("command_").tempdir_in(&root)?;
    let package = stage.path().file_name().unwrap().to_str().unwrap();
    fs::create_dir(stage.path().join("src"))?;
    fs::write(stage.path().join("src/main.rs"), "fn main() { sender::run(); }")?;
    fs::write(
        stage.path().join("BUILD.bazel"),
        format!(
            r#"load("//bazel:rules.bzl", "rattle_binary")
rattle_binary(name="client", crate_edition="2024", const_eval=True, proved=False, fallback=False, debug_assertions=False,
    o3=True, rust_deps=[], deps=["//library/std","{sender}"])
"#
        ),
    )?;
    let rustc = |name: &str, extra: &[&str]| -> Result<()> {
        ensure!(
            Command::new("rustc").current_dir(tmp).args(["--edition=2024", "-O", name]).args(extra).status()?.success(),
            "rustc failed for {name}"
        );
        Ok(())
    };
    fs::write(tmp.join("child.rs"), CHILD)?;
    rustc("child.rs", &[])?;
    let child = tmp.join(OsStr::from_bytes(b"child-\xfd"));
    fs::rename(tmp.join("child"), &child)?;
    rustc("original/src/lib.rs", &["--crate-name", "commands", "--crate-type=lib"])?;
    fs::write(tmp.join("baseline.rs"), format!("{CLIENT}\nfn main() {{ run() }}"))?;
    rustc("baseline.rs", &["--extern", "commands=libcommands.rlib"])?;
    let run = |path: &Path| -> Result<()> {
        let out = Command::new(path)
            .current_dir(tmp)
            .env("DISCARD", "remove-me")
            .env("PROGRAM", "inherited")
            .arg(&child)
            .arg(OsStr::from_bytes(b"tool-\xfe"))
            .arg(OsStr::from_bytes(b"dir-\xff"))
            .output()?;
        ensure!(
            out.status.success() && out.stderr.is_empty() && out.stdout == b"child present\nchild absent\nstatus ok\n",
            "unexpected command result for {path:?}: {out:?}"
        );
        Ok(())
    };
    run(&tmp.join("baseline"))?;
    // The libraries must pass their ordinary theorem checks, including
    // their test configurations. The executable still calls foreign code.
    let checked =
        Command::new("bazel").current_dir(&root).args(["build", "--jobs=1", &label, &helper.label]).status()?;
    ensure!(checked.success(), "command library check failed");
    for target in [&label, &helper.label] {
        let name = target.rsplit('/').next().unwrap();
        let base = root.join("bazel-bin").join(target.trim_start_matches("//"));
        for suffix in ["theorem", "tests.theorem"] {
            ensure!(base.join(format!("{name}.{suffix}")).is_file(), "missing {name} {suffix}");
        }
    }
    let status = Command::new("bazel")
        .current_dir(&root)
        .args(["build", "--jobs=1", &format!("//{package}:client")])
        .status()?;
    let binary = root.join("bazel-bin").join(package).join("client");
    ensure!(
        status.success() && binary.with_extension("unproved").is_file() && !binary.with_extension("verdict").exists(),
        "missing unproved command client"
    );
    run(&binary)?;
    run(&binary)?;
    run(&tmp.join("baseline"))?;
    Ok(())
}

#[test]
#[ignore = "requires the locked Bald dependencies"]
fn compiler_discovery_preserves_the_original_two_result_paths() -> Result<()> {
    use crate::graph;
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let name = "bald-gcc-lto-discovery";
    let flags = ["--release", "--lib"].map(String::from);
    let mut g = graph::load(repo, &[name.into()], false, &flags)?;
    let selected = graph::closure(&g, &[name.into()])?;
    g.retain(|k, _| selected.contains(k));
    crate::script::collect(repo, &mut g, &[name.into()], false, &flags)?;
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    let p = &g[name];
    emit::copy(&p.src, &src)?;
    let r = Resolver::new(&g)?;
    let id = graph::ident(name);
    r.supply_tests(&id, p)?;
    let (_, edit) = apply(tmp.path(), &src, &id, p, &BTreeMap::new(), &r)?;
    let rows = edit["sites"].as_array().context("expected command sites")?;
    let count = |key: &str, value: &str| rows.iter().filter(|s| s[key] == value).count();
    assert_eq!(count("method", "output"), 3);
    assert_eq!(count("arguments", "ok_try"), 2);
    assert_eq!(count("arguments", "unwrap"), 1);
    assert_eq!(count("method", "args"), 2);
    assert_eq!(count("method", "current_dir"), 1);
    assert_eq!(count("field", "status"), 2);
    assert_eq!(count("field", "stdout"), 2);
    assert_eq!(count("field", "stderr"), 1);
    assert_eq!(edit["separate"][0]["only"], "test");
    for file in ["lib.rs", "remembered.rs", "dynamic.rs"] {
        assert_eq!(
            fs::read_to_string(src.join(file))?,
            fs::read_to_string(p.src.join(file))?.replace("std::process::Command", "::rt_command::Command"),
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires the locked Bald dependencies"]
fn sdk_fallback_keeps_the_lookup_and_original_arguments() -> Result<()> {
    use crate::graph;
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let name = "bald-pe-msvc-dirs";
    let flags = ["--release", "--lib"].map(String::from);
    let mut g = graph::load(repo, &[name.into()], false, &flags)?;
    let selected = graph::closure(&g, &[name.into()])?;
    g.retain(|k, _| selected.contains(k));
    crate::script::collect(repo, &mut g, &[name.into()], false, &flags)?;
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    let p = &g[name];
    emit::copy(&p.src, &src)?;
    let r = Resolver::new(&g)?;
    let id = graph::ident(name);
    let (_, edit) = apply(tmp.path(), &src, &id, p, &BTreeMap::new(), &r)?;
    let rows = edit["sites"].as_array().context("missing command sites")?;
    let count = |key: &str, value: &str| rows.iter().filter(|s| s[key] == value).count();
    assert_eq!(edit["parameters"], json!([{"unit":id,"function":"::output","index":0,"result":"output"}]));
    assert_eq!(count("method", "output"), 2);
    assert_eq!(count("arguments", "return"), 2);
    assert_eq!(count("method", "get_program"), 1);
    assert_eq!(count("method", "get_args"), 1);
    assert_eq!(count("arguments", "forwarded"), 1);
    assert_eq!(
        fs::read_to_string(src.join("lib.rs"))?,
        fs::read_to_string(p.src.join("lib.rs"))?.replace("std::process::", "::rt_command::"),
    );
    Ok(())
}
