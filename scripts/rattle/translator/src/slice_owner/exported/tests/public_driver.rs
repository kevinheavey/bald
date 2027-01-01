//! A separate check of the public projection with no foreign edges.
//! These results never substitute for the release bstr results.
use super::*;
use std::process::Command;

fn provider(root: &Path) -> Result<Package> {
    let mutation = "impl AsMut<[u8]> for Packet {fn as_mut(&mut self)->&mut [u8]{&mut self.data}}";
    package(root, API, &format!("{BUFFER}{INPUT}{mutation}"), COMPARE)
}

fn driver() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/byte_packets.rs")
}

fn compile(cmd: &mut Command) -> Result<()> {
    let out = cmd.output()?;
    ensure!(out.status.success(), "failed {cmd:?}: {}", String::from_utf8_lossy(&out.stderr));
    Ok(())
}

#[test]
fn an_os_borrow_never_selects_a_client_extension() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let lib = root.join("lib.rs");
    let rlib = root.join("libwire.rlib");
    fs::write(
        &lib,
        r#"
        use std::ffi::OsStr;
        pub trait Bytes { fn read(input: &OsStr) -> &[u8]; }
        impl Bytes for [u8] {
            fn read(input: &OsStr) -> &[u8] { input.as_encoded_bytes() }
        }
        "#,
    )?;
    compile(
        Command::new("rustc")
            .args(["--edition=2024", "--crate-type=lib", "--crate-name=wire"])
            .arg(&lib)
            .arg("-o")
            .arg(&rlib),
    )?;
    let imports = [format!("wire={}", rlib.display())];
    let search = format!("dependency={}", root.display());
    let main = root.join("main.rs");
    let graph = graph::Graph::new();
    let r = Resolver::new(&graph)?;
    let check = || r.byte_string_client(&imports, &search, &main);
    for extension in [
        "",
        r#"
        trait Other { fn as_ref(&self) -> &OsStr; }
        impl Other for Cow<'_, OsStr> {
            fn as_ref(&self) -> &OsStr { OsStr::new("other") }
        }
    "#,
    ] {
        let source = format!(
            r#"
            #![no_implicit_prelude]
            extern crate std;
            extern crate wire;
            use std::borrow::Cow;
            use std::ffi::OsStr;
            use std::convert::From;
            {extension}
            fn temporary() -> Cow<'static, OsStr> {{
                Cow::Owned(std::ffi::OsString::from("temporary"))
            }}
            fn main() {{
                let value = Cow::Borrowed(OsStr::new("real"));
                let bytes = <[u8] as wire::Bytes>::read(&value);
                std::assert_eq!(bytes, b"real");
                std::assert_eq!(<[u8] as wire::Bytes>::read(&temporary()), b"temporary");
            }}
        "#
        );
        fs::write(&main, &source)?;
        let rows = check()?;
        assert_eq!(rows.matches("byte_call\tos_bytes\t").count(), 2, "{rows}");
        let mut plan = consumer::Plan::default();
        plan.add(root, &rows, "wire::Packet", &Default::default())?;
        assert_eq!(plan.rewrite(root, "wire::Packet", None)?.len(), 1);
        if extension.is_empty() {
            check()?;
        } else {
            let error = check().unwrap_err();
            ensure!(error.to_string().contains("multiple applicable items"), "{error:#}");
        }
    }
    Ok(())
}

#[test]
fn public_rust_packets() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let p = provider(root)?;
    compare_packets(root, p, &fs::read_to_string(driver())?, b"1536 3840\n")
}

// An owner that renders differently from its unsized target makes a
// shortcut through Cow::deref observable. Its default also has contents
// and spare capacity that a fresh empty vector would not have.
const COW_API: &str = r#"
impl Packet {
    pub fn new<T: ?Sized + AsRef<[u8]>>(v:&T)->&Packet { Packet::read(v.as_ref()) }
"#;
const COW_OWNER: &str = r#"
extern crate alloc;
use std::{borrow::Cow, fmt};
#[repr(transparent)]
pub struct Buffer { data: Vec<u8> }
impl Buffer {
    pub fn make(data:Vec<u8>)->Buffer { Buffer {data} }
    pub fn take(self)->Vec<u8> { self.data }
    pub fn capacity(&self)->usize { self.data.capacity() }
    pub fn view(&self)->&Packet { Packet::new(&self.data) }
    pub fn shared(v:&Vec<u8>)->&Buffer { unsafe { &*(v as *const Vec<u8> as *const Buffer) } }
    pub fn edit(v:&mut Vec<u8>)->&mut Buffer { unsafe { &mut *(v as *mut Vec<u8> as *mut Buffer) } }
}
impl std::borrow::Borrow<Packet> for Buffer {
    fn borrow(&self)->&Packet { self.view() }
}
impl ToOwned for Packet {
    type Owned=Buffer;
    fn to_owned(&self)->Buffer { Buffer::from(self) }
}
impl From<Vec<u8>> for Buffer {
    fn from(v:Vec<u8>)->Self { Buffer::make(v) }
}
impl From<&Packet> for Buffer {
    fn from(v:&Packet)->Self { Buffer::from(v.data.to_vec()) }
}
impl<'a> From<&'a Packet> for Cow<'a, Packet> {
    fn from(v:&'a Packet)->Self { Cow::Borrowed(v) }
}
impl Default for Buffer {
    fn default() -> Self {
        let mut v = Vec::with_capacity(29);
        v.push(77);
        Buffer::make(v)
    }
}
impl fmt::Display for Packet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str("packet") }
}
impl fmt::Debug for Packet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str("bytes") }
}
impl fmt::Display for Buffer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "owner/{}", self.data[0]) }
}
impl fmt::Debug for Buffer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str("vector") }
}
"#;
const COW_CLIENT: &str = r#"
use wire::Packet;
use std::borrow::Cow;
fn main() {
    let init: fn() -> Cow<'static, Packet> = Cow::default;
    assert_eq!(init().into_owned().take(), [77]);
    let mut value: Cow<'_, Packet> = Cow::Borrowed(Packet::read(b"abc"));
    println!("{value} {value:?}");
    let mut lazy = value.clone();
    assert_eq!(lazy.to_mut().capacity(), 3);
    assert_eq!(lazy.into_owned().take(), b"abc");
    assert_eq!(value.clone().into_owned().capacity(), 3);
    let saved = std::mem::take(&mut value);
    println!("{value} {value:?}");
    assert!(matches!(saved, Cow::Borrowed(_)));
    assert!(matches!(value, Cow::Owned(_)));
    assert_eq!(value.to_mut().capacity(), 29);
    // The view inherits ToOwned::clone_into. Its replacement drops the
    // destination's spare capacity. Delegating to the Vec would keep it.
    let mut spare = init();
    spare.clone_from(&value);
    assert_eq!(spare.to_mut().capacity(), 1);
    assert_eq!(spare.into_owned().take(), [77]);
    assert_eq!(value.clone().into_owned().capacity(), 1);
    assert_eq!(value.to_mut().capacity(), 29);
    let mut data = value.into_owned().take();
    assert_eq!(data, [77]);
    assert!(data.capacity() >= 29);
    // Replace the allocation through the exclusive wrapper. Dropping or
    // restoring the old vector at the end of this borrow would be wrong.
    assert_eq!(wire::Buffer::shared(&data).capacity(), 29);
    let mut replacement = Vec::with_capacity(57);
    replacement.push(255);
    replacement.push(0);
    let returned = std::mem::replace(wire::Buffer::edit(&mut data), wire::Buffer::make(replacement));
    assert_eq!(data.capacity(), 57);
    assert_eq!(data, [255, 0]);
    assert_eq!(returned.capacity(), 29);
    assert_eq!(returned.take(), [77]);
}
"#;

fn cow_provider(root: &Path) -> Result<Package> {
    package(root, &API.replace("impl Packet {", COW_API), COW_OWNER, COMPARE)
}

#[test]
fn cow_preserves_the_owner_operations() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    compare_packets(root, cow_provider(root)?, COW_CLIENT, b"packet bytes\nowner/77 vector\n")
}

#[test]
fn cow_rejects_a_test_only_owner_default() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let graph = graph::Graph::new();
    let resolver = Resolver::new(&graph)?;
    let owner = COW_OWNER.replace("impl Default for Buffer", "#[cfg(test)] impl Default for Buffer");
    let p = package(tmp.path(), &API.replace("impl Packet {", COW_API), &owner, COMPARE)?;
    let before = fs::read(p.src.join("lib.rs"))?;
    let error = apply(&p.src, "wire", &p, &resolver, "::bytes::Packet").unwrap_err();
    assert!(error.to_string().contains("byte owner varies under cfg(test)"), "{error:#}");
    assert_eq!(fs::read(p.src.join("lib.rs"))?, before);
    Ok(())
}

fn compare_packets(root: &Path, p: Package, source: &str, expected: &[u8]) -> Result<()> {
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let (label, _) = crate::emit::generate(root, "wire", &p, &BTreeMap::new(), &r)?;
    let stage = Package { src: root.join(label.trim_start_matches("//")).join("src"), ..p.clone() };
    let src = root.join("src");
    fs::create_dir(&src)?;
    let client = src.join("main.rs");
    fs::write(&client, source)?;
    let mut original = None;
    for (directory, library) in [("original", &p), ("projected", &stage)] {
        let dir = root.join(directory);
        fs::create_dir(&dir)?;
        let search = format!("dependency={}", dir.display());
        let imports = [format!("wire={}", dir.join("libwire.rlib").display())];
        compile(&mut crate::compare::reference_library(&dir, &search, "wire", library, &r)?)?;
        let binary = dir.join("packets");
        compile(
            Command::new("rustc")
                .args(["--target", graph::TARGET, "--edition=2024", "-O", "-L", &search, "--extern", &imports[0]])
                .arg(&client)
                .arg("-o")
                .arg(&binary),
        )?;
        let out = Command::new(&binary).output()?;
        ensure!(out.status.success() && out.stdout == expected && out.stderr.is_empty(), "{out:?}");
        ensure!(out == Command::new(&binary).output()?, "unstable packet fixture");
        if let Some(before) = &original {
            assert_eq!(before, &out);
        } else {
            let notes = overlay::driver(root, &[("wire", &label)], &imports, &search, &src, &r)?.context("no views")?;
            ensure!(notes["files"][0]["file"] == "main.rs", "missing packet projection");
            original = Some(out);
        }
    }
    Ok(())
}

#[test]
#[ignore = "uses stock Rattle and requires a strict executable verdict"]
fn public_packet_verdict() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    strict_packet(tmp.path(), provider(tmp.path())?, &driver())
}

#[test]
#[ignore = "uses stock Rattle and requires a strict copy-on-write executable verdict"]
fn public_cow_verdict() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let input = tmp.path().join("main.rs");
    fs::write(&input, COW_CLIENT)?;
    strict_packet(tmp.path(), cow_provider(tmp.path())?, &input)
}

#[test]
#[ignore = "builds two deliberately incorrect borrow proofs with stock Rattle"]
fn changed_vector_models_fail() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let (root, _) = crate::staging::workspace()?;
    let p = cow_provider(tmp.path())?;
    let (label, _) = crate::emit::generate(&root, "wire", &p, &BTreeMap::new(), &r)?;
    let positive = root.join(label.trim_start_matches("//"));
    let file = "proofs/ByteOwner.antt";
    let base = fs::read_to_string(positive.join(file))?;
    for (model, expected) in [("m", "left_of a.models"), ("(mut_now m)", "mut_now (left_of a.models)")] {
        let bad = tempfile::Builder::new().prefix("vector_loan_invalid_").tempdir_in(&root)?;
        let site = bad.path().join("wire");
        fs::create_dir_all(site.join("proofs"))?;
        crate::emit::copy(&positive.join("src"), &site.join("src"))?;
        for item in ["proofs/Lib.antt", "BUILD.bazel"] {
            fs::copy(positive.join(item), site.join(item))?;
        }
        let before = format!("\n          let z = wrap {model}\n");
        assert_eq!(base.matches(&before).count(), 1);
        fs::write(site.join(file), base.replace(&before, "\n          let z = wrap (number 42)\n"))?;
        let target = format!("//{}/wire", bad.path().file_name().unwrap().to_string_lossy());
        let out = Command::new("bazel").current_dir(&root).args(["build", "--jobs=1", &target]).output()?;
        let log = String::from_utf8(out.stderr)?;
        let comparison = format!("`wrap ({expected})` ≟ `wrap (number 42)`: does not hold");
        ensure!(
            out.status.code() == Some(1)
                && log.contains(&format!("/{file}:"))
                && log.contains(&comparison)
                && log.lines().filter(|s| s.starts_with("error:")).count() == 1
                && log.lines().any(|s| s == "found 1 error"),
            "wrong failure for vector model {model}: {log}"
        );
    }
    Ok(())
}

fn strict_packet(output: &Path, p: Package, source: &Path) -> Result<()> {
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let (root, _) = crate::staging::workspace()?;
    let (label, _) = crate::emit::generate(&root, "wire", &p, &BTreeMap::new(), &r)?;
    eprintln!("strict packet library {label}");
    crate::compare::run_units(&root, &[("wire".into(), &p, &label)], source, Default::default(), output, &r)?;
    let report: Value = serde_json::from_slice(&fs::read(output.join("comparison.json"))?)?;
    let client = report["client_label"].as_str().context("missing packet driver")?;
    let exe = root.join("bazel-bin").join(client.trim_start_matches("//")).join("driver_compare");
    ensure!(
        report["matched"] == true
            && report["byte_strings"]["files"][0]["file"] == "main.rs"
            && !exe.with_extension("unproved").try_exists()?
            && report["executables"]["rattle"]["sha256"] == crate::reports::digest(&exe.with_extension("verdict"))?,
        "missing strict packet verdict"
    );
    eprintln!("public packet verdict: {client}");
    Ok(())
}
