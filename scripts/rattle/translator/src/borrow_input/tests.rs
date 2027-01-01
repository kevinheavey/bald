use super::*;
use crate::{emit, graph::Graph};
use std::process::Command;

const SOURCE: &str = r#"
#![forbid(unsafe_code)]
#![deny(warnings)]
pub struct View<'h> {
    pub bytes: &'h [u8],
    pub len: usize,
}

impl<'h> View<'h> {
    #[inline]
    pub fn new<H: ?Sized + AsRef<[u8]>>(haystack: &'h H) -> View<'h> {
        View {
            bytes: haystack.as_ref(),
            len: haystack.as_ref().len(),
        }
    }
}

impl<'h, H: ?Sized + AsRef<[u8]>> From<&'h H> for View<'h> {
    #[inline]
    fn from(haystack: &'h H) -> Self {
        View::new(haystack)
    }
}

pub fn make<'a,T: 'a + AsRef<[u8]> + ?Sized>(x:&'a T)->View<'a> {
    View::new(x)
}
pub fn from_text(s:&str)->View<'_>{View::new(s)}
pub fn from_slice(s:&[u8])->View<'_>{s.into()}

pub struct Unique<'a>(pub &'a mut [u8]);
impl Unique<'_> {
    pub(crate) fn wrap<B: ?Sized + AsMut<[u8]>>(bytes: &mut B) -> Unique<'_> {
        Unique(bytes.as_mut())
    }
}
pub fn unique(s:&mut [u8])->Unique<'_>{Unique::wrap(s)}
pub fn writable<T: ?Sized + AsMut<[u8]>>(x:&mut T)->&mut [u8]{x.as_mut()}
pub fn shared<T: ?Sized + AsRef<[u8]>>(x:&T)->&[u8]{x.as_ref()}

pub struct Table<V>(pub V,pub V);
impl<V> Table<V> {
    pub fn get<Q: AsRef<[u8]> + ?Sized>(&self, key: &Q) -> Option<&V> {
        let bytes = key.as_ref();
        if bytes == b"one" { Some(&self.0) }
        else if bytes == b"second" { Some(&self.1) }
        else { None }
    }
    pub fn has<Q: ?Sized + AsRef<[u8]>>(&self, key: &Q) -> bool {
        self.get(key).is_some()
    }
}
impl<V,Q: AsRef<[u8]> + ?Sized> std::ops::Index<&Q> for Table<V> {
    type Output = V;
    fn index(&self, key: &Q) -> &V {
        self.get(key).expect("no cache entry")
    }
}
"#;

const CHECK: &str = r#"
use borrower::View;
use std::cell::Cell;

struct Alternating(Cell<bool>);
struct Counted {
    bytes: [u8; 3],
    views: usize,
}
impl AsMut<[u8]> for Counted {
    fn as_mut(&mut self) -> &mut [u8] {
        self.views += 1;
        &mut self.bytes[1..]
    }
}
impl AsRef<[u8]> for Alternating {
    fn as_ref(&self) -> &[u8] {
        let old = self.0.get();
        self.0.set(!old);
        if old { b"second" } else { b"one" }
    }
}
fn check<'a,I:Into<View<'a>>>(arg:I,bytes:&[u8]){
    let view = arg.into();
    assert_eq!(view.bytes,bytes);
    assert_eq!(view.bytes.as_ptr(),bytes.as_ptr());
    assert_eq!(view.len,bytes.len());
}
fn main(){
    let s=String::from("text");
    let text=s.as_str();
    let v=Vec::from([1u8,0,255,4]);
    let bytes=&v[1..];
    check(text,text.as_bytes());
    check(bytes,bytes);
    check(&s,s.as_bytes());
    check(&v,&v);
    check(b"abc",b"abc");
    let a=borrower::from_text(text);
    let b=borrower::from_slice(bytes);
    let c=borrower::make(bytes);
    assert_eq!(a.bytes.as_ptr(),text.as_bytes().as_ptr());
    assert_eq!(b.bytes.as_ptr(),bytes.as_ptr());
    assert_eq!(c.bytes.as_ptr(),bytes.as_ptr());
    let input=Alternating(Cell::new(false));
    let got=borrower::make(&input);
    assert_eq!(got.bytes,b"one");
    assert_eq!(got.len,6);
    assert!(!input.0.get());
    let table=borrower::Table(37,41);
    let retained={ let key=String::from("one"); &table[&key] };
    assert_eq!(*retained,37);
    assert_eq!(table["second"],41);
    assert_eq!(table[b"one"],37);
    assert_eq!(table[&b"_second"[1..]],41);
    assert_eq!(table[&input],37);
    assert!(input.0.get());
    assert_eq!(table[&input],41);
    assert!(!input.0.get());
    assert!(table.get(bytes).is_none());
    assert!(!table.has(bytes));
    assert!(table.has("one"));
    assert_eq!(borrower::shared(text).as_ptr(),text.as_bytes().as_ptr());
    let mut custom=Counted{bytes:[255,1,2],views:0};
    let second=custom.bytes[1..].as_ptr();
    let view=borrower::writable(&mut custom);
    assert_eq!(view.as_ptr(),second);
    view[0]=8;
    assert_eq!(custom.views,1);
    assert_eq!(custom.bytes,[255,8,2]);
    let mut data=vec![23u8,0,255,9];
    let start=data.as_ptr();
    borrower::writable(&mut data[..])[1]=17;
    borrower::unique(&mut data[1..]).0[1]=5;
    borrower::writable(&mut data)[3]=4;
    assert_eq!(data.as_ptr(),start);
    assert_eq!(&data[..],&[23,17,5,4]);
    assert!(borrower::writable(&mut data[2..2]).is_empty());
    println!("{} {} {} {}",a.len,b.len,c.len,got.len);
}
"#;

fn setup(dir: &Path, code: &str) -> Result<Graph> {
    let src = dir.join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), code)?;
    let p = Package {
        src,
        edition: "2024".into(),
        profile: json!({"debug_assertions":false,"overflow_checks":false}),
        ..Default::default()
    };
    Ok(Graph::from([("borrower".into(), p)]))
}

fn exercise(root: &Path, dir: &Path, strict: bool) -> Result<()> {
    let g = setup(dir, SOURCE)?;
    let p = &g["borrower"];
    let r = Resolver::new(&g)?;
    let (label, rules) = emit::generate(root, "borrower", p, &BTreeMap::new(), &r)?;
    let rule = rules.iter().find(|v| v["rule"] == "borrowed byte inputs").context("missing input edit")?;
    assert_eq!(rule["parameters"], 9);
    assert_eq!(rule["views"], 6);
    assert_eq!(rule["mutable"], 2);
    assert_eq!(rule["forwarded"], 4);
    assert_eq!(rule["from"], 1);
    assert_eq!(rule["indices"], 1);
    assert_eq!(rule["key_parameters"], 3);
    let src = root.join(label.trim_start_matches("//")).join("src");
    assert!(fs::read_to_string(src.join("lib.rs"))?.contains(HELPER));
    assert!(fs::read_to_string(src.join("lib.rs"))?.contains(UNIQUE));
    assert!(fs::read_to_string(src.join("lib.rs"))?.contains(KEY));
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, SOURCE);
    let client = dir.join("client.rs");
    fs::write(&client, CHECK)?;
    if strict {
        return crate::compare::run_units(
            root,
            &[("borrower".into(), p, &label)],
            &client,
            Default::default(),
            dir,
            &r,
        );
    }
    let missing = r#"if std::env::args().len() > 1 { let _ = table[bytes]; }"#;
    fs::write(&client, CHECK.replace("    println!", &format!("{missing}\n    println!")))?;
    for input in [&src, &p.src] {
        let lib = dir.join("libborrower.rlib");
        ensure!(
            Command::new("rustc")
                .args(["--edition=2024", "--crate-type=lib", "--crate-name=borrower"])
                .arg(input.join("lib.rs"))
                .arg("-o")
                .arg(&lib)
                .status()?
                .success(),
            "shared input compilation failed"
        );
        let exe = dir.join("check");
        ensure!(
            Command::new("rustc")
                .args(["--edition=2024", "--extern"])
                .arg(format!("borrower={}", lib.display()))
                .arg(&client)
                .arg("-o")
                .arg(&exe)
                .status()?
                .success(),
            "client failed"
        );
        let out = Command::new(&exe).output()?;
        ensure!(
            out.status.success() && out.stderr.is_empty() && out.stdout == b"4 3 3 6\n",
            "byte view mismatch: {out:?}"
        );
        let failed = Command::new(&exe).arg("missing").output()?;
        ensure!(
            !failed.status.success() && String::from_utf8_lossy(&failed.stderr).contains("no cache entry"),
            "missing key: {failed:?}"
        );
    }
    Ok(())
}

#[test]
fn shared_inputs_and_observable_conversions() -> Result<()> {
    let dir = tempfile::tempdir()?;
    exercise(dir.path(), dir.path(), false)
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn checked_borrow_returns() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    exercise(&root, dir.path(), true)
}

#[test]
fn reject_namesakes_other_uses_and_incomplete_chains() -> Result<()> {
    let dir = tempfile::tempdir()?;
    for code in [
        "trait Index<K>{type Output; fn index(&self,k:K)->&Self::Output;} struct T(u8); impl<Q:?Sized+AsRef<[u8]>> Index<&Q> for T{type Output=u8;fn index(&self,k:&Q)->&u8{let _=k.as_ref(); &self.0}}",
        "struct T(u8); impl<Q:?Sized+AsRef<[u8]>> std::ops::Index<&Q> for T{type Output=u8;fn index(&self,k:&Q)->&u8{let _=core::any::type_name::<Q>();let _=k.as_ref(); &self.0}}",
        "struct T(u8); impl<'k,Q:?Sized+AsRef<[u8]>> std::ops::Index<&'k Q> for T{type Output=u8;fn index(&self,k:&'k Q)->&u8{let _=k.as_ref(); &self.0}}",
        "pub struct T(u8); impl T {pub fn check<'a,Q:?Sized+AsRef<[u8]>>(&self,k:&'a Q)->&'a [u8]{k.as_ref()}} impl<Q:?Sized+AsRef<[u8]>> std::ops::Index<&Q> for T{type Output=u8;fn index(&self,k:&Q)->&u8{let _=self.check(k); &self.0}}",
        "pub trait AsMut<T:?Sized>{fn as_mut(&mut self)->&mut T;} pub fn f<B:?Sized+AsMut<[u8]>>(x:&mut B)->&mut [u8]{x.as_mut()}",
        "pub fn f<B:?Sized+AsMut<[u8]>>(x:&mut B)->&mut [u8]{let _=x.as_mut();x.as_mut()}",
        "pub fn f<B:?Sized+AsMut<[u8]>>(x:&mut B)->usize{let mut n=0;for _ in 0..3{n+=x.as_mut().len();}n}",
        "pub fn f<B:?Sized+AsMut<[u8]>>(x:&mut B)->usize{(0..2).map(|_|x.as_mut().len()).sum()}",
        "pub fn f<B:?Sized+AsMut<[u8]>>(x:&mut B)->&mut [u8]{#[cfg(test)]let _=core::mem::size_of_val(x);x.as_mut()}",
        "pub fn f<B:?Sized+AsMut<[u8]>>(x:&mut B)->&mut [u8]{let _=core::any::type_name::<B>();x.as_mut()}",
        "pub fn f<B:?Sized+AsRef<[u8]>>(x:&B,n:usize)->&[u8]{ &x.as_ref()[n..] }",
        "pub trait AsRef<T:?Sized>{fn as_ref(&self)->&T;} pub fn f<'a,B:?Sized+AsRef<[u8]>>(x:&'a B)->&'a [u8]{x.as_ref()}",
        "pub fn f<'a,B:?Sized+AsRef<[u8]>>(x:&'a B)->&'a [u8]{let _=core::any::type_name::<B>();x.as_ref()}",
        "pub fn f<'a,B:?Sized+AsRef<[u8]>>(x:&'a B)->&'a [u8]{let _=core::mem::size_of_val(x);x.as_ref()}",
        "pub fn f<'a,B:?Sized+AsRef<[u8]>>(x:&'a B)->&'a [u8]{#[cfg(test)]let _=core::mem::size_of_val(x);x.as_ref()}",
        "fn hidden<'a,B:?Sized+AsRef<[u8]>>(x:&'a B)->&'a [u8]{x.as_ref()} pub fn f<'a,B:?Sized+AsRef<[u8]>>(x:&'a B)->&'a [u8]{hidden(x)}",
    ] {
        let g = setup(dir.path(), code)?;
        let p = &g["borrower"];
        let r = Resolver::new(&g)?;
        let first = r.discover("borrower", p, &p.src)?;
        assert!(apply(&p.src, "borrower", p, &r, &first, &[])?.is_none(), "{code}");
        assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, code);
    }
    Ok(())
}

// In a closed set of implementations the same default body is used for
// both slices and arrays. Explicit receivers keep the output lifetime.
#[test]
fn byte_defaults_require_sealing_and_no_overrides() -> Result<()> {
    let source = r#"
mod private { pub trait Seal {} }
impl private::Seal for [u8] {}
impl<const N:usize> private::Seal for [u8;N] {}
pub trait Search: private::Seal {
    fn bytes(&self)->&[u8];
    fn needle<'a,B:?Sized+AsRef<[u8]>>(&self, x:&'a B)->&'a [u8] { x.as_ref() }
    fn prefix<'a,B:?Sized+AsRef<[u8]>>(&'a self, x:&B)->&'a [u8] {
        &self.bytes()[..x.as_ref().len()]
    }
}
impl Search for [u8] {fn bytes(&self)->&[u8]{self}}
impl<const N:usize> Search for [u8;N] {fn bytes(&self)->&[u8]{self}}
#[allow(non_snake_case)]
pub fn Input<Input:?Sized+AsRef<[u8]>>(x:&Input)->&[u8]{x.as_ref()}
pub fn exercise(x:&[u8])->&[u8] { x.prefix(Input("abc")) }
"#;
    let root = tempfile::tempdir()?;
    let case = |code: &str, expected: usize| -> Result<()> {
        let tmp = tempfile::tempdir_in(root.path())?;
        let graph = setup(tmp.path(), code)?;
        let p = &graph["borrower"];
        let r = Resolver::new(&graph)?;
        let src = tmp.path().join("copy");
        crate::emit::copy(&p.src, &src)?;
        let records = r.discover("borrower", p, &src)?;
        let report = apply(&src, "borrower", p, &r, &records, &[])?.context("missing shared conversion")?;
        assert_eq!(report["parameters"], expected);
        let text = fs::read_to_string(src.join("lib.rs"))?;
        assert_eq!(text.contains("?Sized"), expected != 3);
        ensure!(fs::read_to_string(p.src.join("lib.rs"))? == code, "changed reference source");
        Ok(())
    };
    case(source, 3)?;
    case(&source.replace("mod private", "pub mod private"), 1)?;
    case(&source.replace("trait Search: private::Seal", "trait Search"), 1)?;
    case(
        &source
            .replace("impl private::Seal for [u8] {}", "impl<T:?Sized> private::Seal for T {}")
            .replace("impl<const N:usize> private::Seal for [u8;N] {}", ""),
        1,
    )?;
    case(
        &source.replace(
            "impl Search for [u8] {",
            "impl Search for [u8] {fn needle<'a,B:?Sized+AsRef<[u8]>>(&self, x:&'a B)->&'a [u8]{x.as_ref()}",
        ),
        2,
    )?;
    Ok(())
}
