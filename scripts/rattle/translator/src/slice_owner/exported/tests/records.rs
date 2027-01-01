//! The release example has two owners. Exercise a different width,
//! one owner, different names and a distinct public API.
use super::*;
use std::process::Command;

const SOURCE: &str = r#"
use wire::Parcel;
#[derive(Clone,PartialEq,Eq,Hash,Debug)]
pub struct Line {
    pub body: Parcel,
    pub kind: u8,
    number: u32,
    pub live: bool,
    pub count: u16,
    pub more: Option<Box<Vec<u8>>>,
}
const _: () = assert!(size_of::<Line>() == 40);

#[derive(Default)]
struct Log(Vec<u8>);
impl core::hash::Hasher for Log {
    fn write(&mut self, bytes:&[u8]) { self.0.extend_from_slice(bytes); }
    fn finish(&self)->u64 { self.0.len() as u64 }
}
pub fn main() {
    for v in 0u8..=255 {
        let x = Line { body:Parcel(vec![b'#', v]), kind:v, number:0xABCD, live:v != 2,
            count:300, more: (v>0).then(||Box::new(vec![v,v])) };
        let ptr = x.body.0.as_ptr();
        let mut copy = x.clone();
        assert_eq!(x,copy);
        assert_ne!(ptr,copy.body.0.as_ptr());
        copy.number += 1;
        assert_ne!(x,copy);
        let mut trace=Log::default();
        core::hash::Hash::hash(&x,&mut trace);
        println!("{x:?} {copy:#?} {:?}",trace.0);
    }
}
"#;

fn execute(source: &Path, tmp: &Path) -> Result<Vec<u8>> {
    let out = tmp.join("line");
    let c = Command::new("rustc")
        .args(["-O", "--edition=2024", "--extern"])
        .arg(format!("wire={}", tmp.join("libwire.rlib").display()))
        .arg(source)
        .arg("-o")
        .arg(&out)
        .output()?;
    ensure!(c.status.success(), "compiling byte record: {}", String::from_utf8_lossy(&c.stderr));
    let run = Command::new(out).output()?;
    ensure!(run.status.success() && run.stderr.is_empty() && !run.stdout.is_empty(), "executing byte record");
    Ok(run.stdout)
}

#[test]
fn dense_record_keeps_offsets_and_derived_order() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let tmp = temp.path();
    let unit = |name: &str| -> Result<Package> {
        let src = tmp.join(name);
        fs::create_dir_all(&src)?;
        Ok(Package {
            src,
            edition: "2024".into(),
            profile: json!({"debug_assertions":false,"overflow_checks":false}),
            ..Default::default()
        })
    };
    let wire = unit("wire")?;
    let provider = wire.src.join("lib.rs");
    fs::write(
        &provider,
        r#"
        #[repr(transparent)]
        #[derive(Clone,Debug,Hash,PartialEq,Eq)]
        pub struct Parcel(pub Vec<u8>);
        impl PartialEq<[u8]> for Parcel {
            fn eq(&self,rhs:&[u8])->bool {self.0.as_slice() == rhs}
        }
    "#,
    )?;
    ensure!(
        Command::new("rustc")
            .args(["-O", "--edition=2024", "--crate-name=wire", "--crate-type=rlib", "--out-dir"])
            .arg(tmp)
            .arg(&provider)
            .status()?
            .success(),
        "failed to compile wire"
    );
    let mut client = unit("client")?;
    client.deps.insert("wire".into());
    let src = client.src.clone();
    let g = graph::Graph::from([("wire".into(), wire), ("client".into(), client)]);
    let r = Resolver::new(&g)?;
    let file = src.join("lib.rs");
    let inspect = |test| r.byte_strings("client", &g["client"], &src, test, "client");
    fs::write(&file, SOURCE)?;
    let plain = inspect(false)?;
    let tests = inspect(true)?;
    ensure!(
        plain.lines().filter(|l| l.starts_with("byte_layout\t")).count() == 1,
        "missing packing candidate: {plain}"
    );
    let keys = vector::Queries {
        owner_comparisons: BTreeSet::from(["wire::Parcel|core::cmp::PartialEq|[u8]".into()]),
        ..Default::default()
    };
    let plan = |facts: &[&str], config: &vector::Queries| -> Result<consumer::Plan> {
        let mut p = consumer::Plan::default();
        for fact in facts {
            p.add(&src, fact, "wire::Packet", config)?;
        }
        Ok(p)
    };
    let before = execute(&file, tmp)?;
    let apply = |p: consumer::Plan| p.rewrite(&src, "wire::Packet", Some("wire"));
    assert!(apply(plan(&[&plain], &keys)?)?.is_empty());
    assert!(apply(plan(&[&plain, &tests], &Default::default())?)?.is_empty());
    assert!(plan(&[&plain, &plain], &keys).is_err());
    let altered = tests.replace("number:", "counter:");
    assert!(plan(&[&plain, &altered], &keys).is_err());
    let changes = apply(plan(&[&plain, &tests], &keys)?)?;
    let record = &changes[0]["byte_records"][0];
    assert_eq!(record["size"], 40);
    assert_eq!(record["drop_order"], json!(["body", "more"]));
    assert_eq!(record["derives"], json!(["Clone", "Debug", "Eq", "Hash", "PartialEq"]));
    assert_eq!(record["offsets"]["body"], 0);
    assert_eq!(record["offsets"]["more"], 24);
    assert_eq!(fs::read_to_string(&file)?.matches("offset_of!(").count(), 6);
    assert_eq!(fs::read_to_string(&file)?.matches("#[repr(C)]").count(), 1);
    for test in [false, true] {
        r.check_lints("client", &g["client"], &src, test)?;
        assert!(!inspect(test)?.contains("byte_layout\t"));
    }
    assert_eq!(execute(&file, tmp)?, before);
    for text in [
        SOURCE.replace("const _: () = assert!(size_of::<Line>() == 40);", ""),
        SOURCE.replace("const _: ()", "#[cfg(any())] const _: ()"),
        SOURCE.replace("const _: ()", "const fn size_of<T>() -> usize { 40 } const _: ()"),
        SOURCE.replace("pub struct Line", "#[repr(C)] pub struct Line").replace("== 40", "== 48"),
        SOURCE.replace("pub struct Line", "#[non_exhaustive] pub struct Line"),
        SOURCE.to_owned() + "impl Drop for Line { fn drop(&mut self) {} }",
        SOURCE
            .replace("pub more: Option<Box<Vec<u8>>>,", "")
            .replace("pub body: Parcel,", "pub more: Option<Box<Vec<u8>>>, pub body: Parcel,"),
    ] {
        fs::write(&file, &text)?;
        let args = [inspect(false)?, inspect(true)?];
        assert!(apply(plan(&[&args[0], &args[1]], &keys)?)?.is_empty());
        assert_eq!(fs::read_to_string(&file)?, text);
    }
    Ok(())
}
