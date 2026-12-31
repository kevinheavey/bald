use super::*;
use crate::{
    emit,
    graph::{self, Graph},
};

const PROVIDER: &str = r#"
#[repr(transparent)]
pub struct Packet { pub(crate) data: [u8] }
impl Packet {
    pub fn read(input: &[u8])->&Self { unsafe { &*(input as *const [u8] as *const Self) } }
    pub fn edit(input: &mut [u8])->&mut Self { unsafe { &mut *(input as *mut [u8] as *mut Self) } }
    pub fn wrap(bytes:Box<[u8]>)->Box<Self>{unsafe{Box::from_raw(Box::into_raw(bytes) as *mut Self)}}
    pub fn unpack(packet:Box<Self>)->Box<[u8]>{unsafe{Box::from_raw(Box::into_raw(packet) as *mut [u8])}}
    pub fn raw(&self)->&[u8]{&self.data}
}
"#;
const CONSUMER: &str = r#"
mod bytes;
use bytes::Packet;
pub fn view(x:&[u8])->&[u8]{ Packet::read(x).raw() }
pub fn change(x:&mut [u8]) {
   let a=Packet::edit(x);
   if !a.data.is_empty(){a.data[0]=123;}
}
pub fn transfer(x:Box<[u8]>)->Box<[u8]>{Packet::unpack(Packet::wrap(x))}
"#;

fn package(root: &Path, provider: &str, consumer: &str) -> Result<Package> {
    let src = root.join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), consumer)?;
    fs::write(src.join("bytes.rs"), provider)?;
    Ok(Package {
        src,
        edition: "2021".into(),
        profile: json!({"debug_assertions":false,"overflow_checks":false}),
        features: vec!["alloc".into()],
        ..Default::default()
    })
}

#[test]
fn views_and_owner_are_distinct() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = package(tmp.path(), PROVIDER, CONSUMER)?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let (label, changes) = emit::generate(tmp.path(), "packets", &p, &BTreeMap::new(), &r)?;
    let edit = changes.iter().find(|v| v["rule"] == "private slice ownership").context("missing owner")?;
    for mode in ["Shared", "Unique", "Owned"] {
        assert_eq!(edit["layouts"][mode], json!([16, 8]));
    }
    for build in ["library", "test"] {
        assert!(edit[build]["uses"].as_u64().unwrap() >= 5);
    }
    let src = tmp.path().join(label.trim_start_matches("//")).join("src");
    let code = fs::read_to_string(src.join("bytes.rs"))?;
    for ty in ["__BaldSharedPacket", "__BaldUniquePacket", "__BaldOwnedPacket"] {
        assert!(code.contains(ty));
    }
    for operation in ["unsafe", "Box::", "clone(", "to_vec(", "into_boxed_slice("] {
        assert!(!code.contains(operation));
    }
    assert_eq!(fs::read_to_string(src.join("lib.rs"))?, CONSUMER);
    assert_eq!(fs::read_to_string(p.src.join("bytes.rs"))?, PROVIDER);
    Ok(())
}

#[test]
fn refuse_aliases_extra_methods_indirect_and_observable_access() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let reject = |source: &str, consumer: &str, reason: &str| -> Result<()> {
        let p = package(tmp.path(), source, consumer)?;
        let err = emit::generate(tmp.path(), "packets", &p, &BTreeMap::new(), &r).unwrap_err();
        ensure!(format!("{err:#}").contains(reason), "expected {reason}: {err:#}");
        Ok(())
    };
    for (extra, reason) in [
        ("fn escaped(v:&Packet)->usize{v.data.len()}", "explicit carrier type"),
        (
            "fn different(x:&[u8])->usize{let p=Packet::read(x);core::mem::size_of_val(&p.data)}",
            "unrecognized slice field use",
        ),
        ("fn other(x:&[u8]){let f=Packet::read;let _=f(x);}", "indirect owner method"),
        ("#[cfg(test)] fn extra(v:&Packet)->usize{v.data.len()}", "explicit carrier type"),
        ("fn observe(x:&[u8]){let f=Packet::read(x);let _=core::mem::size_of_val(f);}", "carrier"),
        ("impl Drop for Packet{fn drop(&mut self){}}", "trait implementation"),
        ("impl Packet{fn extra(&self){}}", "additional slice owner implementation"),
    ] {
        reject(PROVIDER, &format!("{CONSUMER}\n{extra}"), reason)?;
    }
    reject(PROVIDER, &CONSUMER.replace("use bytes::Packet;", "pub use bytes::Packet;"), "externally visible")?;
    reject(&PROVIDER.replace("as *const [u8]", "as *const [u8] as *const [u8]"), CONSUMER, "raw slice conversion")?;
    reject(
        &PROVIDER.replace("Box::into_raw(packet)", "Box::into_raw({let p=packet;p})"),
        CONSUMER,
        "raw box transfer",
    )?;
    reject(
        PROVIDER,
        &format!(
            "{CONSUMER}\n#[cfg(test)] impl Eq for Packet{{}}\n#[cfg(test)] impl PartialEq for Packet{{fn eq(&self,_:&Self)->bool{{true}}}}"
        ),
        "trait implementation",
    )?;
    Ok(())
}

const LOCKED_CLIENT: &str = r#"
extern crate alloc;
mod bytes;
use bytes::BStr;
pub fn observe(v:&[u8])->&[u8]{ BStr::new(v).as_bytes() }
pub fn from_str(v:&str)->&[u8]{ BStr::new(v).as_bytes() }
pub fn edit(v:&mut[u8]){
 let b=BStr::new_mut(v);
 if b.bytes.len()>1 { b.bytes[1]=0x80; }
}
pub fn cycle(v:Box<[u8]>)->Box<[u8]>{
 let b=BStr::from_boxed_bytes(v);
 BStr::into_boxed_bytes(b)
}
"#;

#[test]
#[ignore = "requires locked bstr source, staged Rattle and Bazel"]
fn locked_byte_slice_module() -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let key = "bstr@1.13.1";
    let graph = graph::load(repo, &[key.into()], false, &["--release".into()])?;
    let source = graph[&graph::root_key(&graph, key)?].src.join("bstr.rs");
    let original = fs::read_to_string(&source)?;
    let tmp = tempfile::tempdir()?;
    let p = package(tmp.path(), &original, LOCKED_CLIENT)?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let (root, _) = crate::staging::workspace()?;
    let (label, changes) = emit::generate(&root, "packets", &p, &BTreeMap::new(), &r)?;
    let record =
        changes.iter().find(|v| v["rule"] == "private slice ownership").context("missing private slice ownership")?;
    assert_eq!(record["methods"].as_object().unwrap().len(), 7);
    ensure!(changes.iter().any(|v| v["mutable"] == 1 && v["views"] == 2), "missing byte input adaptation: {changes:?}");
    let client = tmp.path().join("client.rs");
    fs::write(
        &client,
        r#"
fn main(){
    let mut checked=0usize;
    for n in 0..66usize{
        let mut bytes=Vec::<u8>::new();
        for i in 0..n{bytes.push((i*13+131) as u8);}
        let mut data=bytes.into_boxed_slice();
        let original=data.as_ptr();
        for offset in 0..=n{
            let x=&data[offset..];
            let view=packets::observe(x);
            assert_eq!(view.as_ptr(),x.as_ptr());
            assert_eq!(view,x);
            checked+=1;
        }
        packets::edit(&mut data[..]);
        let returned=packets::cycle(data);
        assert_eq!(returned.as_ptr(),original);
        assert_eq!(returned.len(),n);
        for i in 0..n{
            assert_eq!(returned[i],if i==1 {0x80} else {(i*13+131) as u8});
        }
    }
    let s="Hello \u{03c0}";
    let shared=packets::from_str(s);
    assert_eq!(shared,s.as_bytes());
    assert_eq!(shared.as_ptr(),s.as_bytes().as_ptr());
    println!("{checked}");
}"#,
    )?;
    crate::compare::run_units(&root, &[("packets".into(), &p, &label)], &client, Default::default(), tmp.path(), &r)?;
    assert_eq!(fs::read_to_string(source)?, original);
    Ok(())
}
