use super::*;

const DEFS: &str = r#"
#[repr(transparent)]
#[derive(Clone,Copy)]
struct Slot(u32);
#[repr(transparent)]
#[derive(Clone,Copy)]
pub(crate) struct Code(Slot);
impl Code {
    pub(crate) fn new(x:u32) -> Self { Self(Slot(x)) }
    pub(crate) fn value(self) -> u32 { self.0.0 }
}
impl Default for Code {
    fn default() -> Self { Self::new(0x80000001) }
}
"#;

const CONTAINER: &str = r#"
mod keys;
use keys::Code as Identifier;

#[repr(packed)]
#[derive(Clone,Copy,Default)]
pub(crate) struct Transition {
    byte: u8, next: Identifier, link: Identifier,
}

pub fn roundtrip(x:u32, y:u32)->(u32,u32,u32,u8) {
    let next = Identifier::new(x);
    let a = Transition { byte:7, next, link: Identifier::new(y) };
    let mut b = Transition::default();
    let original=b.link;
    b.link=a.next;
    b.next=a.link;
    (original.value(), b.next.value(), b.link.value(), a.byte)
}
pub fn size()->usize { core::mem::size_of::<Transition>() }
pub fn align()->usize { core::mem::align_of::<Transition>() }
pub const FIRST:usize = core::mem::offset_of!(Transition,next);
pub const SECOND:usize = core::mem::offset_of!(Transition,link);

#[cfg(test)]
fn test_set(x:&mut Transition, k:Identifier) { x.link=k; }
"#;
const CHECK: &str = r#"
fn main(){
    assert_eq!(packed_ids::size(),9);
    assert_eq!(packed_ids::align(),1);
    assert_eq!(packed_ids::FIRST,1);
    assert_eq!(packed_ids::SECOND,5);
    let mut sum=0u64;
    for i in 0..256u32 {
        let x=i*0x01010101;
        let y= !x;
        let (d,v,w,b)=packed_ids::roundtrip(x,y);
        assert_eq!(d,0x80000001);
        assert_eq!(v,y);
        assert_eq!(w,x);
        assert_eq!(b,7);
        sum+=u64::from(v)+u64::from(w);
    }
    println!("{}",sum);
}
"#;

fn graph(path: &Path, container: &str, defs: &str) -> Result<Graph> {
    let p = source(path, "packed_ids", container)?;
    fs::write(p.src.join("keys.rs"), defs)?;
    Ok(Graph::from([("packed_ids".into(), p)]))
}

fn exercise(root: &Path, dir: &Path, strict: bool) -> Result<()> {
    let g = graph(dir, CONTAINER, DEFS)?;
    let p = &g["packed_ids"];
    let resolver = Resolver::new(&g)?;
    let (label, changes) = emit::generate(root, "packed_ids", p, &BTreeMap::new(), &resolver)?;
    let report = changes.iter().find(|c| c["rule"] == "packed integer records").context("missing packed report")?;
    assert_eq!(report["rust_layout"], json!(["packed_ids::Transition"]));
    assert_eq!(report["nominal_types"], json!(["packed_ids::keys::Code", "packed_ids::keys::Slot"]));
    let generated = root.join(&label[2..]).join("src");
    let keys = fs::read_to_string(generated.join("keys.rs"))?;
    assert_eq!(keys.matches("struct __BaldWireIdCode(").count(), 1);
    assert!(keys.contains("struct Slot(u32)") && !keys.contains("unsafe"));
    let record = fs::read_to_string(generated.join("lib.rs"))?;
    assert!(record.contains("offset_of!(Transition, next) == 1"));
    assert!(record.contains("offset_of!(Transition, link) == 5"));
    assert_eq!(fs::read_to_string(p.src.join("keys.rs"))?, DEFS);
    fs::write(dir.join("client.rs"), CHECK)?;
    if strict {
        crate::compare::run_units(
            root,
            &[("packed_ids".into(), p, &label)],
            &dir.join("client.rs"),
            Default::default(),
            dir,
            &resolver,
        )?;
    } else {
        for src in [&p.src, &generated] {
            let file = dir.join("libpacked_ids.rlib");
            ensure!(
                Command::new("rustc")
                    .args(["--edition=2024", "--crate-type=lib", "--crate-name=packed_ids"])
                    .arg(src.join("lib.rs"))
                    .arg("-o")
                    .arg(&file)
                    .status()?
                    .success(),
                "packed ID compilation failed"
            );
            let exe = dir.join("check");
            ensure!(
                Command::new("rustc")
                    .args(["--edition=2024", "--extern", &format!("packed_ids={}", file.display())])
                    .arg(dir.join("client.rs"))
                    .arg("-o")
                    .arg(&exe)
                    .status()?
                    .success(),
                "client compilation failed"
            );
            let output = Command::new(exe).output()?;
            ensure!(
                output.status.success() && output.stdout == b"1099511627520\n" && output.stderr.is_empty(),
                "wrong ID values"
            );
        }
    }
    Ok(())
}

#[test]
fn private_tuple_ids_and_nonzero_defaults() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    exercise(tmp.path(), tmp.path(), false)
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn checked_packed_ids() -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    let tmp = tempfile::tempdir()?;
    exercise(&root, tmp.path(), true)
}

#[test]
fn reject_public_unstable_layouts_and_custom_fields() -> Result<()> {
    for (record, defs, expected) in [
        (
            CONTAINER.replace("pub(crate) struct Transition", "pub struct Transition"),
            DEFS.into(),
            "unsupported packed layout",
        ),
        (CONTAINER.into(), DEFS.replacen("#[repr(transparent)]", "", 1), "unsupported packed layout"),
        (CONTAINER.replace("packed)]", "packed(2))]"), DEFS.into(), "unsupported packed layout"),
        (
            format!("{CONTAINER}\nfn f(x:&Transition)->*const Identifier {{ &raw const x.next }}"),
            DEFS.into(),
            "packed address",
        ),
        (
            format!("{CONTAINER}\nfn f(Transition{{link,..}}:Transition)->Identifier {{ link }}"),
            DEFS.into(),
            "packed pattern",
        ),
        (
            CONTAINER.replace("Clone,Copy,Default", "Clone,Copy,Default,PartialEq"),
            DEFS.replace("Clone,Copy", "Clone,Copy,PartialEq"),
            "unsupported derive",
        ),
    ] {
        let dir = tempfile::tempdir()?;
        let g = graph(dir.path(), &record, &defs)?;
        let resolver = Resolver::new(&g)?;
        let err = emit::generate(dir.path(), "packed_ids", &g["packed_ids"], &BTreeMap::new(), &resolver).unwrap_err();
        ensure!(format!("{err:#}").contains(expected), "expected {expected}, got {err:#}");
    }
    Ok(())
}
