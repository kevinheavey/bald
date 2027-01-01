use super::*;
use crate::{emit, graph::Graph};

const SAMPLE: &str = r#"
#[repr(transparent)]
#[derive(PartialEq,Eq)]
pub struct Words { data:[u16] }

impl Words {
    pub fn view(input:&[u16])->&Self{
        unsafe { &*(input as *const [u16] as *const Words) }
    }
    pub fn words(&self)->&[u16]{ &self.data }
    pub fn count(&self)->usize{
        let data:&[u16]=self.data.as_ref();
        data.len()
    }
    pub fn at(&self,n:usize)->u16{self.words()[n]}
}

pub struct Packet<const N:usize>(pub [u16;N]);
impl<const N:usize> Packet<N>{
    pub fn view(&self)->&Words{Words::view(&self.0)}
    pub fn total(&self)->usize{self.count()}
}
impl<const N:usize> core::ops::Deref for Packet<N>{
    type Target=Words;
    fn deref(&self)->&Words{self.view()}
}
impl<const N:usize> AsRef<Words> for Packet<N>{
    fn as_ref(&self)->&Words{self.view()}
}
impl<const N:usize> core::borrow::Borrow<Words> for Packet<N>{
    fn borrow(&self)->&Words{self.view()}
}
impl<const N:usize> PartialEq<Packet<N>> for Words {
    fn eq(&self, other:&Packet<N>)->bool { self.words()==other.view().words() }
}
pub fn bytes<'a>(value:&'a Words)->&'a [u16]{value.words()}
"#;

fn unit(root: &Path, name: &str, source: &str, deps: &[&str]) -> Result<Package> {
    let src = root.join(name);
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), source)?;
    Ok(Package {
        src,
        edition: "2024".into(),
        profile: json!({"debug_assertions":false,"overflow_checks":false}),
        deps: deps.iter().map(|v| v.to_string()).collect(),
        ..Default::default()
    })
}

#[test]
fn public_slice_rechecks_every_client() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let mut graph = Graph::new();
    graph.insert("words".into(), unit(root, "words", SAMPLE, &[])?);
    graph.insert(
        "client".into(),
        unit(root, "client", "pub fn total(x:&words::Packet<3>)->usize{x.total()}", &["words"])?,
    );
    graph.insert(
        "reader".into(),
        unit(root, "reader", "pub fn count(x:&words::Packet<3>)->usize{client::total(x)}", &["words", "client"])?,
    );
    graph.insert("facade".into(), unit(root, "facade", "pub use client::total;", &["client"])?);
    let r = Resolver::new(&graph)?;
    let mut labels = BTreeMap::new();
    for key in ["words", "client", "reader", "facade"] {
        let (label, changes) = emit::generate(root, key, &graph[key], &labels, &r)?;
        if key == "words" {
            let view =
                changes.iter().find(|v| v["rule"] == "public named slice view").context("missing slice evidence")?;
            assert_eq!(view["size"], 16);
            assert_eq!(view["align"], 8);
            assert_eq!(view["delegates"].as_object().unwrap().len(), 3);
            assert_eq!(view["library"]["field_reads"], 2);
            let code = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
            assert!(code.contains("DerefUnsized as Deref"));
            assert!(!code.contains("as *const Words"));
            assert!(code.contains("data:&'__view [u16]"));
        } else {
            assert!(
                changes
                    .iter()
                    .any(|v| v["rule"] == "named slice client" && v["replay"]["providers"] == json!(["words"]))
            );
        }
        labels.insert(key.into(), label);
    }
    let fresh = Resolver::new(&graph)?;
    let failure = emit::generate(root, "client", &graph["client"], &labels, &fresh).unwrap_err();
    assert!(format!("{failure:#}").contains("missing fresh metadata"), "{failure:#}");
    let f = graph["client"].src.join("lib.rs");
    for extra in ["", "#[cfg(test)]"] {
        fs::write(&f, format!("{extra} pub fn borrow(x:&words::Packet<3>)->&words::Words{{x.view()}}"))?;
        let failure = emit::generate(root, "client", &graph["client"], &labels, &r).unwrap_err();
        assert!(format!("{failure:#}").contains("checking client against named views"), "{failure:#}");
    }
    Ok(())
}

#[test]
fn explicit_projection_refusals() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let p = unit(root, "words", SAMPLE, &[])?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    for (extra, reason) in [
        ("pub fn mutable(v:&mut Words)->&mut Words{v}", "direct shared reference"),
        ("pub extern \"C\" fn foreign(v:&Words)->usize{v.count()}", "foreign ABI"),
        ("pub fn dynamic(v:&Words)->usize{core::mem::size_of_val(v)}", "generic operation"),
        ("#[cfg(test)] pub fn dynamic(v:&Words)->usize{core::mem::size_of_val(v)}", "generic operation"),
        ("pub fn raw(v:&Words)->*const Words{v as *const Words}", "unsupported named view"),
        ("pub fn outside(v:&Words)->&[u16]{&v.data}", "field access"),
    ] {
        fs::write(p.src.join("lib.rs"), format!("{SAMPLE}\n{extra}"))?;
        let result = emit::generate(root, "words", &p, &BTreeMap::new(), &r).unwrap_err();
        ensure!(format!("{result:#}").contains(reason), "{extra}: {result:#}");
    }
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn linked_view_uses_the_original_slice() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = unit(tmp.path(), "words", SAMPLE, &[])?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let (root, _) = crate::staging::workspace()?;
    let (label, _) = emit::generate(&root, "words", &p, &BTreeMap::new(), &r)?;
    let client = tmp.path().join("client.rs");
    fs::write(
        &client,
        r#"fn main(){
        let packet=words::Packet([0u16,1,1024,65535,7]);
        assert_eq!(packet.at(3),65535);
        assert_eq!(packet.total(),5);
        assert!(packet.view()==&packet);
        assert!(packet.view()!=&words::Packet([0u16,1,1024,3,7]));
        assert_eq!(packet.words().as_ptr(),packet.0.as_ptr());
        for i in 0..6{
            let slice=&packet.0[i..];
            let view=words::Words::view(slice);
            let bytes=words::bytes(view);
            assert_eq!(bytes.as_ptr(),slice.as_ptr());
            assert_eq!(bytes,slice);
            println!("{}",view.count());
        }
    }"#,
    )?;
    crate::compare::run_units(&root, &[("words".into(), &p, &label)], &client, Default::default(), tmp.path(), &r)
}
