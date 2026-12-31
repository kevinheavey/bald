use super::*;
use crate::{
    compare::fixture::{native_client, rust_client},
    graph::Graph,
};

const SOURCE: &str = r#"macro_rules! surface{
    ($($thing:item)*)=>{ $( $thing )* }
}
pub type Large=unsafe extern "C" fn(i32,*mut i32);

surface!{
    /// Callback choice.
    #[derive(Clone, Debug, Copy, Hash)]
    pub enum Action{
        /// Use the default.
        Default,
        Ignore,
        Handler(extern "C" fn(i32)),
        #[cfg(not(target_os="redox"))]
        Wide(Large),
    }
}
"#;
const CLIENT: &str = r#"use actions::Action;
use std::hash::{Hash,Hasher};
extern "C" fn handler(_:i32){}
unsafe extern "C" fn wide(_:i32,_:*mut i32){}

#[derive(Default)]
struct Collect { sequence:usize,tag:isize,word:usize }

impl Hasher for Collect {
    fn write(&mut self,_:&[u8]){ self.sequence=1001; }
    fn write_usize(&mut self,v:usize){ self.word=v;self.sequence=self.sequence*10+2; }
    fn write_isize(&mut self,v:isize){ self.tag=v;self.sequence=self.sequence*10+1; }
    fn write_u64(&mut self,_:u64){ self.sequence=self.sequence*10+3; }
    fn finish(&self)->u64 { self.sequence as u64 }
}
fn check(v:Action,tag:isize,word:usize,display:&str){
    let mut h=Collect::default();
    v.hash(&mut h);
    assert_eq!(h.tag,tag);
    assert_eq!(h.word,word);
    assert_eq!(h.finish(),if word==0 {1}else{12});
    assert_eq!(format!("{:?}",v),display);
}
fn main(){
    let small:extern "C" fn(i32)=handler;
    let large:actions::Large=wide;
    let p=unsafe{std::mem::transmute::<_,*const ()>(small)};
    let q=unsafe{std::mem::transmute::<_,*const ()>(large)};
    check(Action::Default,0,0,"Default");
    check(Action::Ignore,1,0,"Ignore");
    check(Action::Handler(small),2,p as usize,&format!("Handler({:?})",p));
    check(Action::Wide(large),3,q as usize,&format!("Wide({:?})",q));
    println!("4");
}"#;

fn package(root: &Path, text: &str) -> Result<Package> {
    let src = root.join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), text)?;
    Ok(Package { src, edition: "2021".into(), ..Default::default() })
}

fn build(dir: &Path, root: &Path) -> Result<(PathBuf, PathBuf, String)> {
    let p = package(dir, SOURCE)?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let (label, changes) = crate::emit::generate(root, "actions", &p, &BTreeMap::new(), &r)?;
    let edit = changes.iter().find(|v| v["rule"] == "C callback enum derives").context("missing callback enum")?;
    let record = &edit["enums"][0];
    assert_eq!(record["derives"].as_object().unwrap().len(), 2);
    assert_eq!(record["variants"][2]["name"], "Handler");
    assert_eq!(record["variants"][3]["isize"], 3);
    let generated = root.join(label.trim_start_matches("//")).join("src/lib.rs");
    let output = fs::read_to_string(&generated)?;
    assert!(output.contains("Wide(Large)") && output.contains("write_isize") && output.contains("write_usize"));
    assert!(!output.contains("mem::discriminant"));
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, SOURCE);
    Ok((p.src.join("lib.rs"), generated, label))
}

#[test]
fn compare_callback_debug_and_hash_writes() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (rust, staged, _) = build(tmp.path(), tmp.path())?;
    for src in [rust, staged] {
        rust_client(tmp.path(), &src, "actions", CLIENT, b"4\n")?;
    }
    Ok(())
}

#[test]
#[ignore = "uses unproved native Rattle and Bazel"]
fn callback_enum_addresses_and_hasher_methods_in_rattle() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let (_, _, label) = build(tmp.path(), &root)?;
    native_client(&root, &label, CLIENT, b"4\n")
}

#[test]
fn reject_other_payloads_and_nonstandard_tags() -> Result<()> {
    for (body, reason) in [
        (SOURCE.replace("Ignore,", "Ignore(u32),"), "unit or single"),
        (SOURCE.replace("Default,", "Default {},"), "unrecognized callback variant"),
        (SOURCE.replace("pub enum Action", "#[repr(u8)] pub enum Action"), "isize tags"),
        (SOURCE.replace("Ignore,", "#[cfg(test)] Ignore,"), "differs under cfg(test)"),
        (
            SOURCE.replace(
                "#[derive(Clone, Debug, Copy, Hash)]",
                "#[derive(Clone, Copy)] #[cfg_attr(unix,derive(Debug))]",
            ),
            "callback enum attribute",
        ),
    ] {
        let tmp = tempfile::tempdir()?;
        let p = package(tmp.path(), &body)?;
        let graph = Graph::new();
        let r = Resolver::new(&graph)?;
        let failure = crate::emit::generate(tmp.path(), "actions", &p, &BTreeMap::new(), &r).unwrap_err();
        assert!(format!("{failure:#}").contains(reason), "{failure:#}");
        assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, body);
    }
    Ok(())
}

#[test]
fn handwritten_debug_and_rust_function_derives_stay_intact() -> Result<()> {
    let source = r#"#[derive(Debug,Hash)] pub enum A{One,Two(fn())}
pub enum B{One,Two(extern "C" fn())}
impl core::fmt::Debug for B{fn fmt(&self,f:&mut core::fmt::Formatter<'_>)->core::fmt::Result{f.write_str("custom")}}"#;
    let tmp = tempfile::tempdir()?;
    let p = package(tmp.path(), source)?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let (label, changes) = crate::emit::generate(tmp.path(), "handwritten", &p, &BTreeMap::new(), &r)?;
    assert!(!changes.iter().any(|r| r["rule"] == "C callback enum derives"));
    let output = fs::read_to_string(tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert_eq!(output, source);
    Ok(())
}

#[test]
#[ignore = "loads the Linux platform signal API from the release graph"]
fn format_real_signal_variants_and_check_address_conversions_together() -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let roots = ["bald-exiting".to_owned()];
    let flags = ["--release".to_owned()];
    let mut graph = crate::graph::load(repo, &roots, false, &flags)?;
    let scripts = crate::script::collect(repo, &mut graph, &roots, false, &flags)?;
    assert_eq!(scripts["successful"], true);
    let p = &graph["nix"];
    let r = Resolver::new(&graph)?;
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    crate::emit::prepare(&src, "nix", p, &r)?;
    let records = r.discover("nix", p, &src)?;
    let report = enums::apply(&src, "nix", p, &r, &records)?;
    let callbacks = report["enums"].as_array().unwrap();
    assert_eq!(callbacks.len(), 1);
    assert_eq!(callbacks[0]["enum"], "::sys::signal::SigHandler");
    let variants = callbacks[0]["variants"].as_array().unwrap();
    assert_eq!(variants.len(), 4);
    assert_eq!(variants[3]["name"], "SigAction");
    assert_eq!(variants[3]["isize"], 3);
    let next = r.discover("nix", p, &src)?;
    let casts = crate::fn_storage::c_address::apply(&src, "nix", p, &r, &next)?;
    assert_eq!(casts["sites"].as_array().unwrap().len(), 3);
    Ok(())
}
