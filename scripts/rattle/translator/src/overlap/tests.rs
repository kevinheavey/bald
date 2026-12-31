use super::*;
use crate::{emit, graph::Graph};
use std::process::Command;

const SOURCE: &str = r#"
#[derive(Clone,Copy,Debug)]
struct Frame<T> {
    flag: u8,
    lane: T,
    extent: u16,
}

#[derive(Copy,Clone)]
union Storage {
    short: Frame<u32>,
    long: Frame<u64>,
    word: u32,
    alternate: u32,
    #[cfg(target_arch = "wasm32")]
    ignored: u128,
}

#[derive(Clone)]
struct Owner {
    small: bool,
    state: Storage,
    tag: u32,
}

pub fn roundtrip(n:u64) -> (u64, u32, u32, usize, usize) {
    let long=Frame { flag: 7, lane:n, extent: 20 };
    let state=Storage { long };
    let owner=Owner{state,small:true,tag:9};
    let copy=owner.clone();
    let a=unsafe { let v=&copy.state.long; v.lane };
    let short=Storage { short: Frame { flag: 5, lane: n as u32, extent:11 } };
    let b=unsafe { let v=short.short; v.lane };
    let val=Storage { word: n as u32 };
    let c=unsafe { let word=val.word; word };
    (a,b,c,core::mem::size_of::<Owner>(),core::mem::align_of::<Owner>())
}

pub fn secondary(n:u32)->u32 {
    let val=Storage { alternate:n };
    unsafe { let word=val.alternate; word }
}

pub fn trace() -> String {
    format!("{:?}/{:#?}",Frame{flag:5,lane:10u32,extent:3},Frame{flag:7,lane:9u64,extent:20})
}
"#;
const CLIENT: &str = r#"
fn main() {
    for i in 0..4097u64 {
        let n=i.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let (a,b,c,size,align)=storage::roundtrip(n);
        assert_eq!(a,n);
        assert_eq!(b,n as u32);
        assert_eq!(c,n as u32);
        assert_eq!((size,align),(24,8));
    }
    println!("{}",storage::trace());
}
"#;

fn fixture(root: &Path) -> Result<Graph> {
    let src = root.join("source/src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), SOURCE)?;
    let p = Package {
        src,
        edition: "2024".into(),
        profile: json!({"debug_assertions":false,"overflow_checks":false}),
        ..Default::default()
    };
    Ok(Graph::from([("storage".into(), p)]))
}

fn reference(root: &Path, src: &Path) -> Result<Vec<u8>> {
    let lib = root.join("libstorage.rlib");
    let run = root.join("client");
    let main = root.join("client.rs");
    fs::write(&main, CLIENT)?;
    let compiler = || {
        let mut c = Command::new("rustc");
        c.args(["--edition=2024", "-O", "--target", crate::graph::TARGET]);
        c
    };
    for cmd in [
        compiler().args(["--crate-name=storage", "--crate-type=rlib"]).arg(src.join("lib.rs")).arg("-o").arg(&lib),
        compiler().arg(&main).arg("--extern").arg(format!("storage={}", lib.display())).arg("-o").arg(&run),
    ] {
        let output = cmd.output()?;
        ensure!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    }
    let output = Command::new(run).output()?;
    ensure!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    Ok(output.stdout)
}

#[test]
fn copying_generic_members_and_derived_order() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let graph = fixture(root)?;
    let r = Resolver::new(&graph)?;
    let p = &graph["storage"];
    let (label, edits) = emit::generate(root, "storage", p, &BTreeMap::new(), &r)?;
    let staged = root.join(label.trim_start_matches("//")).join("src");
    let edit = edits.iter().find(|e| e["rule"] == "private union storage").context("missing union edit")?;
    assert_eq!(edit["inventory"]["shapes"].as_object().unwrap().len(), 4);
    assert_eq!(edit["inventory"]["operations"].as_array().unwrap().len(), 8);
    assert_eq!(edit["reordered"].as_array().unwrap().len(), 2);
    let code = fs::read_to_string(staged.join("lib.rs"))?;
    assert!(!code.contains("union Storage") && !code.contains("zeroed"));
    assert!(code.contains("MaybeUninit<[u8; 16]>"));
    assert_eq!(code.matches(">::__ov_layout(").count(), 2);
    let original = reference(root, &p.src)?;
    assert_eq!(original, reference(root, &staged)?);
    assert!(String::from_utf8(original)?.starts_with("Frame { flag: 5, lane: 10, extent: 3 }/"));
    let roots = BTreeSet::from(["::Storage".to_owned()]);
    let capture = |src: &Path, before| {
        inventory::read(src, &r.overlap("storage", p, src, false, "::Storage", "::Owner|::Frame")?, &roots, before)
    };
    let before = capture(&p.src, true)?;
    before.compare(&capture(&staged, false)?)?;
    // A use selecting the wrong same-sized field still type-checks in Rust.
    let changed = code.replace("__ov_read_word(&val)", "__ov_read_alternate(&val)");
    assert_ne!(code, changed);
    let other = root.join("other/src");
    fs::create_dir_all(&other)?;
    fs::write(other.join("lib.rs"), changed)?;
    let error = before.compare(&capture(&other, false)?).unwrap_err();
    assert!(error.to_string().contains("changed union operation"), "{error:#}");
    Ok(())
}

#[test]
fn refuse_unchecked_storage_or_layout_changes() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let graph = fixture(root)?;
    let r = Resolver::new(&graph)?;
    let p = &graph["storage"];
    for (extra, reason) in [
        ("fn set(mut s:Storage){ s.word=10; }", "unsupported access"),
        ("fn unused(s:Storage){ unsafe { let _ = s.long; } }", "unsupported access"),
        ("fn partial(s:Storage){ unsafe { let Frame { ref flag, .. } = s.long; } }", "unsupported access"),
        ("fn borrow(mut s:Storage){ unsafe { let ref mut x = s.word; *x=9; } }", "unsupported access"),
        ("fn ptr(s:&Storage)->*const u32 { &raw const (*s).word }", "unsupported access"),
        ("fn unbox(s:Storage)->u32 { unsafe { let Storage { word }=s; word } }", "union pattern"),
        ("fn make<T>(lane:T)->Frame<T> {Frame { lane, extent:1,flag:0 }}", "potentially dropping"),
        ("#[cfg(test)] fn extra()->Storage { Storage { word:7 } }", "cfg(test)"),
        ("macro_rules! m {()=>{ Storage { word:22 } }} fn extra()->Storage{m!()}", "explicit source"),
    ] {
        fs::write(p.src.join("lib.rs"), format!("{SOURCE}\n{extra}"))?;
        let error = apply(&p.src, "storage", p, &r, "overlap_root\t::Storage\n").unwrap_err();
        assert!(format!("{error:#}").contains(reason), "{reason}: {error:#}");
    }
    for (code, reason) in [
        (SOURCE.replace("Clone,Copy,Debug", "Clone,Copy,Debug,Hash"), "order-sensitive derive"),
        (SOURCE.replace("    flag: u8,", "    pub flag: u8,"), "private named fields"),
    ] {
        fs::write(p.src.join("lib.rs"), code)?;
        let records = r.discover("storage", p, &p.src)?;
        let error = apply(&p.src, "storage", p, &r, &records).unwrap_err();
        assert!(format!("{error:#}").contains(reason), "{reason}: {error:#}");
    }
    Ok(())
}

#[test]
#[ignore = "requires stock Rattle"]
fn union_layout_assertions_reach_mir() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let graph = fixture(tmp.path())?;
    let r = Resolver::new(&graph)?;
    let (root, tools) = crate::staging::workspace()?;
    let (label, _) = emit::generate(&root, "storage", &graph["storage"], &BTreeMap::new(), &r)?;
    let labels = BTreeMap::from([("storage".to_string(), label)]);
    crate::probe::run(&root, &tools, &graph, &["storage".into()], &labels, tmp.path())
}
