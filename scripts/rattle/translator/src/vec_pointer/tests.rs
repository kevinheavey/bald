use super::*;
use crate::{emit, graph::Graph};
use std::process::Command;

const FORWARD: &str = r#"
#![deny(unused_imports, unused_unsafe)]
use std::vec::Vec as Collection;
pub trait Storage<T> { fn as_mut_ptr(&mut self)->*mut T; }
impl<T> Storage<T> for Vec<T> {
    fn as_mut_ptr(&mut self)->*mut T { self.as_mut_ptr() }
}
impl<T> Storage<T> for &mut Vec<T> {
    fn as_mut_ptr(&mut self)->*mut T { Collection::as_mut_ptr(self) }
}
pub fn address<T>(v:&mut Vec<T>) -> *mut T { v.as_mut_ptr() }
"#;

const CLIENT: &str = r#"
use slots::Storage;
use std::sync::atomic::{AtomicUsize,Ordering};
static DROPS:AtomicUsize=AtomicUsize::new(0);
struct Word(usize);
impl Drop for Word {
    fn drop(&mut self) { DROPS.fetch_add(self.0,Ordering::SeqCst); }
}
fn main(){
    let mut z=Vec::<()>::new();
    let p=z.as_slice().as_ptr();
    let c=z.capacity();
    assert_eq!(slots::address(&mut z) as *const (),p);
    assert_eq!(c,z.capacity());
    let mut total=0;
    for n in [0usize,1,2,7,15,64,1024] {
        let mut v=Vec::<Word>::with_capacity(n);
        let capacity=v.capacity();
        let start=v.as_slice().as_ptr();
        assert_eq!(slots::address(&mut v) as *const Word,start);
        for i in 0..n {
            let p=Storage::as_mut_ptr(&mut v);
            let q=Storage::as_mut_ptr(&mut &mut v);
            assert_eq!(p,q);
            assert_eq!(p as *const Word,start);
            assert_eq!(v.capacity(),capacity);
            assert_eq!(v.len(),i);
            unsafe {
                p.add(i).write(Word(i+1));
                if i!=0 {assert_eq!((*q.add(i-1)).0,i);}
                v.set_len(i+1);
            }
            total+=i+1;
            assert_eq!(v[i].0,i+1);
        }
        drop(v);
        assert_eq!(DROPS.load(Ordering::SeqCst),total);
    }
    println!("{}",total);
}
"#;

fn setup(path: &Path, source: &str) -> Result<Graph> {
    let src = path.join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), source)?;
    Ok(Graph::from([(
        "slots".into(),
        Package {
            src,
            edition: "2024".into(),
            profile: json!({"debug_assertions":false,"overflow_checks":false}),
            ..Default::default()
        },
    )]))
}

fn translated(root: &Path, dir: &Path) -> Result<String> {
    let g = setup(dir, FORWARD)?;
    let r = Resolver::new(&g)?;
    let (label, edits) = emit::generate(root, "slots", &g["slots"], &BTreeMap::new(), &r)?;
    let row = edits.iter().find(|e| e["rule"] == "mutable vector pointer forwarding").unwrap();
    assert_eq!(row["sites"].as_array().unwrap().len(), 3);
    assert_eq!(row["fixed_width"], true);
    let text = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert_eq!(text.find("pub fn address"), FORWARD.find("pub fn address"));
    assert!(text.ends_with(HELPER));
    assert!(!text.contains("Collection::as_mut_ptr"));
    Ok(label)
}

fn execute(binary: &Path) -> Result<()> {
    let output = Command::new(binary).output()?;
    ensure!(
        output.status.success() && output.stdout == b"527032\n" && output.stderr.is_empty(),
        "pointer, capacity or ownership changed: {output:?}"
    );
    Ok(())
}

#[test]
fn dispatch_and_capacity() -> Result<()> {
    let scratch = tempfile::tempdir()?;
    let root = scratch.path();
    let label = translated(root, root)?;
    let src = root.join(label.trim_start_matches("//")).join("src/lib.rs");
    let rlib = root.join("libslots.rlib");
    let exe = root.join("client");
    let client = root.join("client.rs");
    fs::write(&client, CLIENT)?;
    for source in [root.join("src/lib.rs"), src] {
        ensure!(
            Command::new("rustc")
                .args(["--edition=2024", "-O", "--crate-name=slots", "--crate-type=rlib"])
                .arg(source)
                .arg("-o")
                .arg(&rlib)
                .status()?
                .success(),
            "compile vector pointer library"
        );
        ensure!(
            Command::new("rustc")
                .args(["--edition=2024", "-O", "--extern"])
                .arg(format!("slots={}", rlib.display()))
                .arg(&client)
                .arg("-o")
                .arg(&exe)
                .status()?
                .success(),
            "compile vector pointer client"
        );
        execute(&exe)?;
    }
    Ok(())
}

#[test]
fn distinct_bindings_and_unsupported_forms() -> Result<()> {
    let scratch = tempfile::tempdir()?;
    let dir = scratch.path();
    let g = setup(
        dir,
        r#"
pub struct Other;
impl Other {pub fn as_mut_ptr(&mut self)->*mut u8 {std::ptr::null_mut()}}
pub fn wrapped(q:&mut Other)->*mut u8 { q.as_mut_ptr() }
pub fn different(q:&mut Vec<u8>)->*mut u8 { q.clear();q.as_mut_ptr() }
pub fn slice(q:&mut [u8])->*mut u8 { q.as_mut_ptr() }
"#,
    )?;
    let p = &g["slots"];
    let r = Resolver::new(&g)?;
    assert!(sites(&p.src, &r.discover("slots", p, &p.src)?, "vec_pointer\t")?.is_empty());
    for (text, reason) in [
        ("#[cfg(not(test))] pub fn f(q:&mut Vec<u8>)->*mut u8 {q.as_mut_ptr()}\n".to_owned(), "differ under cfg(test)"),
        (format!("{FORWARD}\nfn __vp(){{}}"), "collision"),
        (
            r#"macro_rules! identity {($i:expr)=>{$i};}
             pub fn f(q:&mut Vec<u8>)->*mut u8 { identity!(q.as_mut_ptr()) }"#
                .into(),
            "outside macros",
        ),
    ] {
        fs::write(p.src.join("lib.rs"), text)?;
        let err = emit::generate(dir, "slots", p, &BTreeMap::new(), &r).unwrap_err();
        ensure!(format!("{err:#}").contains(reason), "{err:#}");
    }
    Ok(())
}

#[test]
#[ignore = "requires stock Rattle, Bazel and the prebuilt library"]
fn rattle_preserves_spare_capacity_and_drops() -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    let temp = tempfile::tempdir()?;
    let label = translated(&root, temp.path())?;
    let client = tempfile::Builder::new().prefix("slots_").tempdir_in(&root)?;
    let target = client.path().file_name().unwrap().to_str().unwrap();
    fs::create_dir(client.path().join("src"))?;
    fs::write(client.path().join("src/main.rs"), CLIENT)?;
    fs::write(
        client.path().join("BUILD.bazel"),
        format!(
            r#"load("//bazel:rules.bzl","rattle_binary")
rattle_binary(name="allocation", crate_edition="2024", const_eval=True, proved=False, debug_assertions=False, fallback=False, o3=True, deps=["//library/std","{label}"])
"#
        ),
    )?;
    let status = Command::new("bazel")
        .current_dir(&root)
        .args(["build", "--jobs=1", &format!("//{target}:allocation")])
        .status()?;
    let binary = root.join("bazel-bin").join(target).join("allocation");
    ensure!(
        status.success() && binary.with_extension("unproved").is_file() && !binary.with_extension("verdict").exists(),
        "missing unproved allocation client"
    );
    execute(&binary)
}
