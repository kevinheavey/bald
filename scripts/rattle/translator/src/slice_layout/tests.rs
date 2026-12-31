use super::*;
use crate::{emit, graph::Graph};

const SOURCE: &str = r#"
use std::mem::size_of_val as bytes;
const N: usize = bytes::<str>("Δ");
pub fn arrays(xs: &[i16; 4]) -> usize { bytes(xs) }
fn size_of_val<T: ?Sized>(_: &T) -> usize { 1234 }
fn measure<T>(s: &mut [T]) -> (usize,usize,usize) {
    let n = std::mem::size_of_val::<[T]>(s);
    let m = bytes(&*s);
    let a = std::mem::align_of_val(s);
    assert_eq!(n,m);
    (n,a,s.len())
}
fn effect<'a>(n: &mut usize, s: &'a str) -> &'a str { *n += 1; s }
pub fn evaluate() -> usize {
    let mut n = 0;
    assert_eq!(std::mem::align_of_val(effect(&mut n,"abc")),1);
    assert_eq!(bytes(effect(&mut n,"abcd")),4);
    assert_eq!(n,2);
    assert_eq!(measure(&mut [0u32;5]),(20,4,5));
    assert_eq!(measure(&mut [();9]),(0,1,9));
    assert_eq!(measure::<u64>(&mut []),(0,8,0));
    assert_eq!(size_of_val(""),1234);
    n + N + arrays(&[0;4])
}
"#;

#[test]
fn typed_calls_and_evaluation() -> Result<()> {
    example(false)
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn layout_client() -> Result<()> {
    example(true)
}

#[test]
fn preserve_columns_and_refuse_helper_collisions() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    let src = root.join("src");
    fs::create_dir(&src)?;
    let p = Package { src, edition: "2024".into(), ..Default::default() };
    let graph = Graph::new();
    let resolver = Resolver::new(&graph)?;
    let source = r#"
use core::mem::{size_of_val,align_of_val};
pub mod nested {
    use super::*;
    #[track_caller]
    pub fn measure<A>(a:&[A])->(usize,usize,u32) {
        (size_of_val::<[A]>(a),align_of_val(a),column!())
    }
}
"#;
    fs::write(p.src.join("lib.rs"), source)?;
    let generate = || emit::generate(root, "layouts", &p, &BTreeMap::new(), &resolver);
    let (label, edits) = generate()?;
    let out = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    let change = edits.iter().find(|e| e["rule"] == "slice layout").context("missing edit")?;
    assert_eq!(change["fixed_width"], true);
    assert_eq!(out.find("column!"), source.find("column!"));
    fs::write(p.src.join("lib.rs"), format!("{source}\nfn __sz() {{}}"))?;
    assert!(format!("{:#}", generate().unwrap_err()).contains("name collision"));
    Ok(())
}

fn example(staged: bool) -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    let src = root.join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), SOURCE)?;
    let p = Package { src, edition: "2024".into(), ..Default::default() };
    let graph = Graph::new();
    let resolver = Resolver::new(&graph)?;
    let folder = if staged { crate::staging::workspace()?.0 } else { root.to_owned() };
    let (label, edits) = emit::generate(&folder, "layouts", &p, &BTreeMap::new(), &resolver)?;
    let row = edits.iter().find(|e| e["rule"] == "slice layout").context("missing edit")?;
    assert_eq!(row["sites"].as_array().unwrap().len(), 6);
    let path = folder.join(label.trim_start_matches("//")).join("src/lib.rs");
    let code = fs::read_to_string(&path)?;
    assert!(code.contains("bytes(xs)") && code.contains("size_of_val(\"\")"));
    if staged {
        let driver = root.join("driver.rs");
        fs::write(&driver, r#"fn main(){let n=layouts::evaluate();assert_eq!(n,12);println!("{}",n);}"#)?;
        return crate::compare::run_units(
            &folder,
            &[("layouts".into(), &p, &label)],
            &driver,
            Default::default(),
            root,
            &resolver,
        );
    }
    let client = root.join("client.rs");
    fs::write(&client, code + "fn main(){assert_eq!(evaluate(),12);}")?;
    let output = root.join("client");
    ensure!(
        std::process::Command::new("rustc")
            .args(["--edition=2024", "-O"])
            .arg(&client)
            .arg("-o")
            .arg(&output)
            .status()?
            .success(),
        "Rust compilation"
    );
    ensure!(std::process::Command::new(output).status()?.success(), "layout evaluation");
    Ok(())
}
