use super::*;
use crate::{emit, graph::Graph};
use std::process::Command;

const SOURCE: &str = r#"
#![deny(unused_imports)]
use core::mem::MaybeUninit as Slot;
pub fn write<'a,T:Copy>(out:&'a mut [Slot<T>],data:&[T])->&'a mut [T]{
    out.write_copy_of_slice(data)
}
pub mod inline {
    pub fn take<'a>(out:&'a mut [core::mem::MaybeUninit<u32>],data:&[u32])->&'a mut [u32]{
        out.write_copy_of_slice(&data[..out.len()])
    }
}
pub fn offset<'a>(out:&'a mut [Slot<u32>],data:&[u32])->&'a mut [u32]{
    out[1..].write_copy_of_slice(data)
}
"#;
fn input(tmp: &Path, source: &str) -> Result<Package> {
    let src = tmp.join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), source)?;
    Ok(Package { src, edition: "2024".into(), ..Default::default() })
}

#[test]
fn writes_only_after_check_and_preserves_aliases() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let p = input(tmp.path(), &(SOURCE.to_owned() + "\npub mod other;\n"))?;
    fs::write(
        p.src.join("other.rs"),
        r#"
pub fn get<'a>(x:&'a mut [core::mem::MaybeUninit<u32>;2], y:&[u32;2])->&'a mut [u32] {
    x.write_copy_of_slice(y)
} // end"#,
    )?;
    let (label, changes) = emit::generate(tmp.path(), "fill", &p, &BTreeMap::new(), &r)?;
    let report = changes.iter().find(|v| v["rule"] == "initialize slice by copy").context("missing write")?;
    assert_eq!(report["sites"].as_array().unwrap().len(), 4);
    let compiled = tmp.path().join(label.trim_start_matches("//")).join("src");
    for src in [&p.src, &compiled] {
        let code = fs::read_to_string(src.join("lib.rs"))?;
        let trial = tempfile::tempdir_in(tmp.path())?;
        fs::copy(src.join("other.rs"), trial.path().join("other.rs"))?;
        let main = trial.path().join("run.rs");
        fs::write(
            &main,
            code + r#"
fn main(){
    let mut dst=[Slot::new(84u32);3];
    let before=dst.as_mut_ptr();
    let hit=offset(&mut dst,&[9,13]);
    assert_eq!(hit.as_mut_ptr(),before.wrapping_add(1).cast());
    hit[0]=55;
    assert_eq!(unsafe{dst[1].assume_init()},55);
    let mismatch=std::panic::catch_unwind(std::panic::AssertUnwindSafe(||{write(&mut dst,&[42]);}));
    assert!(mismatch.is_err());
    assert_eq!(dst.map(|word|unsafe{word.assume_init()}),[84,55,13]);
    assert_eq!(inline::take(&mut dst,&[12,34,56,78]),&[12,34,56]);
    assert_eq!(other::get(&mut [Slot::uninit();2],&[1,2]),&[1,2]);
    assert!(write(&mut [],&[0u32;0]).is_empty());
    #[derive(Copy,Clone)] #[repr(align(64))] struct Empty;
    assert_eq!(write(&mut [Slot::uninit();91],&[Empty;91]).len(),91);
}
"#,
        )?;
        let exe = trial.path().join("check");
        ensure!(
            Command::new("rustc")
                .args(["--edition=2024", "-Dwarnings", "-O"])
                .arg(&main)
                .arg("-o")
                .arg(&exe)
                .status()?
                .success()
        );
        let run = Command::new(exe).output()?;
        let err = String::from_utf8_lossy(&run.stderr);
        ensure!(
            run.status.success() && err.contains("source slice length (1) does not match destination slice length (3)"),
            "{err}"
        );
    }
    assert_eq!(emit::hash(compiled.parent().unwrap())?, label.split('/').nth(3).unwrap());
    Ok(())
}

#[test]
fn recognizes_only_the_standard_method() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let p = input(
        tmp.path(),
        r#"
struct Lookalike;
impl Lookalike { fn write_copy_of_slice(&self, x:&[u8])->usize{x.len()} }
pub fn go()->usize{Lookalike.write_copy_of_slice(&[1])}
"#,
    )?;
    ensure!(!r.discover("lookalike", &p, &p.src)?.contains("write_copy\toriginal"));
    for addition in [
        "\nstruct __RtWriteCopy;",
        "\n#[cfg(test)]fn test_only(x:&mut [Slot<u8>]){x.write_copy_of_slice(&[]);}",
        "\nfn opaque(x:&mut [Slot<u8>]){let _=matches!(x.write_copy_of_slice(&[]),[]);}",
    ] {
        let p = input(tmp.path(), &(SOURCE.to_owned() + addition))?;
        let rows = r.discover("lookalike", &p, &p.src)?;
        ensure!(rows.contains("write_copy\toriginal"));
        ensure!(apply(&p.src, "lookalike", &p, &r, &rows).is_err(), "unexpectedly accepted {addition}");
    }
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn check_slice_writer_client() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = input(tmp.path(), SOURCE)?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let (root, _) = crate::staging::workspace()?;
    let (label, _) = emit::generate(&root, "fill", &p, &BTreeMap::new(), &r)?;
    let client = tmp.path().join("client.rs");
    fs::write(
        &client,
        r#"use core::mem::MaybeUninit as Slot;

fn main() {
    let mut to = [Slot::new(17u32); 9];
    let before = to.as_mut_ptr();
    let vals = fill::offset(&mut to, &[2,4,6,8,10,12,14,16]);
    let hit = vals.as_mut_ptr() == before.wrapping_add(1).cast();
    let sum = vals.iter().copied().sum::<u32>();
    println!("{} {} {} {}", hit, vals.len(), vals[0], sum);
    let other = fill::inline::take(&mut to, &[90,80,70,60,50,40,30,20,10,0]);
    println!("{} {} {}", other.len(), other[0], other[8]);
    let empty = fill::write(&mut to[..0], &[]);
    println!("{}",empty.len());
    let mut z = [Slot::new(()); 13];
    let zs = fill::write(&mut z, &[(); 13]);
    println!("{}",zs.len());
}
"#,
    )?;
    crate::compare::unproved_fixture(
        &root,
        &label,
        &p.src.join("lib.rs"),
        &client,
        &[
            "error: `impl-RtWriteCopy-T-for-core-mem-MaybeUninit-T-__rt_write_copy` has goals that proofs/ doesn't answer",
        ],
    )
}
