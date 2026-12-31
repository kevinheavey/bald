//! Rust has NonNull<[T]>. Rattle's NonNull requires a sized pointee.
//! Partially evaluate *only* an immediately discarded slice length. The
//! original call to NonNull::cast, its target type and its arguments stay.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{fs, path::Path};

pub(crate) const MODULE: &str = "__rattle_slice_start";
pub(crate) const SOURCE: &str = include_str!("slice_start/start.rt");
const PROOF: &str = include_str!("slice_start/SliceStart.antt");
pub(crate) const LICENSE: &str = include_str!("slice_start/LICENSE");

// Keep exactly one executable body. Run rustc on that body before publishing
// it with the Rattle contract. Keep crate-specific lints (including
// forbid(unsafe_code)) enabled for this check.
fn rust() -> String {
    SOURCE
        .lines()
        .filter(|line| {
            let line = line.trim();
            !line.starts_with("ghost {")
                && !line.starts_with("ensures* {")
                && !matches!(line, "#[total]" | "#![dialect(Rattle)]")
        })
        .collect::<Vec<_>>()
        .join("\n")
        + "\n"
}

pub(crate) fn stage(src: &Path, id: &str, p: &Package, resolver: &Resolver<'_>) -> Result<()> {
    for extension in ["rs", "rt"] {
        ensure!(!src.join(format!("{MODULE}.{extension}")).try_exists()?, "slice start helper file collision");
    }
    ensure!(!src.join(MODULE).try_exists()?, "slice start helper module collision");
    let root = src.join("lib.rs");
    fs::write(&root, fs::read_to_string(&root)? + &format!("\nmod {MODULE};\n"))?;
    fs::write(src.join(format!("{MODULE}.rs")), rust())?;
    for test in [false, true] {
        resolver.check_lints(id, p, src, test).context("checking the non-null helper with the crate's lints")?;
    }
    Ok(())
}

pub(crate) fn proof(id: &str) -> String {
    PROOF.replace("Rattle.TRANSLATED.", &format!("Rattle.{id}."))
}

pub(crate) fn publish(src: &Path, id: &str) -> Result<Value> {
    let stub = src.join(format!("{MODULE}.rs"));
    ensure!(fs::read_to_string(&stub)? == rust(), "slice start helper changed during translation");
    fs::remove_file(stub)?;
    fs::write(src.join(format!("{MODULE}.rt")), SOURCE)?;
    let package = src.parent().context("missing output package")?;
    let proofs = package.join("proofs");
    fs::create_dir(&proofs)?;
    let proof = proof(id);
    fs::write(proofs.join("SliceStart.antt"), &proof)?;
    fs::write(package.join("LICENSE.slice-start"), LICENSE)?;
    Ok(json!({
        "kind": "native slice start helper",
        "module": MODULE,
        "source_sha256": digest_bytes(SOURCE.as_bytes()),
        "proof_sha256": digest_bytes(proof.as_bytes()),
        "checked": ["rustc library", "rustc test"],
        "requires": "Rattle theorem and typing checks"
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{coerce, graph::Graph};
    use std::process::Command;

    #[test]
    fn only_discard_shared_slice_metadata() -> Result<()> {
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let mut pkg = Package { edition: "2024".into(), ..Default::default() };
        let original = r#"
use core::ptr::NonNull as P;
struct Shadow;
impl Shadow {
    fn from(_: &[u32])->Self { Self }
    fn cast(self)->usize { 71 }
}
fn alias<T>(part: &[T])->P<T> { P::from(part).cast() }
fn erased(part: &[u32])->P<u8> { P::from(part).cast::<u8>() }
fn keep(s: &[u32])->P<[u32]> { P::from(s) }
fn string(s: &str)->P<u8> { P::from(s).cast() }
fn owned(s: &mut [u32])->P<u32> { P::from(s).cast() }
fn sized(s: &[u32; 3])->P<u32> { P::from(s).cast() }
fn side_effect(s: &[u32], n:&mut i32)->P<u32> { P::from({*n+=1;s}).cast() }
fn main() {
    let a=[11,12,13];
    for i in 0..=a.len() {
        let p=&a[i..];
        assert!(alias(p).as_ptr() == p.as_ptr().cast_mut());
        assert!(erased(p).as_ptr() == p.as_ptr().cast_mut().cast());
        assert_eq!(keep(p).len(), p.len());
        assert_eq!(Shadow::from(p).cast(),71);
    }
    assert!(sized(&a).as_ptr()==a.as_ptr().cast_mut());
    let z=[();4];
    assert!(alias(&z[..]).as_ptr()==z.as_ptr().cast_mut());
}
"#;
        for test in [false, true] {
            let dir = tempfile::tempdir()?;
            let f = dir.path().join("lib.rs");
            fs::write(&f, original)?;
            let run = || -> Result<()> {
                let bin = dir.path().join("example");
                let out = Command::new("rustc").args(["--edition=2024", "-O"]).arg(&f).arg("-o").arg(&bin).output()?;
                ensure!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
                ensure!(Command::new(bin).status()?.success(), "pointer identity failed");
                Ok(())
            };
            run()?;
            pkg.test = test;
            let edits = coerce::apply(dir.path(), dir.path(), "example", &pkg, &resolver)?;
            assert_eq!(edits.len(), 2);
            for edit in &edits {
                assert_eq!(edit["rule"], "slice_start");
            }
            let changed = fs::read_to_string(&f)?;
            assert_eq!(
                changed,
                original.replace("P::from(part)", &format!("crate::{MODULE}::address(part)"))
                    + &format!("\nmod {MODULE};\n")
            );
            run()?;
        }
        Ok(())
    }

    #[test]
    fn refuse_ambiguous_or_prohibited_starts() -> Result<()> {
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let pkg = Package { edition: "2024".into(), ..Default::default() };
        let case = |code: &str, extra: Option<(&str, &str)>, reason: &str| -> Result<()> {
            let dir = tempfile::tempdir()?;
            fs::write(dir.path().join("lib.rs"), code)?;
            if let Some((name, file)) = extra {
                fs::write(dir.path().join(name), file)?;
            }
            let err = coerce::apply(dir.path(), dir.path(), "case", &pkg, &resolver).unwrap_err();
            ensure!(format!("{err:#}").contains(reason), "expected {reason}, got {err:#}");
            Ok(())
        };
        let decl = "use core::ptr::NonNull as P; pub fn f(s:&[u8])->P<u8>{P::from(s).cast()}";
        case(&format!("#![forbid(unsafe_code)]\n{decl}"), None, "usage of an `unsafe` block")?;
        case(&format!("mod {MODULE} {{}} {decl}"), None, "name collision")?;
        case(decl, Some((&format!("{MODULE}.rt"), "keep")), "file collision")?;
        case(
            r#"
use core::ptr::NonNull as P;
#[cfg(test)] type Slice = str;
#[cfg(not(test))] type Slice = [u8];
pub fn f(s:&Slice)->P<u8>{P::from(s).cast()}
"#,
            None,
            "differs in test mode",
        )?;
        case(
            r#"
use core::ptr::NonNull as P;
macro_rules! show {($e:expr)=>{(stringify!($e),$e)}}
pub fn f(s:&[u8])->(&'static str,P<u8>){show!(P::from(s).cast())}
"#,
            None,
            "opaque macro",
        )?;
        case(r#"#[path="again.rs"] mod first; #[path="again.rs"] mod second;"#, Some(("again.rs", decl)), "repeated")?;
        Ok(())
    }
}
