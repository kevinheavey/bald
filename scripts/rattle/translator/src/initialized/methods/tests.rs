use super::*;
use crate::{emit, graph::Graph};

const EXAMPLE: &str = r#"#![deny(unused_imports,unfulfilled_lint_expectations)]
use core::mem::MaybeUninit as Slot;
pub unsafe fn view<T>(out: &[Slot<T>]) -> &[T] {
    unsafe { out.assume_init_ref() }
}
pub unsafe fn head<T>(out: &mut [Slot<T>], n:usize) -> &mut [T] {
    unsafe { out[..n].assume_init_mut() }
}
pub unsafe fn pair<'a>(left: &'a mut [Slot<u64>], right: &'a mut [Slot<u64>]) -> (&'a [u64], &'a mut [u64]) {
    unsafe {
        let a = left.assume_init_ref();
        let b = right.assume_init_mut();
        (a,b)
    }
}
#[cfg(test)]
mod tests {
    pub unsafe fn test_only(out: &mut [core::mem::MaybeUninit<u16>])-> &mut [u16] {
        unsafe { out.assume_init_mut() }
    }
}
"#;

fn input(dir: &Path, source: &str) -> Result<Package> {
    let src = dir.join("in/src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), source)?;
    Ok(Package { src, edition: "2024".into(), ..Default::default() })
}

#[test]
fn only_the_innermost_blocks_import_an_extension() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let graph = Graph::new();
    let resolver = Resolver::new(&graph)?;
    let p = input(root, EXAMPLE)?;
    let (label, edits) = emit::generate(root, "slots", &p, &BTreeMap::new(), &resolver)?;
    let consumer = support::checked_package(root, &label, "slots")?;
    let actual = fs::read_to_string(consumer.join("src/lib.rs"))?;
    let calls = edits
        .iter()
        .find(|change| change["rule"] == "initialized slice methods")
        .context("missing initialized method rewrite")?;
    assert_eq!(actual.matches(IMPORT).count(), 4);
    assert_eq!(actual.replace(IMPORT, ""), EXAMPLE);
    assert_eq!(calls["sites"].as_array().unwrap().len(), 5);
    assert_eq!(calls["separate"][0]["only"], "test");
    assert_eq!(calls["separate"][0]["sites"], 1);
    let library = support::dependency(root, &consumer, MANIFEST, NAME)?.context("missing initialized helper")?;
    let file = support::checked_package(root, &library, NAME)?.join("src/lib.rs");
    assert_eq!(fs::read_to_string(&file)?, SOURCE);
    fs::write(file, SOURCE.replace("self.len()", "0"))?;
    assert!(support::libraries(root, &consumer).is_err());
    Ok(())
}

#[test]
fn scalar_methods_and_unrelated_types_are_unchanged() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let graph = Graph::new();
    let resolver = Resolver::new(&graph)?;
    let p = input(
        root,
        r#"
pub struct Shadow;
impl Shadow { pub fn assume_init_ref(&self) -> u32 { 19 } }
pub unsafe fn read(slot: &core::mem::MaybeUninit<u32>) -> u32 {
    unsafe { *slot.assume_init_ref() + Shadow.assume_init_ref() }
}
"#,
    )?;
    assert!(!candidate(&resolver.discover("slots", &p, &p.src)?));
    Ok(())
}

#[test]
fn reject_indirect_borrows_expansions_const_and_drift() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let graph = Graph::new();
    let resolver = Resolver::new(&graph)?;
    for extra in [
        "pub unsafe fn v(s:&mut Vec<Slot<u32>>)->&mut [u32]{unsafe{s.assume_init_mut()}}",
        "pub unsafe fn a(s:&[Slot<u8>;4])->&[u8]{unsafe{s.assume_init_ref()}}",
        "pub const unsafe fn c(s:&[Slot<u32>])->&[u32]{unsafe{s.assume_init_ref()}}",
        "pub unsafe fn m(s:&[Slot<u32>])->&[u32]{macro_rules! get{()=>{unsafe{s.assume_init_ref()}}} get!()}",
        "#[cfg(test)] pub unsafe fn extra(s:&[Slot<u32>])->&[u32]{unsafe{s.assume_init_ref()}}",
        "pub mod rt_initialized {}",
    ] {
        let p = input(root, &format!("{EXAMPLE}\n{extra}"))?;
        for test in [false, true] {
            resolver.discover_mode("slots", &p, &p.src, test)?;
        }
        let error = apply(root, &p.src, "slots", &p, &resolver).unwrap_err();
        let diagnostic = format!("{error:#}");
        assert!(
            diagnostic.contains("unsupported receiver")
                || diagnostic.contains("differ under cfg(test)")
                || diagnostic.contains("name collision"),
            "{extra} {diagnostic}"
        );
        assert!(!p.src.parent().unwrap().join(MANIFEST).exists());
    }
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn borrow_initialized_subslices_without_changing_the_buffer() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let p = input(temp.path(), EXAMPLE)?;
    let graph = Graph::new();
    let resolver = Resolver::new(&graph)?;
    let (root, _) = crate::staging::workspace()?;
    let (label, _) = emit::generate(&root, "slots", &p, &BTreeMap::new(), &resolver)?;
    let consumer = support::checked_package(&root, &label, "slots")?;
    let helper = support::dependency(&root, &consumer, MANIFEST, NAME)?.context("no slice extension")?;
    let client = temp.path().join("check.rs");
    fs::write(
        &client,
        r#"
use core::mem::MaybeUninit as Slot;
fn main() {
    let mut values = [Slot::new(55u64); 17];
    let original = values.as_ptr().cast::<u64>();
    let whole = unsafe { slots::view(&values[..]) };
    assert_eq!(whole.len(),17);
    assert_eq!(whole.as_ptr(),original);
    let other = unsafe { slots::head(&mut values[2..],13) };
    assert_eq!(other.as_ptr(),unsafe { original.add(2) });
    for (index, place) in other.iter_mut().enumerate() {
        *place=index as u64;
    }
    let (left,right)=values.split_at_mut(8);
    let (read,write)=unsafe { slots::pair(left,right) };
    assert_eq!(read,&[55,55,0,1,2,3,4,5]);
    assert_eq!(write.len(),9);
    write[0]=77;
    assert_eq!(unsafe { slots::view(&values[..]) },&[55,55,0,1,2,3,4,5,77,7,8,9,10,11,12,55,55]);
    let mut tail=[Slot::<u32>::uninit();9];
    tail[0]=Slot::new(103);
    let first=unsafe { slots::head(&mut tail[..],1) };
    assert_eq!(first[0],103);
    let empty=unsafe { slots::head(&mut tail[1..],0) };
    assert!(empty.is_empty());
    let units=[Slot::new(());31];
    assert_eq!(unsafe { slots::view(&units[..]) }.len(),31);
    println!("borrowed {} initialized elements",17);
}
"#,
    )?;
    crate::compare::unproved_dependency(
        &root,
        &label,
        &helper,
        &p.src.join("lib.rs"),
        &client,
        &[
            "error: `impl-InitializedSlice-T-for-core-mem-MaybeUninit-T-assume_init_ref` has goals that proofs/ doesn't answer",
            "error: `impl-InitializedSlice-T-for-core-mem-MaybeUninit-T-assume_init_mut` has goals that proofs/ doesn't answer",
        ],
    )
}
