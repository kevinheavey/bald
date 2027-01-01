use super::{Gap, checked};
use anyhow::{Context, Result};
use syn::{Item, TraitItem};

const INSERT: &str = r#"
use core::ptr as moves;
pub trait Store {
    fn hold(&self) -> &Vec<u8>;
    fn edit(&mut self) -> &mut Vec<u8>;
    fn add_piece<T: AsRef<[u8]>>(&mut self, offset: usize, source: T) {
        let piece = source.as_ref();
        let end = self.hold().len();
        assert!(offset <= end, "bad offset: {}", offset);
        self.edit().reserve(piece.len());
        unsafe {
            moves::copy(self.hold().as_ptr().add(offset), self.edit().as_mut_ptr().add(offset + piece.len()), end - offset);
            moves::copy_nonoverlapping(piece.as_ptr(), self.edit().as_mut_ptr().add(offset), piece.len());
            self.edit().set_len(end + piece.len());
        }
    }
}
"#;

fn parse(source: &str) -> Result<Option<Gap>> {
    let tree = syn::parse_file(source)?;
    let Item::Trait(t) = &tree.items[1] else { anyhow::bail!("expected owner") };
    let TraitItem::Fn(f) = &t.items[2] else { anyhow::bail!("expected insertion") };
    checked(f, "hold", "edit", source)
}

#[test]
fn preserve_evaluation_and_normalize_only_the_moves() -> Result<()> {
    let g = parse(INSERT)?.context("missing insertion")?;
    let caller = g.caller(INSERT)?;
    let before = INSERT.split_once("unsafe {").unwrap().0;
    assert!(caller.starts_with(before));
    assert_eq!(caller.matches(".as_ref()").count(), 1);
    assert!(caller.contains("self.edit().reserve(piece.len());"));
    assert!(caller.contains("::core::mem::take("));
    assert!(g.rust.contains("moves::copy(") && g.rust.contains("moves::copy_nonoverlapping("));
    assert!(g.verified.contains("moves::copy(") && g.verified.contains("::copy_to_raw(piece,"));
    for body in [&g.rust, &g.verified] {
        assert!(body.contains("end - offset") && body.contains("end + __bald_gap_count"));
        assert!(body.contains("offset + __bald_gap_count"));
        assert_eq!(body.matches("into_parts()").count(), 1);
        assert_eq!(body.matches("from_parts(").count(), 1);
        assert!(!body.contains(".reserve(") && !body.contains(".set_len("));
    }
    assert!(g.caller(&format!("{INSERT}\n{INSERT}")).is_err());
    assert!(g.caller(&INSERT.replace("end - offset", "end")).is_err());
    Ok(())
}

#[test]
fn reject_changed_offsets_counts_guards_and_effects() -> Result<()> {
    for (from, to) in [
        ("offset <= end", "offset < end"),
        ("let piece =", "let _ = source.as_ref(); let piece ="),
        ("end = self.hold().len()", "end = self.hold().capacity()"),
        ("edit().reserve", "edit().reserve_exact"),
        ("piece.len());\n        unsafe", "0);\n        unsafe"),
        ("end - offset", "end - offset - 1"),
        ("as_ptr().add(offset)", "as_ptr().add(0)"),
        ("offset + piece.len()", "offset"),
        ("copy(self", "copy_nonoverlapping(self"),
        ("copy_nonoverlapping(piece", "copy(piece"),
        ("piece.as_ptr()", "piece.as_ptr().add(1)"),
        ("as_mut_ptr().add(offset),", "as_mut_ptr().add(0),"),
        ("offset), piece.len()", "offset), end"),
        ("end + piece.len()", "end"),
        ("unsafe {", "unsafe { self.edit().clear();"),
        ("set_len(end", "set_len(1+end"),
        ("let end =", "let __bald_gap_vec = 0; let end ="),
        ("offset:", "rattle_byte_gap:"),
    ] {
        let bad = INSERT.replacen(from, to, 1);
        assert_ne!(bad, INSERT, "unmatched control {from}");
        assert!(parse(&bad)?.is_none(), "accepted {from} replaced by {to}");
    }
    Ok(())
}

#[test]
#[ignore = "check real rustc identities for the two pointer calls, assertion and conversion"]
fn resolve_each_operation() -> Result<()> {
    use crate::{
        graph::{Graph, Package},
        resolve::Resolver,
    };
    use std::fs;
    let temp = tempfile::tempdir()?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let p = Package { src: temp.path().join("src"), edition: "2021".into(), ..Default::default() };
    fs::create_dir(&p.src)?;
    let count = |code: &str, test: bool| -> Result<usize> {
        fs::write(p.src.join("lib.rs"), code)?;
        let rows = r.discover_mode("probe_octets", &p, &p.src, test)?;
        Ok(rows.lines().filter(|l| l.starts_with("byte_gap\t")).count())
    };
    for test in [false, true] {
        assert_eq!(count(INSERT, test)?, 1);
        for bad in [
            format!("macro_rules! assert {{ ($($t:tt)*) => {{ () }}; }}\n{INSERT}"),
            format!("trait AsRef<T:?Sized> {{ fn as_ref(&self)->&T; }}\n{INSERT}"),
            INSERT.replace("use core::ptr as moves;", "mod moves { pub use core::ptr::copy_nonoverlapping; pub unsafe fn copy(_: *const u8, _: *mut u8, _: usize) {} }"),
            INSERT.replace("use core::ptr as moves;", "mod moves { pub use core::ptr::copy; pub unsafe fn copy_nonoverlapping(_: *const u8, _: *mut u8, _: usize) {} }"),
        ] { assert_eq!(count(&bad,test)?,0,"shadowed operation: {bad}"); }
    }
    Ok(())
}
