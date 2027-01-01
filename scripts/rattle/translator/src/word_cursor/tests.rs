use super::*;
use crate::graph;

// Different parameter order, short body and an address returned to the
// caller. The second word is deliberately read at an aligned position.
const SCAN: &str = r#"
unsafe fn native(position: *const u8) -> usize {
    (position as *const usize).read_unaligned()
}
fn take(left: *const u8, right: *const u8) -> usize {
    (right as usize) - (left as usize)
}
pub fn sample(data: &[u8], invert: bool) -> Option<(usize, usize, u8)> {
    if data.len() < 17 { return None; }
    let begin = data.as_ptr();
    unsafe {
        let end = begin.add(data.len());
        let mut next = begin.add(8 - (begin as usize & 7));
        debug_assert!(begin < next);
        let first = native(begin);
        let second = *(next as *const usize);
        next = end.offset(-1);
        let tail = *next;
        let distance = take(begin, next);
        Some((if invert { first ^ second } else { first }, distance, tail))
    }
}
"#;

fn package(path: &Path, source: &str) -> Result<Package> {
    let src = path.join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), source)?;
    Ok(Package { src, edition: "2021".to_owned(), ..Package::default() })
}

#[test]
fn recognize_single_origin() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph::Graph::new();
    let resolver = Resolver::new(&g)?;
    let p = package(tmp.path(), SCAN)?;
    let facts = resolver.discover("walk", &p, &p.src)?;
    let ok = apply(&p.src, "walk", &p, &resolver, &facts)?.context("missing byte cursors")?;
    let ops = &ok.report["files"][0]["operations"];
    assert_eq!(ops["address"], 3);
    assert_eq!(ops["read"], 1);
    assert_eq!(ops["word"], 1);
    assert_eq!(ops["unaligned"], 1);
    assert_eq!(ops["pointer"], 3);
    let result = fs::read_to_string(p.src.join("lib.rs"))?;
    assert!(!result.contains("*const"));
    assert_eq!(result.matches("usize::from_ne_bytes").count(), 2);
    assert!(result.contains("native(__bald_cursor_bytes, begin)"));
    assert!(result.contains("let tail = __bald_cursor_bytes[next]"));
    Ok(())
}

#[test]
fn refuse_pointer_escapes_and_mixed_origins() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    for source in [
        SCAN.replace("let end =", "let _exposed = (begin,); let end ="),
        SCAN.replace("let end =", "let _spill = || begin; let end ="),
        SCAN.replace("let end =", "let _keep = native; let end ="),
        SCAN.replace("let end =", "let _foreign = data[1..].as_ptr(); let end ="),
        SCAN.replace("let end =", "let _write = begin as *mut u8; let end ="),
        SCAN.replace("let second =", "let _alias = &*(next as *const usize); let second ="),
        SCAN.replace("let second =", "let ref _alias = *(next as *const usize); let second ="),
        SCAN.replace("data: &[u8]", "data: &mut [u8]"),
        SCAN.replace("unsafe fn native", "pub unsafe fn native"),
        SCAN.replace("data: &[u8]", "data: &[u8], other: &[u8]").replace("native(begin)", "native(other.as_ptr())"),
        SCAN.replace("native(begin)", "native(begin.wrapping_add(0))"),
        format!("{SCAN} fn redirect() -> unsafe fn(*const u8) -> usize {{ native }}"),
    ] {
        let p = package(tmp.path(), &source)?;
        let facts = r.discover("walk", &p, &p.src)?;
        assert!(records(&p.src, &facts)?.is_empty(), "unexpected raw cursor support: {source}");
    }
    Ok(())
}

#[test]
fn reject_different_test_program() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let text = format!("{SCAN} #[cfg(test)] fn redirect() -> unsafe fn(*const u8) -> usize {{ native }}");
    let p = package(tmp.path(), &text)?;
    let facts = r.discover("walk", &p, &p.src)?;
    let error = apply(&p.src, "walk", &p, &r, &facts).unwrap_err();
    assert!(error.to_string().contains("under cfg(test)"), "{error:#}");
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, text);
    Ok(())
}
