mod tails;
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
    let wrong = ok.publish(&p.src, "other").unwrap_err();
    assert!(wrong.to_string().contains("mismatched byte cursor stage"));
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
    let error = apply(&p.src, "walk", &p, &r, &facts).err().context("accepted mismatched test")?;
    assert!(error.to_string().contains("under cfg(test)"), "{error:#}");
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, text);
    Ok(())
}

#[test]
fn bind_claims_to_the_selected_code() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let p = package(tmp.path(), SCAN)?;
    let facts = r.discover("walk", &p, &p.src)?;
    let plan = apply(&p.src, "walk", &p, &r, &facts)?.context("missing byte cursors")?;
    let reads = &plan.report["native_reads"];
    assert_eq!(reads[0]["obligations"], json!(["native-returns", "sample-native-first-requires"]));
    let path = p.src.join("lib.rs");
    let body = fs::read_to_string(&path)?;
    fs::write(&path, body.replace("len() < 17", "len() < 7"))?;
    let e = plan.publish(&p.src, "walk").unwrap_err();
    assert!(e.to_string().contains("stale byte cursor proof input"), "{e:#}");
    assert!(!p.src.join("lib.rt").try_exists()?);
    assert!(!tmp.path().join("proofs").try_exists()?);
    Ok(())
}

#[test]
#[ignore = "requires stock proof and rejection of wrong native load and insufficient length"]
fn strict_native_value() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let p = package(tmp.path(), SCAN)?;
    let (root, _) = crate::staging::workspace()?;
    let (label, edits) = crate::emit::generate(&root, "walk", &p, &BTreeMap::new(), &r)?;
    let edit = edits.iter().find(|e| e["rule"] == "immutable byte cursors").context("missing cursor proof")?;
    let goals = &edit["native_reads"][0]["obligations"];
    assert_eq!(goals, &json!(["native-returns", "sample-native-first-requires"]));
    strict(
        &root,
        &label,
        &[
            (
                "::from_ne_bytes(*__bald_cursor_bytes[position..]",
                "::from_be_bytes(*__bald_cursor_bytes[position..]",
                "native-returns",
            ),
            ("data.len() < 17", "data.len() < 7", "sample-native-first-requires"),
        ],
    )
}

fn strict(root: &Path, label: &str, invalid: &[(&str, &str, &str)]) -> Result<()> {
    use std::process::Command;
    let build = |name: &str| Command::new("bazel").current_dir(root).args(["build", "--jobs=1", name]).output();
    let out = build(label)?;
    ensure!(out.status.success(), "missing positive proof: {}", String::from_utf8_lossy(&out.stderr));
    let library = root.join("bazel-bin").join(label.trim_start_matches("//")).join("walk");
    ensure!(
        ["theorem", "tests.theorem", "typing"].iter().all(|ext| library.with_extension(ext).is_file()),
        "missing word reader verdict"
    );
    eprintln!("strict native read {label}");
    let original = root.join(label.trim_start_matches("//"));
    let path = "src/lib.rt";
    let base = fs::read_to_string(original.join(path))?;
    for &(from, to, goal) in invalid {
        assert_eq!(base.matches(from).count(), 1);
        let bad = tempfile::Builder::new().prefix("invalid_cursor_").tempdir_in(root)?;
        let copy = bad.path().join("walk");
        fs::create_dir(&copy)?;
        for name in ["src", "proofs"] {
            crate::emit::copy(&original.join(name), &copy.join(name))?;
        }
        fs::copy(original.join("BUILD.bazel"), copy.join("BUILD.bazel"))?;
        fs::write(copy.join(path), base.replace(from, to))?;
        let label = format!("//{}/walk", bad.path().file_name().unwrap().to_string_lossy());
        let result = build(&label)?;
        let log = String::from_utf8(result.stderr)?;
        ensure!(
            result.status.code() == Some(1)
                && log.contains("/proofs/ByteWords.antt:")
                && log.contains(&format!("{goal} k = grind auto")),
            "expected rejection of {goal}: {log}"
        );
    }
    Ok(())
}

// One aligned word per iteration instead of a pair, no type parameters,
// no predicate argument and different bindings throughout.
const SINGLE: &str = r#"
use core::cmp;
unsafe fn head(point: *const u8) -> usize {
    (point as *const usize).read_unaligned()
}
fn distance(cursor: *const u8, origin: *const u8) -> usize {
    (cursor as usize) - (origin as usize)
}
unsafe fn rest(lo: *const u8, hi: *const u8, mut it: *const u8) -> Option<usize> {
    while it < hi {
        if *it != 0 { return Some(distance(it, lo)); }
        it = it.add(1);
    }
    None
}
pub fn nonzero(bytes: &[u8]) -> Option<usize> {
    let origin = bytes.as_ptr();
    let limit = cmp::min(8usize, bytes.len());
    unsafe {
        let stop = origin.add(bytes.len());
        if bytes.len() < 8 { return rest(origin, stop, origin); }
        let initial = head(origin);
        if initial != 0 { return rest(origin, stop, origin); }
        let mut at = origin.add(8 - (origin as usize & 7));
        while limit == 8 && at <= stop.sub(limit) {
            let actual = *(at as *const usize);
            if actual != 0 { break; }
            at = at.add(limit);
        }
        rest(origin, stop, at)
    }
}
"#;

#[test]
fn scan_requires_resolved_minimum_and_exact_distance() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    for (text, active, minimum) in [
        (SINGLE.to_owned(), true, true),
        (
            SINGLE.replace("use core::cmp;", "mod cmp { pub fn min(x: usize, y: usize) -> usize { x.max(y) } }"),
            false,
            false,
        ),
        (SINGLE.replace(" - (origin as usize)", " ^ (origin as usize)"), false, true),
        (SINGLE.replace("limit == 8 && at <= stop.sub(limit)", "at < stop"), false, true),
        (format!("{SINGLE} fn __bald_read_byte() {{}}"), false, true),
    ] {
        let p = package(tmp.path(), &text)?;
        let steps = records(&p.src, &r.discover("walk", &p, &p.src)?)?;
        let steps = steps.values().next().context("missing byte loop")?;
        assert_eq!(steps.iter().any(|s| s.op == "minimum"), minimum);
        let after = render(&text, steps)?;
        assert_eq!(after.scan.is_some(), active, "{text}");
        assert_eq!(after.text.contains("self::head("), active);
        assert_eq!(after.text.contains("::core::primitive::usize::min"), active);
        assert_eq!(after.text.contains("self::__bald_read_byte"), active);
    }
    Ok(())
}

#[test]
#[ignore = "requires stock proof, then failure at an overread and a wrong byte result"]
fn strict_windows() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let p = package(tmp.path(), SINGLE)?;
    let (root, _) = crate::staging::workspace()?;
    let (label, edits) = crate::emit::generate(&root, "walk", &p, &BTreeMap::new(), &r)?;
    let plan = edits.iter().find(|e| e["rule"] == "immutable byte cursors").context("missing byte proof")?;
    let read = &plan["native_reads"][0];
    assert_eq!(read["checked_loops"], json!(["rest", "nonzero"]));
    assert_eq!(
        read["obligations"],
        json!([
            "head-returns",
            "nonzero-head-initial-requires",
            "rest-__bald_read_byte-requires",
            "nonzero-head-actual-requires",
            "__bald_read_byte-returns"
        ])
    );
    strict(
        &root,
        &label,
        &[
            (
                "self::head(__bald_cursor_bytes, at)",
                "self::head(__bald_cursor_bytes, at + 1)",
                "nonzero-head-actual-requires",
            ),
            (
                "self::__bald_read_byte(__bald_cursor_bytes, it)",
                "self::__bald_read_byte(__bald_cursor_bytes, hi)",
                "rest-__bald_read_byte-requires",
            ),
            ("octets[pos]", "octets[0]", "__bald_read_byte-returns"),
        ],
    )
}
