use super::*;

// Different names and threshold, conversion from the second parameter,
// both a shim and an inherent addition, and an independent test caller.
const TAIL: &str = r#"
fn offset(x: *const u8, y: *const u8) -> usize {
    debug_assert!(x >= y);
    (x as usize) - (y as usize)
}
unsafe fn advance(p: *const u8, amount: usize) -> *const u8 {
    p.add(amount)
}
#[inline(always)]
unsafe fn after(lo: *const u8, hi: *const u8, mut at: *const u8) -> usize {
    debug_assert!(lo <= at);
    debug_assert!(at <= hi);
    while at < hi {
        if *at > 42 {
            return offset(at, lo);
        }
        at = at.offset(1);
    }
    offset(hi, lo)
}
pub fn query(skip: usize, bytes: &[u8]) -> usize {
    let base = bytes.as_ptr();
    let end = bytes[bytes.len()..].as_ptr();
    let mut current = base;
    unsafe {
        if skip > bytes.len() { return bytes.len(); }
        if skip > 0 { current = current.add(1); current = advance(current, skip - 1); }
        after(base, end, current)
    }
}
#[cfg(test)]
pub fn extra(data: &[u8]) -> usize {
    let a = data.as_ptr();
    let z = data[data.len()..].as_ptr();
    let mut next = a;
    unsafe {
        if data.len() >= 2 { next = next.add(2); }
        after(a, z, next)
    }
}
"#;

fn stage(p: &Package, r: &Resolver<'_>) -> Result<Option<Plan>> {
    apply(&p.src, "walk", p, r, &r.discover("walk", p, &p.src)?)
}

#[test]
fn typed_suffix_calls_and_test_only_caller() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let p = package(tmp.path(), TAIL)?;
    let plan = stage(&p, &r)?.context("missing byte suffix")?;
    let item = &plan.report["scalar_tails"][0];
    assert_eq!(item["release_calls"], 1);
    assert_eq!(item["test_calls"], 2);
    assert_eq!(item["first_at_least"], 43);
    let callers = fs::read_to_string(p.src.join("lib.rs"))?;
    assert!(callers.contains("current = current.add(1); current = advance(current, skip - 1);"));
    assert!(callers.contains("after(bytes, ::core::primitive::usize::wrapping_sub(current as "));
    assert!(callers.contains("after(data, ::core::primitive::usize::wrapping_sub(next as "));
    let file = p.src.join(item["file"].as_str().unwrap());
    let projected = fs::read_to_string(&file)?;
    assert!(!projected.contains("*const"));
    assert!(projected.contains("if __bald_tail_byte(__bald_tail_data, at) > 42"));
    fs::write(&file, projected.replace("> 42", "> 41"))?;
    let e = plan.publish(&p.src, "walk").unwrap_err();
    assert!(e.to_string().contains("stale scalar tail proof input"), "{e:#}");
    assert!(!file.with_extension("rt").try_exists()?);
    Ok(())
}

#[test]
fn reject_other_origins_updates_and_escapes() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let before = |stmt: &str| TAIL.replace("after(base,", &format!("{stmt} after(base,"));
    for text in [
        TAIL.replace("let end = bytes[bytes.len()..].as_ptr()", "let end = bytes.as_ptr()"),
        TAIL.replace("after(base, end, current)", "after(base, current, end)"),
        TAIL.replace("current.add(1)", "current.wrapping_add(1)"),
        TAIL.replace("p.add(amount)", "p.wrapping_add(amount)"),
        TAIL.replace("current = advance(current, skip - 1)", "current = bytes[1..].as_ptr()"),
        TAIL.replace("current = base", "current = end"),
        TAIL.replace("unsafe fn after", "pub unsafe fn after"),
        format!("macro_rules! debug_assert {{ ($e:expr) => {{ if !$e {{ return 0; }} }} }}\n{TAIL}"),
        before("let bytes = &bytes[..0];"),
        before("const bytes: &[u8] = b\"shadow\";"),
        before("let ref mut borrowed = current; *borrowed = end;"),
        before("let _taken = &raw mut current;"),
        before("current.clone_from(&end);"),
        before("let _capture = || current;"),
        before("let _alias = after;"),
        before("let _another = after(end, base, current);"),
    ] {
        let p = package(tmp.path(), &text)?;
        let rows = r.discover("walk", &p, &p.src)?;
        assert!(observations(&p.src, &rows, tail::TAG)?.is_empty(), "unsound byte tail: {text}");
    }
    Ok(())
}

#[test]
fn reject_other_scanners_and_test_programs() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    for text in [
        TAIL.replace("> 42", ">= 42"),
        TAIL.replace("at.offset(1)", "at.offset(2)"),
        TAIL.replace("return offset(at, lo)", "return offset(hi, lo)"),
        TAIL.replace(" - (y as usize)", " ^ (y as usize)"),
        TAIL.replace("lo <= at", "lo < at"),
        TAIL.replace("while at < hi", "while at <= hi"),
        format!("{TAIL} const __bald_tail_data: usize = 0;"),
    ] {
        let p = package(tmp.path(), &text)?;
        assert!(stage(&p, &r)?.is_none(), "accepted other scan: {text}");
        assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, text);
    }
    let text = TAIL.replace("next = next.add(2)", "next = next.wrapping_add(2)");
    let p = package(tmp.path(), &text)?;
    let e = stage(&p, &r).err().context("accepted different test scan")?;
    assert!(e.to_string().contains("scalar tail under cfg(test)"), "{e:#}");
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, text);
    Ok(())
}

// Isolate only the generated suffix proof. The full original source
// remains the Rust oracle, including the pointer-difference helper.
// Both wrappers assert the same range before calling the private code.
fn isolate(root: &Path, tmp: &Path, r: &Resolver<'_>) -> Result<(Package, String)> {
    use crate::emit;
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let key = "bstr@1.13.1";
    let graph = graph::load(repo, &[key.to_owned()], false, &["--release".into()])?;
    let selected = &graph[&graph::root_key(&graph, key)?];
    let original = selected.src.join("ascii.rs");
    let source = fs::read_to_string(&original)?;
    let projected = tempfile::tempdir_in(root)?;
    let mut p = package(projected.path(), &source)?;
    p.edition = selected.edition.clone();
    p.features = selected.features.clone();
    p.profile = selected.profile.clone();
    let plan = stage(&p, r)?.context("missing selected scalar suffix")?;
    let item = &plan.report["scalar_tails"][0];
    ensure!(
        item["release_calls"] == 2 && item["test_calls"] == 4 && item["first_at_least"] == 128,
        "missing selected scalar suffix calls: {item}"
    );
    let helper = item["helper"].as_str().context("missing selected suffix name")?;
    let head = "pub fn scan(data: &[u8], from: usize) -> usize { assert!(from <= data.len());";
    let wrapper = format!("mod rattle_byte_tail;\n{head} unsafe {{rattle_byte_tail::{helper}(data, from)}} }}");
    fs::write(p.src.join("lib.rs"), wrapper)?;
    let reference = format!(
        r#"include!("selected.rs");
        {head} unsafe {{ {helper}(data.as_ptr(),data[data.len()..].as_ptr(),data[from..].as_ptr()) }} }}"#
    );
    let mut oracle = package(&tmp.join("reference-source"), &reference)?;
    oracle.edition = p.edition.clone();
    oracle.profile = p.profile.clone();
    oracle.features = p.features.clone();
    fs::copy(&original, oracle.src.join("selected.rs"))?;
    let (label, _) = emit::generate(root, "walk", &p, &BTreeMap::new(), r)?;
    let stage = projected.path();
    fs::copy(root.join(label.trim_start_matches("//")).join("BUILD.bazel"), stage.join("BUILD.bazel"))?;
    plan.publish(&p.src, "walk")?;
    fs::create_dir_all(stage.join("specs"))?;
    crate::contracts::index(stage, "walk")?;
    ensure!(
        fs::read_to_string(&original)? == source && fs::read_to_string(oracle.src.join("selected.rs"))? == source,
        "changed selected scalar input"
    );
    Ok((oracle, emit::publish(root, "walk", projected)?))
}

#[test]
#[ignore = "stock suffix verdict, selected Rust differential, and rejection of incorrect search results"]
fn strict_selected_tail() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let (p, label) = isolate(&root, tmp.path(), &r)?;
    let driver = Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/byte_tail.rs");
    eprintln!("selected scalar suffix {label}");
    crate::compare::run_units(&root, &[("walk".into(), &p, &label)], &driver, Default::default(), tmp.path(), &r)?;
    let report: Value = serde_json::from_slice(&fs::read(tmp.path().join("comparison.json"))?)?;
    let client = report["client_label"].as_str().context("missing scalar driver")?;
    let exe = root.join("bazel-bin").join(client.trim_start_matches("//")).join("driver_compare");
    ensure!(
        report["matched"] == true
            && report["runs"]["rattle"][0]["stdout"]["newlines"] == 66033
            && !exe.with_extension("unproved").try_exists()?
            && report["executables"]["rattle"]["sha256"] == crate::reports::digest(&exe.with_extension("verdict"))?,
        "missing strict scalar suffix verdict"
    );
    eprintln!("strict scalar suffix {client} {}", report["runs"]["rattle"][0]["stdout"]);
    negatives(&root, &label)
}

fn negatives(root: &Path, label: &str) -> Result<()> {
    let original = root.join(label.trim_start_matches("//"));
    let path = "src/rattle_byte_tail.rt";
    let base = fs::read_to_string(original.join(path))?;
    for (from, to) in [
        ("> 0x7F", "> 0x80"),
        ("sub(ptr, start_ptr)", "sub(end_ptr, start_ptr)"),
        ("::wrapping_add(ptr, 1)", "::wrapping_add(ptr, 2)"),
    ] {
        assert_eq!(base.matches(from).count(), 1);
        let bad = tempfile::Builder::new().prefix("invalid_tail_").tempdir_in(root)?;
        let copy = bad.path().join("walk");
        fs::create_dir(&copy)?;
        for dir in ["src", "proofs"] {
            crate::emit::copy(&original.join(dir), &copy.join(dir))?;
        }
        fs::copy(original.join("BUILD.bazel"), copy.join("BUILD.bazel"))?;
        fs::write(copy.join(path), base.replace(from, to))?;
        let target = format!("//{}/walk", bad.path().file_name().unwrap().to_string_lossy());
        let out =
            std::process::Command::new("bazel").current_dir(root).args(["build", "--jobs=1", &target]).output()?;
        let log = String::from_utf8(out.stderr)?;
        ensure!(
            out.status.code() == Some(1)
                && log.contains("has goals that its tactic doesn't prove")
                && log.contains("first_non_ascii_byte_slow"),
            "wrong result for {to}: {log}"
        );
    }
    Ok(())
}
