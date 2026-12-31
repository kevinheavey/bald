use super::*;
use crate::{emit, graph::Graph};

const INPUT: &str = include_str!("../../fixtures/reach/cyclic.rs");

fn graph(root: &Path, body: &str) -> Result<Graph> {
    let src = root.join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), body)?;
    let p = Package { src, edition: "2024".into(), ..Default::default() };
    Ok(Graph::from([("ticket".into(), p)]))
}

#[test]
fn preserves_callers_and_checks_helper_bytes() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let g = graph(root, INPUT)?;
    let r = Resolver::new(&g)?;
    let (label, edits) = emit::generate(root, "ticket", &g["ticket"], &BTreeMap::new(), &r)?;
    let edit = edits.iter().find(|e| e["rule"] == RULE).context("missing cyclic change")?;
    assert_eq!(edit["sites"].as_array().unwrap().len(), 5);
    assert_eq!(edit["comparisons"].as_array().unwrap().len(), 2);
    assert_eq!(edit["requires_review"], true);
    assert_eq!(edit["payload"], "Record");
    let src = root.join(label.trim_start_matches("//")).join("src");
    check_helper(&src, &edits)?;
    let generated = src.join("lib.rs");
    let bytes = fs::read_to_string(&generated)?;
    for fragment in [
        "record: __BaldCyclicOwner<Record>",
        "this: __BaldCyclicObserver<Record>",
        "__BaldCyclicOwner::new_cyclic(|this: &__BaldCyclicObserver<Record>|",
        "__BaldCyclicOwner::downgrade(&self.record)",
    ] {
        assert!(bytes.contains(fragment), "missing {fragment}");
    }
    assert_eq!(fs::read_to_string(g["ticket"].src.join("lib.rs"))?, INPUT);
    // Corrupt a separate copy, never a package at its content address.
    let other = root.join("audit");
    fs::create_dir(&other)?;
    fs::write(other.join("lib.rs"), bytes.replace("fence(Acquire);", ""))?;
    ensure!(check_helper(&other, &edits).is_err(), "accepted a changed destructor");
    Ok(())
}

#[test]
fn ignores_a_different_arc() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph(tmp.path(), "struct Arc; impl Arc { fn new_cyclic(n:u32)->u32{n} } fn f()->u32{Arc::new_cyclic(7)}")?;
    let r = Resolver::new(&g)?;
    let p = &g["ticket"];
    ensure!(!candidate(&r.discover("ticket", p, &p.src)?), "unrelated Arc");
    Ok(())
}

// Exercise both alternatives, including the end of the payload's life.
// A wrong eager evaluation, a retained strong owner, or a changed drop
// point must be visible to the caller.
fn mapped() -> String {
    INPUT
        .replace(
            "let result = last.number;",
            r#"let result = last.number;
        let count = || late.upgrade().map_or_else(
            || { assert_eq!(DROPS.load(Ordering::Relaxed), start+1); 0 },
            |live| { assert_eq!(DROPS.load(Ordering::Relaxed), start); live.number+1 },
        );
        assert_eq!(count(),result+1);"#,
        )
        .replace(
            "assert!(late.upgrade().is_none());",
            "assert_eq!(count(),0);\n        assert!(late.upgrade().is_none());",
        )
}

#[test]
fn compare_both_local_option_closures() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let input = mapped();
    assert!(input.contains("assert_eq!(count(),0)"));
    let g = graph(root, &input)?;
    let r = Resolver::new(&g)?;
    let (label, edits) = emit::generate(root, "ticket", &g["ticket"], &BTreeMap::new(), &r)?;
    let edit = edits.iter().find(|e| e["rule"] == RULE).context("missing cyclic change")?;
    assert_eq!(edit["comparisons"].as_array().unwrap().len(), 2);
    assert_eq!(edit["requires_review"], true);
    let code = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(code.contains("late.upgrade().map_or_else("));
    Ok(())
}

#[test]
#[ignore = "requires the stock Rattle library and Bazel"]
fn cyclic_lifetime_in_linked_code() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph(tmp.path(), &mapped())?;
    let r = Resolver::new(&g)?;
    let (root, _) = crate::staging::workspace()?;
    let (label, edits) = emit::generate(&root, "ticket", &g["ticket"], &BTreeMap::new(), &r)?;
    ensure!(edits.iter().any(|e| e["rule"] == RULE), "missing cyclic rule");
    let program = "fn main(){for value in 0..257 {assert_eq!(ticket::Ticket::new(value).exercise(),value);}}";
    crate::compare::fixture::rust_client(tmp.path(), &g["ticket"].src.join("lib.rs"), "ticket", program, b"")?;
    crate::compare::fixture::native_client(&root, &label, program, b"")
}

#[test]
fn rejects_unchecked_owners_and_uses() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph(tmp.path(), INPUT)?;
    let r = Resolver::new(&g)?;
    let pkg = &g["ticket"];
    let id = "ticket";
    let src = &pkg.src;
    let check = |body: &str| -> Result<String> {
        fs::write(src.join("lib.rs"), body)?;
        let rows = r.discover(id, pkg, src)?;
        ensure!(candidate(&rows), "undetected cyclic constructor");
        let error = apply(src, id, pkg, &r, &rows).expect_err("accepted changed ownership");
        Ok(format!("{error:#}"))
    };
    for (variant, message) in [
        (format!("#![forbid(unsafe_code)]\n{INPUT}"), "implementation of an `unsafe` trait"),
        (format!("#![cfg_attr(test, deny(unsafe_code))]\n{INPUT}"), "implementation of an `unsafe` trait"),
        (INPUT.replace("struct Record {", "pub struct Record {"), "private cyclic payload"),
        (INPUT.replace("    record: Arc<Record>", "    pub record: Arc<Record>"), "ordinary private cyclic field"),
        (INPUT.replace("pub struct Ticket {", "#[repr(C)] pub struct Ticket {"), "ordinary private cyclic field"),
        (INPUT.replace("Arc::new_cyclic", "Arc::<Record>::new_cyclic"), "direct standard Arc operation"),
        (INPUT.replace("this: &Weak<Record>", "this: &std::sync::Weak<Record>"), "unqualified cyclic handle"),
        (
            INPUT.replace("let late = Arc::downgrade", "let __bald_cycle = 0; let late = Arc::downgrade"),
            "helper name collision",
        ),
        (
            INPUT.replace(
                "let late = Arc::downgrade",
                "#[cfg(test)] let extra = Arc::downgrade(&self.record); let late = Arc::downgrade",
            ),
            "differs between",
        ),
        (
            INPUT.replace(
                "let result = last.number;",
                r#"let result = late.upgrade().map_or_else(
                || 0, |owner| std::any::type_name_of_val(&owner).len());"#,
            ),
            "unsupported cyclic owner use",
        ),
        (
            INPUT.replace(
                "let result = last.number;",
                r#"fn recycle<T>(_: T)->usize {1}
                let result = late.upgrade().map_or_else(|| 0, recycle);"#,
            ),
            "unsupported cyclic owner use",
        ),
        (
            INPUT.replace(
                "let result = last.number;",
                r#"trait Other<T> {
                fn map_or_else<D:FnOnce()->usize,F:FnOnce(T)->usize>(self,d:D,f:F)->usize;
            }
            impl<T> Other<T> for Option<T> {
                fn map_or_else<D:FnOnce()->usize,F:FnOnce(T)->usize>(self,d:D,f:F)->usize { self.map_or_else(d,f) }
            }
            let result=Other::map_or_else(late.upgrade(),||0,|v|v.number);"#,
            ),
            "unsupported cyclic owner use",
        ),
        (
            INPUT.replace(
                "let late = Arc::downgrade",
                "let _name = std::any::type_name_of_val(&self.record); let late = Arc::downgrade",
            ),
            "unsupported cyclic owner use",
        ),
        (
            INPUT.replace("let late = Arc::downgrade", "let _raw = &raw const self.record; let late = Arc::downgrade"),
            "unsupported cyclic owner use",
        ),
        (
            INPUT.replace(
                "let late = Arc::downgrade",
                "let _erased = &self.record as &dyn std::any::Any; let late = Arc::downgrade",
            ),
            "unsupported cyclic owner use",
        ),
    ] {
        ensure!(variant != INPUT, "missing mutation for {message}");
        let why = check(&variant)?;
        ensure!(why.contains(message), "expected {message}, got {why}");
    }
    Ok(())
}

#[test]
fn matches_local_structure_after_renaming() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let source = INPUT.replace("Record", "Claim").replace("Ticket", "Permit").replace("this", "callback");
    let g = graph(tmp.path(), &source)?;
    let r = Resolver::new(&g)?;
    let pkg = &g["ticket"];
    let rows = r.discover("ticket", pkg, &pkg.src)?;
    let edit = apply(&pkg.src, "ticket", pkg, &r, &rows)?;
    assert_eq!(edit["payload"], "Claim");
    Ok(())
}
