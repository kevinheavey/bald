use super::*;

const PROVIDER: &str = r#"
use core::cell::Cell;
pub struct Samples(pub Cell<u32>, pub u32);
pub struct Readings<'a>(&'a Samples, bool);
impl<'a> Iterator for Readings<'a> {
    type Item = &'a u32;
    fn next(&mut self) -> Option<Self::Item> {
        self.0.0.set(self.0.0.get() + 100);
        if self.1 { None } else { self.1 = true; Some(&self.0.1) }
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.0.set(self.0.0.get() + 10);
        let n = if self.1 {0} else {1};
        (n,Some(n))
    }
    fn fold<B,F:FnMut(B, Self::Item) -> B>(self, start:B, mut f:F) -> B {
        self.0.0.set(self.0.0.get() + 1);
        if self.1 { start } else { f(start, &self.0.1) }
    }
}
impl<'a> IntoIterator for &'a Samples {
    type Item = &'a u32;
    type IntoIter = Readings<'a>;
    fn into_iter(self) -> Readings<'a> {
        self.0.set(self.0.get() + 1000);
        Readings(self, false)
    }
}
pub struct Sink(pub Vec<u32>);
impl Extend<(u32,)> for Sink {
    #[inline]
    fn extend<I: IntoIterator<Item=(u32,)>>(&mut self, iter:I) {
        let it = iter.into_iter();
        self.0.reserve(it.size_hint().0);
        it.for_each(move |(n,)| self.0.push(n));
    }
}
impl Extend<u32> for Sink {
    fn extend<X: IntoIterator<Item=u32>>(&mut self, input:X) {
        self.extend(input.into_iter().map(|n| (n + 1,)));
    }
}
impl<'a> Extend<&'a u32> for Sink {
    fn extend<X: IntoIterator<Item=&'a u32>>(&mut self, input:X) {
        self.extend(input.into_iter().copied());
    }
}
pub fn run() -> (u32, u32, u32) {
    let src = Samples(Cell::new(0), 41);
    let mut out = Sink(Vec::new());
    out.extend(&src);
    out.extend([5u32]);
    (src.0.get(),out.0[0],out.0[1])
}
"#;

const DRIVER: &str = r#"
fn main() {
    let (ops, first, second) = counts::run();
    assert_eq!(ops, 1011);
    assert_eq!(first, 42);
    assert_eq!(second, 6);
    println!("{ops} {first} {second}");
}
"#;

#[test]
fn delegate_through_copy_and_map_without_changing_unrelated_inputs() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let p = fixture(root, PROVIDER)?;
    let (label, report) = emit::generate(root, "counts", &p, &BTreeMap::new(), &r)?;
    let dispatch = report.iter().find(|c| c["rule"] == "resolved method forwarding").unwrap();
    assert_eq!(dispatch["original_concrete"], dispatch["concrete"]);
    assert!(dispatch["concrete"][0].as_object().is_some_and(|calls| calls.values().any(|n| n == 1)));
    let changes = &dispatch["files"][0]["extended"];
    assert_eq!(changes["methods"].as_object().unwrap().len(), 3);
    assert_eq!(changes["roots"].as_array().unwrap().len(), 1);
    let library = root.join(label.trim_start_matches("//")).join("src");
    let code = fs::read_to_string(library.join("lib.rs"))?;
    assert!(code.contains("out.__bald_extend(crate::__bald_dispatch::extended::FoldInput(&src))"));
    assert!(code.contains("out.extend([5u32])"));
    assert!(code.contains("self.extend(input.into_iter().copied());"));
    assert!(code.contains("self.0.reserve(it.__bald_size_hint().0);"));
    let src = root.join("client");
    fs::create_dir(&src)?;
    fs::write(src.join("main.rs"), DRIVER)?;
    let expected = b"1011 42 6\n";
    run_rust(root, &p.src, &src, expected)?;
    run_rust(root, &library, &src, expected)?;
    Ok(())
}

#[test]
fn reject_shared_state_in_an_extension_body() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let text = PROVIDER.replace(
        "let it = iter.into_iter();",
        r#"
        static SEEN: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);
        SEEN.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        let it = iter.into_iter();
    "#,
    );
    let p = fixture(root, &text)?;
    let error = emit::generate(root, "counts", &p, &BTreeMap::new(), &r).unwrap_err();
    ensure!(format!("{error:#}").contains("cannot duplicate an Extend body"), "{error:#}");
    Ok(())
}

#[test]
fn observing_the_source_or_adapter_type_blocks_specialization() -> Result<()> {
    for (line, expected) in [
        ("let _ = core::any::type_name::<I>();", "cannot duplicate an Extend body"),
        ("let _ = core::any::type_name_of_val(&iter);", "escapes the iterator chain"),
        ("let _ = core::mem::size_of_val(&iter);", "escapes the iterator chain"),
    ] {
        let graph = Graph::new();
        let r = Resolver::new(&graph)?;
        let tmp = tempfile::tempdir()?;
        let root = tmp.path();
        let text = PROVIDER.replace("let it = iter.into_iter();", &format!("{line} let it = iter.into_iter();"));
        let p = fixture(root, &text)?;
        let error = emit::generate(root, "counts", &p, &BTreeMap::new(), &r).unwrap_err();
        ensure!(format!("{error:#}").contains(expected), "{error:#}");
    }
    Ok(())
}

#[test]
fn no_specialization_when_the_iterator_also_overrides_copied() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let source = PROVIDER.replace(
        "fn size_hint",
        r#"
        fn copied<'b, T: Copy + 'b>(self) -> core::iter::Copied<Self>
            where Self: Sized + Iterator<Item=&'b T> {
            panic!("custom copied")
        }
        fn size_hint"#,
    );
    let p = fixture(root, &source)?;
    let facts = r.forward("counts", &p, &p.src, false)?;
    assert!(facts.contains("\tIterator\tcopied\t"));
    let mut plan = Plan::default();
    plan.declare(&p.src, &facts)?;
    plan.uses(&p.src, &facts)?;
    assert!(plan.files.values().all(|f| f.extended.roots.is_empty()));
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn execute_the_specialized_and_regular_paths() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let p = fixture(tmp.path(), PROVIDER)?;
    let (label, _) = emit::generate(&root, "counts", &p, &BTreeMap::new(), &r)?;
    let driver = tmp.path().join("client.rs");
    fs::write(&driver, DRIVER)?;
    crate::compare::run_units(&root, &[("counts".into(), &p, &label)], &driver, Default::default(), tmp.path(), &r)
}
