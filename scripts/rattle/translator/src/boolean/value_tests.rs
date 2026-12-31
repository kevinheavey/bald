use super::*;
use crate::{emit, graph::Graph};
const SOURCE: &str = r#"#![deny(warnings)]
mod defs {
    #[derive(Debug,Copy,Clone,PartialEq,Eq)]
    #[repr(transparent)]
    pub struct Tag<const SPECIAL: bool>(pub u64);
    impl<const SPECIAL: bool> Tag<SPECIAL> {
        /// A value that remains usable as a pattern.
        pub const LAST: Self = Self(0x1234);
        pub const EMPTY: Self = Self(0);
        pub const fn value(self)->u64 { self.0 }
    }
}
pub use defs::Tag;
pub const INITIAL:Tag<true>=Tag::EMPTY;
#[cfg(test)] pub fn in_tests()->Tag<false> {Tag::LAST}
"#;
const READ: &str = r#"use indirect::Word;
const C:Word<true>=Word::LAST;
pub const OTHER:Word<false>=Word::EMPTY;
pub struct Second;
impl Second { pub const LAST:Second=Second; }
pub fn inspect(x:Word<false>)->u64{x.value()}
pub fn pair()->(Word<true>, Word<true>) { (Word::LAST, Word::EMPTY) }
pub fn run()->u64{
    let entry:&'static Word<true>=&Word::LAST;
    let _other=Second::LAST;
    let both=inspect(Word::LAST)+C.value();
    match *entry{Word::<true>::LAST=>both+OTHER.0,_=>0}
}
#[cfg(test)] pub const ALSO:Word<true>=Word::LAST;"#;
const CLIENT: &str = r#"fn main(){println!("{}", values_consumer::run())}"#;
fn graph(root: &Path, source: &str, consumer: &str) -> Result<Graph> {
    let mut graph = Graph::new();
    for (name, code, dep) in [
        ("typed_flags", source, None),
        ("indirect", "pub use typed_flags::Tag as Word;", Some("typed_flags")),
        ("values_consumer", consumer, Some("indirect")),
    ] {
        let src = root.join(name);
        fs::create_dir(&src)?;
        fs::write(src.join("lib.rs"), code)?;
        graph.insert(
            name.to_owned(),
            Package {
                src,
                edition: "2024".into(),
                deps: dep.into_iter().map(str::to_owned).collect(),
                profile: json!({"debug_assertions":false,"overflow_checks":false}),
                ..Default::default()
            },
        );
    }
    Ok(graph)
}
fn generate(root: &Path, graph: &Graph, r: &Resolver<'_>) -> Result<BTreeMap<String, String>> {
    let mut labels = BTreeMap::new();
    for name in crate::graph::order(graph) {
        let (label, _) = emit::generate(root, &name, &graph[&name], &labels, r)?;
        labels.insert(name, label);
    }
    Ok(labels)
}
#[test]
fn two_constructors_through_reexport_and_pattern() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let graph = graph(root, SOURCE, READ)?;
    let r = Resolver::new(&graph)?;
    let labels = generate(root, &graph, &r)?;
    for name in ["typed_flags", "indirect", "values_consumer"] {
        let path = root.join(labels[name].trim_start_matches("//"));
        let data: Value = serde_json::from_slice(&fs::read(path.join("boolean.json"))?)?;
        assert_eq!(data["typed_flags::defs::Tag::LAST"]["bits"], "4660");
        assert_eq!(data["typed_flags::defs::Tag::EMPTY"]["bits"], "0");
        let text = fs::read_to_string(path.join("src/lib.rs"))?;
        if name == "typed_flags" {
            assert!(text.contains("pub const LAST: Self = <Self as __BaldValue"), "{text}");
            assert_eq!(text.matches("pub trait __BaldValue").count(), 2);
            assert_eq!(text.matches("pub const fn value").count(), 1);
        } else if name == "values_consumer" {
            assert_eq!(text, READ);
        }
    }
    assert_eq!(fs::read_to_string(graph["typed_flags"].src.join("lib.rs"))?, SOURCE);
    let fresh = Resolver::new(&graph)?;
    for unit in crate::graph::order(&graph) {
        replay(root, &unit, &graph[&unit], &labels[&unit], &labels, &fresh)?;
    }
    Ok(())
}

#[test]
fn reject_generic_constant_even_if_a_trait_would_still_compile() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let graph = graph(
        root,
        SOURCE,
        r#"
        use indirect::Word;
        pub trait Alternative:Sized{ const LAST:Self; }
        impl<const FLAG:bool> Alternative for Word<FLAG> { const LAST:Self=Word(7); }
        pub fn get<const FLAG:bool>()->Word<FLAG>{Word::<FLAG>::LAST}
    "#,
    )?;
    let r = Resolver::new(&graph)?;
    let error = generate(root, &graph, &r).unwrap_err();
    assert!(format!("{error:#}").contains("unresolved boolean argument"), "{error:#}");
    Ok(())
}
#[test]
#[ignore = "executes a Rattle binary through Bazel"]
fn compare_nonzero_constants_and_promoted_borrows() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let graph = graph(tmp.path(), SOURCE, READ)?;
    let r = Resolver::new(&graph)?;
    let (root, _) = crate::staging::workspace()?;
    let labels = generate(&root, &graph, &r)?;
    crate::compare::fixture::rust_graph_client(&graph, &r, "values_consumer", CLIENT, b"9320\n")?;
    crate::compare::fixture::native_client(&root, &labels["values_consumer"], CLIENT, b"9320\n")
}

#[test]
fn recheck_rejects_changed_constructor_selection_and_value() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let graph = graph(root, SOURCE, READ)?;
    let r = Resolver::new(&graph)?;
    let labels = generate(root, &graph, &r)?;
    let id = "typed_flags";
    let p = &graph[id];
    let dir = root.join(labels[id].trim_start_matches("//"));
    let registry = load(root, [labels[id].as_str()].into_iter())?;
    let stage = dir.join("src");
    let before = r.discover(id, p, &p.src)?;
    let after = r.discover(id, p, &stage)?;
    values::check(&before, &after, &registry)?;
    let file = stage.join("lib.rs");
    let text = fs::read_to_string(&file)?;
    let replace = text.replacen("Self(0x1234)", "Self(0x1235)", 1);
    assert_ne!(text, replace);
    fs::write(&file, replace)?;
    let changed = r.discover(id, p, &stage)?;
    assert!(values::check(&before, &changed, &registry).is_err());

    let other = "values_consumer";
    let consumer = &graph[other];
    let before = r.discover(other, consumer, &consumer.src)?;
    let stage = root.join(labels[other].trim_start_matches("//")).join("src");
    let after = r.discover(other, consumer, &stage)?;
    assert!(
        after
            .lines()
            .any(|row| row == "boolean_read\ttyped_flags::defs::Tag::LAST\tpattern\ttrue\tvalues_consumer::run"),
        "{after}"
    );
    assert!(
        after
            .lines()
            .any(|row| row == "boolean_read\ttyped_flags::defs::Tag::LAST\texpression\tfalse\tvalues_consumer::run")
    );
    values::check(&before, &after, &registry)?;
    for changed in [
        READ.replace("Word::<true>::LAST=>", "Word::<true>::EMPTY=>"),
        READ.replace("const C:Word<true>", "const C:Word<false>"),
        READ.replace("(Word::LAST, Word::EMPTY)", "(Word::EMPTY, Word::LAST)"),
    ] {
        assert_ne!(READ, changed);
        fs::write(stage.join("lib.rs"), changed)?;
        let current = r.discover(other, consumer, &stage)?;
        assert!(values::check(&before, &current, &registry).is_err());
    }
    Ok(())
}

#[test]
fn refuse_test_dependent_or_ambiguous_declarations() -> Result<()> {
    for (source, reason) in [
        (
            SOURCE
                .replace("pub const LAST:", "#[cfg(not(test))] pub const LAST:")
                .replace(" {Tag::LAST}", " {Tag::EMPTY}"),
            "expected simple Self constant",
        ),
        (SOURCE.replace("pub const LAST:", "#[allow(dead_code)] pub const LAST:"), "expected simple Self constant"),
        (
            SOURCE.replace("impl<const SPECIAL: bool>", "#[cfg(any(test,not(test)))] impl<const SPECIAL: bool>"),
            "unsupported newtype impl",
        ),
    ] {
        let tmp = tempfile::tempdir()?;
        let graph = graph(tmp.path(), &source, READ)?;
        let r = Resolver::new(&graph)?;
        let id = "typed_flags";
        let result = emit::generate(tmp.path(), id, &graph[id], &BTreeMap::new(), &r);
        let error = result.unwrap_err();
        assert!(format!("{error:#}").contains(reason), "{error:#}");
    }
    Ok(())
}
