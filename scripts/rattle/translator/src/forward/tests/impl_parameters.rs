use super::*;

// Isolate the Rust dispatch pass from target-specific interface errors
// in dependencies. No Rattle library or successful probe is published.
#[test]
#[ignore = "requires the locked Cargo registry sources"]
fn locked_delegating_collections() -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let request = "hashbrown@0.15.5";
    let graph = crate::graph::load(repo, &[request.into()], false, &["--release".into()])?;
    let key = crate::graph::root_key(&graph, request)?;
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let mut labels = BTreeMap::new();
    let selected = crate::graph::closure(&graph, std::slice::from_ref(&key))?;
    let order = crate::graph::order(&graph).into_iter().filter(|name| selected.contains(name)).collect::<Vec<_>>();
    let r = Resolver::for_translation(&graph, &order)?;
    for name in &order {
        let p = &graph[name];
        let id = ident(name);
        fs::create_dir(root.join(&id))?;
        let src = root.join(&id).join("src");
        emit::copy(&p.src, &src).with_context(|| format!("copying {id}"))?;
        let mut facts = r.discover(&id, p, &src)?;
        if facts.lines().any(|line| line.starts_with("slice_parameter\t")) {
            crate::slice_params::apply(&src, &id, p, &r, &facts)?;
            facts = r.discover(&id, p, &src)?;
        }
        let dispatch = super::super::apply(root, &src, &id, p, &labels, &r, &facts)
            .with_context(|| format!("dispatch in {id}"))?;
        if name == &key {
            let report = dispatch.context("missing dispatch translation")?.report;
            let code = fs::read_to_string(src.join("set.rs"))?;
            ensure!(code.contains("impl<T: Clone, S: Clone, A: Allocator + Clone> Clone for HashSet"));
            ensure!(
                code.contains("impl<T: Clone, S: crate::__bald_dispatch::ForwardClone + Clone, A: Allocator + Clone>")
            );
            ensure!(code.contains("self.map.__bald_clone_from(&source.map)"));
            let files = report["files"].as_array().unwrap();
            let roots = files.iter().map(|f| f["extended"]["roots"].as_array().unwrap().len()).sum::<usize>();
            assert_eq!(roots, 2);
            assert!(report["missing_test_dependencies"].as_array().unwrap().is_empty());
            println!("{}", report["limit"]);
        }
        labels.insert(name.clone(), format!("//{id}"));
    }
    assert_eq!(labels.len(), selected.len());
    super::locked::compare(root, &graph, &order, &key)
}

// Only the second field needs forwarding. The outer impl reverses the
// parameters, the generic client selects that impl through a trait path,
// and Plain deliberately has no companion implementation.
const LIB: &str = r#"
use core::cell::Cell;
pub struct Duo<A, B>(pub A, pub B);
impl<A: Clone, B: Clone> Clone for Duo<A, B> {
    fn clone(&self) -> Self { Self(self.0.clone(), self.1.clone()) }
    fn clone_from(&mut self, src: &Self) {
        self.0 = src.0.clone();
        self.1.clone_from(&src.1);
    }
}
pub struct Wrap<T, U>(pub Duo<U, T>);
impl<T: Clone, U: Clone> Clone for Wrap<T, U> {
    fn clone(&self) -> Self { Self(self.0.clone()) }
    fn clone_from(&mut self, src: &Self) { self.0.clone_from(&src.0); }
}
pub struct Count<'a>(pub &'a Cell<u32>, pub u8);
impl Clone for Count<'_> {
    fn clone(&self) -> Self {
        self.0.set(self.0.get() + 10);
        Self(self.0, self.1)
    }
    fn clone_from(&mut self, src: &Self) {
        self.0.set(self.0.get() + 1);
        self.1 = src.1;
    }
}
pub struct Plain(pub u8);
impl Clone for Plain { fn clone(&self) -> Self { Self(self.0) } }
"#;

const CLIENT: &str = r#"
use counts::{Count, Duo, Wrap, Plain};
use core::cell::Cell;
fn relay<X: Clone, Y: Clone>(a: &mut Wrap<X, Y>, b: &Wrap<X, Y>) {
    Clone::clone_from(a, b);
}
fn plain<X: Clone, Y: Clone>(a: &Wrap<X, Y>) -> Wrap<X, Y> { a.clone() }
fn main() {
    let c = Cell::new(0u32);
    let mut dst = Wrap(Duo(Plain(0), Count(&c, 0)));
    let src = Wrap(Duo(Plain(3), Count(&c, 42)));
    relay(&mut dst, &src);
    assert_eq!(c.get(), 1);
    assert_eq!((dst.0).0.0, 3);
    assert_eq!((dst.0).1.1, 42);
    let copy = plain(&Wrap(Duo(Plain(1), Plain(2))));
    assert_eq!((copy.0).1.0, 2);
    println!("{} {}", (dst.0).1.1, c.get());
}
"#;

#[test]
fn bound_follows_selected_impl_across_crates() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let p = fixture(root, LIB)?;
    let (label, _) = emit::generate(root, "counts", &p, &BTreeMap::new(), &r)?;
    let library = root.join(label.trim_start_matches("//")).join("src");
    let text = fs::read_to_string(library.join("lib.rs"))?;
    assert!(text.contains("impl<T: Clone, U: Clone> Clone for Wrap"));
    assert!(text.contains("impl<T: crate::__bald_dispatch::ForwardClone + Clone, U: Clone>"));
    assert!(text.contains("impl<A: Clone, B: crate::__bald_dispatch::ForwardClone + Clone>"));
    let src = root.join("client");
    fs::create_dir(&src)?;
    fs::write(src.join("main.rs"), CLIENT)?;
    let expected = b"42 1\n";
    let lib = run_rust(root, &p.src, &src, expected)?;
    let result = client(root, &label, "counts", &lib, &src, &r)?.unwrap();
    assert_eq!(result["concrete"].as_object().unwrap().len(), 3);
    let code = fs::read_to_string(src.join("main.rs"))?;
    assert!(code.contains("relay<X: crate::__bald_dispatch::ForwardClone + Clone, Y: Clone>"));
    assert!(code.contains("plain<X: Clone, Y: Clone>"));
    run_rust(root, &library, &src, expected)?;
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn selected_impl_runs_under_rattle() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let p = fixture(tmp.path(), LIB)?;
    let (label, _) = emit::generate(&root, "counts", &p, &BTreeMap::new(), &r)?;
    let driver = tmp.path().join("client.rs");
    fs::write(&driver, CLIENT)?;
    crate::compare::run_units(&root, &[("counts".into(), &p, &label)], &driver, Default::default(), tmp.path(), &r)
}

#[test]
fn reject_narrowing_an_original_trait_impl() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let tmp = tempfile::tempdir()?;
    let src = format!(
        "{LIB}
        pub trait Change {{ fn assign(&mut self, src: &Self); }}
        impl<P: Clone, Q: Clone> Change for Wrap<P, Q> {{
            fn assign(&mut self, src: &Self) {{ self.clone_from(src); }}
        }}
    "
    );
    let p = fixture(tmp.path(), &src)?;
    let error = emit::generate(tmp.path(), "counts", &p, &BTreeMap::new(), &r).unwrap_err();
    ensure!(format!("{error:#}").contains("would narrow"), "unexpected failure: {error:#}");
    Ok(())
}
