use super::*;
use crate::{emit, graph::Graph};

const INPUT: &str = r#"
#![deny(warnings)]
#![forbid(unsafe_code)]
#[derive(Debug)]
pub(crate) struct Out<V: AsMut<Vec<u16>>>(V);

impl<V: AsMut<Vec<u16>>> Out<V> {
    fn append(&mut self, x:u16) { self.0.as_mut().push(x); }
}
fn start(mut into: impl AsMut<Vec<u16>>, x:u16) {
    into.as_mut().push(x);
}
fn forward<V>(mut into:V, x:u16) where V: AsMut<Vec<u16>> {
    start(&mut into,x);
}
pub fn collect(x:u16) -> Vec<u16> {
    let mut out=Out(Vec::<u16>::with_capacity(8));
    out.append(x);
    forward(&mut out.0, x);
    let mut borrow=Out(&mut out.0);
    borrow.append(x);
    out.0
}
#[test] fn borrowed() { assert_eq!(collect(12),[12,12,12]); }
"#;

fn package(dir: &Path) -> Result<Package> {
    let src = dir.join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), INPUT)?;
    Ok(Package {
        src,
        edition: "2024".into(),
        profile: json!({"debug_assertions":false,"overflow_checks":false}),
        ..Default::default()
    })
}

#[test]
fn owned_and_reborrowed_vectors_keep_their_calls() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = package(tmp.path())?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let generate = |input: &str| {
        fs::write(p.src.join("lib.rs"), input)?;
        emit::generate(tmp.path(), "sink", &p, &BTreeMap::new(), &r)
    };
    let (label, changes) = generate(INPUT)?;
    let edit = changes.iter().find(|e| e["rule"] == "private mutable vector bounds").context("no vector rule")?;
    assert_eq!(edit["sites"].as_array().unwrap().len(), 4);
    for phase in ["library", "test"] {
        assert_eq!(edit[phase]["conversions"], 2);
        assert!(edit[phase]["concrete"].as_u64().unwrap() >= 3);
    }
    let code = fs::read_to_string(tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert_eq!(code.matches(QUALIFIED).count(), 4);
    assert!(code.contains("self.0.as_mut().push(x)"));
    assert!(code.ends_with(HELPER));
    for other in [
        "pub fn api<T: AsMut<Vec<u16>>>(mut x:T){x.as_mut().clear()}",
        "pub struct Public<T: AsMut<Vec<u16>>>(pub T);",
        "fn input<T:AsMut<[u16]>>(mut x:T){x.as_mut().reverse()} pub fn f(v:&mut[u16]){input(v)}",
        "pub trait AsMut<T>{fn as_mut(&mut self)->&mut T;} pub struct X<T:AsMut<Vec<u16>>>(pub T);",
        "pub struct Vec<T>(pub T); pub fn f<T:AsMut<Vec<u16>>>(mut x:T){x.as_mut().0+=1;}",
    ] {
        let (label, edits) = generate(other)?;
        assert!(edits.iter().all(|e| e["rule"] != "private mutable vector bounds"));
        let path = tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs");
        assert_eq!(fs::read_to_string(path)?, other);
    }
    let custom = r#"
        struct Holder(Vec<u16>);
        impl AsMut<Vec<u16>> for Holder {
            fn as_mut(&mut self) -> &mut Vec<u16> { self.0.push(7); &mut self.0 }
        }
    "#;
    // A crate can use the ordinary trait in a public API and the
    // private conversion in a closure nested inside an impl.
    let public = "pub fn api<T: AsMut<Vec<u16>>>(mut x:T){x.as_mut().clear()}";
    let mixed = INPUT.replace("self.0.as_mut().push(x);", "(|| self.0.as_mut().push(x))();");
    let concrete = "pub fn through_impl(v:&mut Vec<u16>){start(v,42)}";
    let (label, edits) = generate(&format!("{mixed}\n{public}\n{concrete}"))?;
    let code = fs::read_to_string(tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(code.contains(public));
    let rule = edits.iter().find(|e| e["rule"] == "private mutable vector bounds").unwrap();
    assert_eq!(rule["library"]["conversions"], 2);
    assert_eq!(rule["library"]["concrete"].as_u64(), edit["library"]["concrete"].as_u64().map(|n| n + 1));
    let independent = format!(
        "{custom}
        fn edit<V: AsMut<Vec<u16>>>(mut v: V) {{ v.as_mut().clear(); }}
        pub fn run() {{ edit(Holder(Vec::new())); }}"
    );
    let (label, edits) = generate(&independent)?;
    assert!(edits.iter().all(|e| e["rule"] != "private mutable vector bounds"));
    assert_eq!(fs::read_to_string(tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?, independent);
    let tracked = format!(
        "{INPUT}
        #[track_caller] fn mark(){{}}
        fn here<T:AsMut<Vec<u16>>>(mut v:T){{mark(); v.as_mut().clear()}}
        pub fn check(){{here(Vec::<u16>::new())}}"
    );
    let error = generate(&tracked).unwrap_err();
    assert!(format!("{error:#}").contains("track_caller"), "{error:#}");
    for extra in
        ["pub fn custom() { start(Holder(Vec::new()), 5); }", "#[test] fn custom() { start(Holder(Vec::new()), 5); }"]
    {
        let text = format!("{INPUT}\n{custom}\n{extra}");
        let error = generate(&text.replace("#![deny(warnings)]", "")).unwrap_err();
        let msg = format!("{error:#}");
        assert!(msg.contains("Holder") && msg.contains("AsMut"), "{msg}");
    }
    let cfg = format!("{INPUT}\n#[cfg(test)] fn test_only<T:AsMut<Vec<u16>>>(mut x:T){{x.as_mut().clear()}}");
    let error = generate(&cfg).unwrap_err();
    assert!(format!("{error:#}").contains("differ under cfg(test)"), "{error:#}");
    let macro_bound = format!(
        "{INPUT}\nmacro_rules! define {{()=>{{fn another<T:AsMut<Vec<u16>>>(mut x:T){{x.as_mut().clear()}}}}}} define!();"
    );
    let error = generate(&macro_bound).unwrap_err();
    assert!(format!("{error:#}").contains("indirect vector bound"), "{error:#}");
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn vector_storage_is_visible_through_reborrows() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = package(tmp.path())?;
    let graph = Graph::new();
    let resolver = Resolver::new(&graph)?;
    let (root, _) = crate::staging::workspace()?;
    let (label, changes) = emit::generate(&root, "sink", &p, &BTreeMap::new(), &resolver)?;
    assert!(changes.iter().any(|e| e["rule"] == "private mutable vector bounds"));
    let client = tmp.path().join("client.rs");
    fs::write(
        &client,
        r#"fn main() {
        for x in [0u16,1,13,1024,65535] {
            let output=sink::collect(x);
            assert_eq!(output.as_slice(),&[x,x,x]);
            println!("{} {}",output.len(),output[0]);
        }
    }"#,
    )?;
    crate::compare::run_units(&root, &[("sink".into(), &p, &label)], &client, Default::default(), tmp.path(), &resolver)
}
