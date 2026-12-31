use super::*;
use crate::{emit, graph::Graph};
use std::fs;

const INPUT: &str = r#"
#[repr(transparent)]
struct Record([u16]);

impl Record {
    const fn new(words: &[u16]) -> &Self {
        unsafe { core::mem::transmute(words) }
    }

    fn len(&self) -> usize { self.0.len() }
    fn words(&self) -> &[u16] { &self.0 }
}

fn read<'a>(value: &'a Record) -> &'a [u16] { value.words() }

macro_rules! readers {
    ($arg:ty) => {
        fn count(x:$arg) -> usize { x.len() }
        fn extra(x:$arg) -> usize { x.len() }
    };
}
readers!(&Record);

pub fn observe(input: &[u16]) -> (&[u16], usize) {
    let r = Record::new(input);
    (read(r), count(r).wrapping_add(extra(r)))
}
"#;

fn package(root: &Path) -> Result<Package> {
    let src = root.join("src");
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
fn shared_reference_fragments_and_both_compiler_configurations() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = package(tmp.path())?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let generate = |text: &str| {
        fs::write(p.src.join("lib.rs"), text)?;
        emit::generate(tmp.path(), "records", &p, &BTreeMap::new(), &r)
    };
    let (label, changes) = generate(INPUT)?;
    let edit = changes.iter().find(|v| v["rule"] == "shared slice wrapper").context("missing wrapper")?;
    assert_eq!(edit["slice"], "[u16]");
    assert_eq!(edit["size"], 16);
    assert_eq!(edit["align"], 8);
    for name in ["library", "test"] {
        assert_eq!(edit[name]["constructors"], 1);
        assert!(edit[name]["observations"].as_u64().unwrap() > 5);
    }
    assert!(edit["sites"].as_array().unwrap().iter().any(|v| v["type_occurrences"] == 2));
    let code = fs::read_to_string(tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(code.contains("readers!(Record<'_>)"));
    assert!(code.contains("value: Record<'a>"));
    assert!(code.contains("fn words(self) -> &'__rt_view [u16]"));
    assert!(!code.contains("transmute"));
    assert!(!code.contains("to_vec"));
    for (extra, reason) in [
        ("fn same(v:&Record)->bool{core::ptr::eq(v,v)}", "generic observation"),
        ("fn cast(v:&Record)->*const Record{v as *const Record}", "wrapper"),
        ("fn addr(x:&Record)->usize{core::mem::size_of_val(x)}", "generic observation"),
        ("fn identity(v:&Record)->&'static str{core::any::type_name_of_val(v)}", "generic observation"),
        ("fn edit(v:&mut Record){v.0[0]=0}", "shared reference"),
        ("#[cfg(test)] fn more(v:&Record)->usize{v.len()}", "differ under cfg(test)"),
        ("impl Record {fn more(&self)->usize{self.len()}}", "one inherent"),
        ("extern \"C\" fn ffi(x:&Record)->usize{x.len()}", "closed Rust ABI"),
    ] {
        let err = generate(&format!("{INPUT}\n{extra}")).unwrap_err();
        ensure!(format!("{err:#}").contains(reason), "{extra}: {err:#}");
    }
    // A macro can also change a constant independently of type checking.
    let changed = INPUT.replace(
        "($arg:ty) => {",
        r#"
        (&$t:ty) => {
            fn count(x:&$t)->usize { x.len() }
            fn extra(x:&$t)->usize { x.len() + 1 }
        };
        ($arg:ty) => {"#,
    );
    let err = generate(&changed).unwrap_err();
    ensure!(format!("{err:#}").contains("expansion") || format!("{err:#}").contains("expanded"), "{err:#}");
    let outside = format!("{INPUT}\nfn escape(input:&[u16])->&Record{{unsafe{{core::mem::transmute(input)}}}}");
    let err = generate(&outside).unwrap_err();
    ensure!(format!("{err:#}").contains("expected a single transmute in an unsafe block"), "{err:#}");
    let tracked = format!(
        "{INPUT}
        #[track_caller] fn mark(){{}}
        fn check(v:&Record){{mark();let _=v.len();}}"
    );
    let err = generate(&tracked).unwrap_err();
    ensure!(format!("{err:#}").contains("track_caller"), "{err:#}");
    let (_, unchanged) = generate(&INPUT.replace("struct Record", "pub struct Record"))?;
    assert!(!unchanged.iter().any(|v| v["rule"] == "shared slice wrapper"));
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn translated_view_borrows_the_original_storage() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = package(tmp.path())?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let (root, _) = crate::staging::workspace()?;
    let (label, changes) = emit::generate(&root, "records", &p, &BTreeMap::new(), &r)?;
    ensure!(changes.iter().any(|v| v["rule"] == "shared slice wrapper"), "missing wrapper");
    let client = tmp.path().join("client.rs");
    fs::write(
        &client,
        r#"fn main() {
        let a=[0u16,17,99,65535,23];
        for i in 0..6 {
            let x=&a[i..];
            let (same,count)=records::observe(x);
            assert_eq!(x,same);
            assert_eq!(x.as_ptr(),same.as_ptr());
            assert_eq!(count,x.len()*2);
            println!("{count}");
        }
    }"#,
    )?;
    crate::compare::run_units(&root, &[("records".into(), &p, &label)], &client, Default::default(), tmp.path(), &r)
}
