use super::*;
use crate::{emit, graph::Graph};

const INPUT: &str = r#"
#![forbid(unsafe_code)]
#![deny(warnings)]
pub struct View<'a>(&'a [u8]);
impl<'a> View<'a> {
    #[inline(always)]
    pub(crate) fn wrap<B: ?Sized + AsRef<[u8]>>(bytes: &'a B) -> View<'a> {
        View(bytes.as_ref())
    }
    pub fn as_slice(&self) -> &[u8] { self.0 }
    pub fn borrowed(&self) -> View<'_> { View::wrap(self.as_slice()) }
}
pub fn from_parts(input: &[u8]) -> View<'_> { View::wrap(input) }
"#;

fn setup(root: &Path) -> Result<Package> {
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
fn specialize_only_when_all_callers_already_select_the_same_slice() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = setup(tmp.path())?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let generate = |input: &str| {
        fs::write(p.src.join("lib.rs"), input)?;
        emit::generate(tmp.path(), "views", &p, &BTreeMap::new(), &r)
    };
    let (label, changes) = generate(INPUT)?;
    let edit = changes.iter().find(|x| x["rule"] == "private byte view").context("missing view")?;
    assert_eq!(edit["sites"][0]["calls"].as_array().unwrap().len(), 2);
    let text = fs::read_to_string(tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(text.contains("fn wrap(bytes: &'a [u8]"));
    assert_eq!(text.len(), INPUT.len());
    let at = INPUT.find(") -> View<'a>").unwrap();
    assert_eq!(text[at..], INPUT[at..]);
    let extra = "pub fn other(v:&Vec<u8>)->View<'_> { View::wrap(v) }";
    // Public views preserve the generic interface through a separate
    // reference parameter. They cannot use the private slice specialization.
    let (public, rules) = generate(&INPUT.replace("pub(crate) fn wrap", "pub fn wrap"))?;
    assert!(rules.iter().all(|e| e["rule"] != "private byte view"));
    assert!(rules.iter().any(|e| e["rule"] == "borrowed byte inputs"));
    let source = tmp.path().join(public.trim_start_matches("//")).join("src/lib.rs");
    assert!(fs::read_to_string(source)?.contains("fn wrap<B: crate::__bald_views::Bytes<'a>>(bytes: B)"));
    for input in [
        format!("{INPUT}\n{extra}"),
        INPUT.replace("View(bytes.as_ref())", "let _ = bytes.as_ref(); View(bytes.as_ref())"),
        INPUT.replace("View(bytes.as_ref())", "let _ = core::any::type_name::<B>(); View(bytes.as_ref())"),
        format!("{INPUT}\npub fn alias(v:&[u8])->View<'_> {{let f=View::wrap::<[u8]>;f(v)}}"),
    ] {
        let (label, changes) = generate(&input)?;
        assert!(changes.iter().all(|e| e["rule"] != "private byte view"));
        let source = tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs");
        assert_eq!(fs::read_to_string(source)?, input);
    }
    let err = generate(&format!("{INPUT}\n#[cfg(test)]\n{extra}")).unwrap_err();
    assert!(format!("{err:#}").contains("differ under cfg(test)"), "{err:#}");
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn private_adapter_remains_a_borrow() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = setup(tmp.path())?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let (root, _) = crate::staging::workspace()?;
    let (label, changes) = emit::generate(&root, "views", &p, &BTreeMap::new(), &r)?;
    assert!(changes.iter().any(|e| e["rule"] == "private byte view"));
    let client = tmp.path().join("client.rs");
    fs::write(
        &client,
        r#"
fn main(){
    let bytes=[1u8,2,3,4];
    for i in 0..5 {
        let data=&bytes[i..];
        let view=views::from_parts(data);
        let next=view.borrowed();
        let back=next.as_slice();
        assert_eq!(data,back);
        assert_eq!(data.as_ptr(),back.as_ptr());
        println!("{}",back.len());
    }
}"#,
    )?;
    crate::compare::run_units(&root, &[("views".into(), &p, &label)], &client, Default::default(), tmp.path(), &r)
}
