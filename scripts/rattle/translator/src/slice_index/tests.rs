use super::*;
use crate::{emit, graph::Graph};

const SUBJECT: &str = r#"
use core::slice::SliceIndex as Index;
pub struct View<'a>(&'a [u8]);
impl<'a> View<'a> {
    pub fn new(s:&'a [u8])->Self{Self(s)}
    #[inline]
    pub fn pick<R>(self,r:R)->Option<Self> where R:Index<[u8],Output=[u8]> {
        self.0.get(r).map(Self)
    }
    pub fn bytes(self)->&'a [u8]{self.0}
}
pub fn select<'s,T,R>(values:&'s [T],r:R)->Option<&'s [T]>
where R: std::slice::SliceIndex<[T], Output = [T]> {
    values.get(r)
}
"#;

const DRIVER: &str = r#"
use spans::{View,select};
fn main(){
    let values=[21u8,37,75,14];
    let b=&values[..];
    assert_eq!(View::new(b).pick(1..3).unwrap().bytes(), &[37,75]);
    assert_eq!(View::new(b).pick(..=1).unwrap().bytes(), &[21,37]);
    assert_eq!(View::new(b).pick(..).unwrap().bytes(), b);
    assert!(View::new(b).pick(2..2).unwrap().bytes().is_empty());
    assert!(View::new(b).pick(1..5).is_none());
    assert!(View::new(b).pick(..=usize::MAX).is_none());
    assert_eq!(select(b,2..).unwrap(), &[75,14]);
    assert_eq!(select(b,..2).unwrap(), &[21,37]);
    assert_eq!(select(b,1..=2).unwrap(), &[37,75]);
    let mut count=0usize;
    for start in 0..7 {
        for end in 0..7 {
            match select(b,start..end) {
                None => assert!(start>end || end>4),
                Some(v) => {assert!(start<=end && end<=4);assert_eq!(v,&b[start..end]);count+=1;}
            }
        }
    }
    println!("valid {}",count);
}
"#;

fn make(root: &Path, text: &str) -> Result<Graph> {
    let src = root.join("spans");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), text)?;
    Ok(Graph::from([("spans".to_owned(), Package { src, edition: "2024".into(), ..Default::default() })]))
}

fn check(root: &Path, strict: bool) -> Result<()> {
    let d = tempfile::tempdir()?;
    let graph = make(d.path(), SUBJECT)?;
    let r = Resolver::new(&graph)?;
    let p = &graph["spans"];
    let (label, notes) = emit::generate(root, "spans", p, &BTreeMap::new(), &r)?;
    let row = notes.iter().find(|row| row["rule"] == "borrowed slice index").context("no slice range bound")?;
    assert_eq!(row["files"][0]["prefixes"].as_object().unwrap().len(), 4);
    let code = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert_eq!(
        code,
        SUBJECT
            .replace("Index<[u8],Output=[u8]>", "Index<&'a [u8],Output=&'a [u8]>")
            .replace("SliceIndex<[T], Output = [T]>", "SliceIndex<&'s [T], Output = &'s [T]>")
    );
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, SUBJECT);
    if strict {
        let driver = d.path().join("main.rs");
        fs::write(&driver, DRIVER)?;
        crate::compare::run_units(root, &[("spans".into(), p, &label)], &driver, Default::default(), d.path(), &r)?;
    }
    Ok(())
}

#[test]
fn standard_subslice_bounds() -> Result<()> {
    check(tempfile::tempdir()?.path(), false)
}

#[test]
#[ignore = "requires installed Rattle and Bazel"]
fn strict_slice_ranges() -> Result<()> {
    check(&crate::staging::workspace()?.0, true)
}

#[test]
fn generic_accessors_must_not_move_observed_locations() -> Result<()> {
    // Use the accepted generic byte accessors above so the only reason
    // to refuse the lifetime insertions is the observed source location.
    let d = tempfile::tempdir()?;
    let source = format!("{SUBJECT}\n#[track_caller] pub fn observe() {{}}\n");
    let g = make(d.path(), &source)?;
    let r = Resolver::new(&g)?;
    let e = emit::generate(d.path(), "spans", &g["spans"], &BTreeMap::new(), &r).unwrap_err();
    ensure!(format!("{e:#}").contains("location-dependent source"), "{e:#}");
    assert_eq!(fs::read_to_string(g["spans"].src.join("lib.rs"))?, source);
    Ok(())
}

#[test]
fn nondelegating_index_fails_even_with_a_tracked_caller() -> Result<()> {
    // A generic Index impl has to pass slice-output validation before
    // that pass can decide which location inventory applies.
    let d = tempfile::tempdir()?;
    let g = make(
        d.path(),
        r#"
        #[track_caller] fn untouched() {}
        pub struct V<T>(Vec<T>);
        impl<T, I: std::slice::SliceIndex<[T]>> std::ops::Index<I> for V<T> {
            type Output = I::Output;
            fn index(&self, i: I) -> &Self::Output { &self.0[i] }
        }
    "#,
    )?;
    let r = Resolver::new(&g)?;
    let e = emit::generate(d.path(), "spans", &g["spans"], &BTreeMap::new(), &r).unwrap_err();
    ensure!(format!("{e:#}").contains("unsupported slice output impl spans::V::index"), "{e:#}");
    Ok(())
}

#[test]
fn wrong_lifetime_or_output_is_rejected() -> Result<()> {
    for source in [
        "pub fn read<R>(x:&[u8],r:R)->Option<&[u8]> where R:std::slice::SliceIndex<[u8],Output=[u8]>{x.get(r)}",
        "pub fn read<'a,R>(x:&'a [u8],r:R)->Option<&'a u8> where R:std::slice::SliceIndex<[u8],Output=u8>{x.get(r)}",
        "pub fn read<'a,R>(x:&'a mut [u8],r:R)->Option<&'a mut [u8]> where R:std::slice::SliceIndex<[u8],Output=[u8]>{x.get_mut(r)}",
        "pub fn read<'a,'b,R>(x:&'a [u8],y:&'b [u8],r:R)->Option<&'a [u8]> where R:std::slice::SliceIndex<[u8],Output=[u8]>{x.get(r)}",
    ] {
        let d = tempfile::tempdir()?;
        let g = make(d.path(), source)?;
        let r = Resolver::new(&g)?;
        let e = emit::generate(d.path(), "spans", &g["spans"], &BTreeMap::new(), &r).unwrap_err();
        ensure!(format!("{e:#}").contains("unsupported SliceIndex"), "{e:#}");
    }
    Ok(())
}

#[test]
fn unrelated_bound_is_unchanged() -> Result<()> {
    let text = "pub trait SliceIndex<A:?Sized>{type Output:?Sized;}
        pub fn test<'a,R>(_:&'a [u32],_:R) where R: SliceIndex<[u32],Output=[u32]>{}";
    let d = tempfile::tempdir()?;
    let g = make(d.path(), text)?;
    let r = Resolver::new(&g)?;
    let (label, notes) = emit::generate(d.path(), "spans", &g["spans"], &BTreeMap::new(), &r)?;
    assert!(!notes.iter().any(|row| row["rule"] == "borrowed slice index"));
    assert_eq!(fs::read_to_string(d.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?, text);
    Ok(())
}
