use super::*;
use crate::{emit, graph::Graph};

const LIB: &str = r#"
pub unsafe trait Storage {
    fn len(&self) -> usize;
    fn drive<F>(&mut self,op:F)->usize where F: FnOnce(usize)->usize {
        op(available(self))
    }
}
unsafe impl Storage for [u8] {
    fn len(&self)->usize{19}
}
unsafe impl Storage for u8 {
    fn len(&self)->usize{37}
}
#[inline]
fn available(buf:&mut (impl Storage + ?Sized))->usize{ buf.len() }
pub struct Engine<'a>(pub &'a usize);
impl<'a> Engine<'a> {
    #[inline]
    pub fn combine<C: Storage + ?Sized>(&mut self, dst:&mut C, other:usize) -> usize {
        dst.drive(|v| v ^ *self.0 ^ other)
    }
}
pub fn inspect(first:&mut [u8],second:&mut [u8],value:usize)->usize{
    let mut e=Engine(&value);
    let a=e.combine(first,3);
    let b=e.combine(second,4);
    a.wrapping_add(b)
}
pub fn sized(d:&mut u8)->usize {Engine(&1).combine(d,2)}
"#;
const CLIENT: &str = r#"
fn main(){
    let mut a=[9u8;7];
    let mut b=[11u8;4];
    assert_eq!(sample::inspect(&mut a,&mut b,2), (19 ^ 2 ^ 3)+(19 ^ 2 ^ 4));
    assert_eq!(sample::sized(&mut a[0]),37 ^ 1 ^ 2);
    assert_eq!(sample::Engine(&6).combine(&mut b[1],7),37 ^ 6 ^ 7);
    println!("checked");
}
"#;

fn graph(root: &Path, body: &str) -> Result<Graph> {
    let src = root.join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), body)?;
    Ok(Graph::from([("sample".into(), Package { src, edition: "2024".into(), ..Default::default() })]))
}

fn run(root: &Path, strict: bool) -> Result<()> {
    let temp = tempfile::tempdir()?;
    let project = graph(temp.path(), LIB)?;
    let resolver = Resolver::new(&project)?;
    let p = &project["sample"];
    let (label, report) = emit::generate(root, "sample", p, &BTreeMap::new(), &resolver)?;
    let src = root.join(label.trim_start_matches("//")).join("src");
    let body = fs::read_to_string(src.join("lib.rs"))?;
    let compact = body.split_whitespace().collect::<String>();
    assert!(compact.contains("<[u8]asStorage>::len(buf)"));
    assert_eq!(compact.matches("unsafeimpl").count(), 2);
    assert!(body.contains("pub fn combine<C: Storage + ?Sized>"));
    assert!(body.contains("Engine(&1).combine(d,2)"));
    let edit = report.iter().find(|x| x["rule"] == "concrete mutable slice calls").context("missing instance")?;
    assert_eq!(edit["calls"], 3);
    let copies = edit["copies"].as_array().unwrap();
    assert_eq!(copies.len(), 2);
    if strict {
        let driver = temp.path().join("main.rs");
        fs::write(&driver, CLIENT)?;
        crate::compare::run_units(
            root,
            &[("sample".into(), p, &label)],
            &driver,
            Default::default(),
            temp.path(),
            &resolver,
        )?;
    } else {
        let spec = copies
            .iter()
            .map(|row| {
                format!(
                    "{},{},{},{}",
                    row["generated"].as_str().unwrap(),
                    row["source"].as_str().unwrap(),
                    row["input"],
                    row["element"].as_str().unwrap()
                )
            })
            .collect::<Vec<_>>()
            .join("|");
        let name = |which: &str| copies.iter().find(|e| e["source"] == which).unwrap()["generated"].as_str().unwrap();
        let available = name("available");
        let combine = name("combine");
        let owners = &format!("::{{impl#0}}::drive,{available}|::inspect,{combine},{combine}");
        let original = resolver.slice_calls("sample", p, &src, false, &spec, owners)?;
        let check = temp.path().join("mutations");
        fs::create_dir(&check)?;
        let partial = body.replacen(&format!("e.{combine}"), "e.combine", 1);
        assert_ne!(partial, body);
        fs::write(check.join("lib.rs"), partial)?;
        resolver.check_lints("sample", p, &check, false)?;
        assert!(resolver.slice_calls("sample", p, &check, false, &spec, owners).is_err());
        let altered = body.replace("self . 0 ^ other", "self . 0 ^ 23usize");
        assert_ne!(altered, body);
        fs::write(check.join("lib.rs"), altered)?;
        resolver.check_lints("sample", p, &check, false)?;
        assert!(resolver.slice_calls("sample", p, &check, false, &spec, owners).is_err());
        let mut wrong = body.clone();
        let start = wrong.find("< [u8] as Storage >").context("missing qualified method")?;
        let end = wrong[start..].find("(buf)").unwrap() + start + 5;
        wrong.replace_range(start..end, "buf.len()");
        fs::write(check.join("lib.rs"), wrong)?;
        resolver.check_lints("sample", p, &check, false)?;
        assert!(resolver.slice_calls("sample", p, &check, false, &spec, owners).is_err());
        fs::write(check.join("lib.rs"), body.replace("(second,4)", "(second,9)"))?;
        assert_ne!(resolver.slice_calls("sample", p, &check, false, &spec, owners)?, original);
    }
    Ok(())
}

#[test]
fn changed_dispatch_closure_captures_and_arguments_are_detected() -> Result<()> {
    run(tempfile::tempdir()?.path(), false)
}

#[test]
fn skipped_calls_are_accounted_for_separately() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let body = format!(
        r#"{LIB}
fn tiny<T: Storage + ?Sized>(d: &mut T) -> usize {{ d.len() }}
pub fn small(d: &mut [u8]) -> usize {{ tiny(d) }}
#[cfg(test)] pub fn extra(d: &mut [u8]) -> usize {{ available(d) }}
#[cfg(test)] mod more;"#
    );
    let g = graph(temp.path(), &body)?;
    let p = &g["sample"];
    fs::write(p.src.join("more.rs"), "use super::available; pub fn cross(d: &mut [u8]) -> usize { available(d) }")?;
    let r = Resolver::new(&g)?;
    let (label, changes) = emit::generate(temp.path(), "sample", p, &BTreeMap::new(), &r)?;
    let report = changes.iter().find(|x| x["rule"] == "concrete mutable slice calls").unwrap();
    assert_eq!(report["calls"], 3);
    assert_eq!(
        report["unmodified"],
        json!({"same_file_library":1,"same_file_test_only":1,"cross_file_library":0,"cross_file_test":1})
    );
    let tree = temp.path().join(label.trim_start_matches("//")).join("src");
    let code = fs::read_to_string(tree.join("lib.rs"))?;
    assert!(code.contains("{ tiny(d) }") && code.contains("{ available(d) }"));
    assert_eq!(fs::read(tree.join("more.rs"))?, fs::read(p.src.join("more.rs"))?);
    Ok(())
}

#[test]
#[ignore = "requires installed Rattle and Bazel"]
fn strict_slice_instances() -> Result<()> {
    run(&crate::staging::workspace()?.0, true)
}

#[test]
fn collisions_and_changed_test_types_are_rejected() -> Result<()> {
    for (body, reason) in [
        (format!("{LIB}\nfn __sc0(){{}}"), "name collision"),
        (LIB.replace("pub fn inspect", "#[cfg(not(test))] pub fn inspect"), "changed under cfg(test)"),
    ] {
        let temp = tempfile::tempdir()?;
        let g = graph(temp.path(), &body)?;
        let r = Resolver::new(&g)?;
        let err = emit::generate(temp.path(), "sample", &g["sample"], &BTreeMap::new(), &r).unwrap_err();
        ensure!(format!("{err:#}").contains(reason), "{err:#}");
    }
    Ok(())
}

const CALLBACK: &str = r#"
#[inline(always)]
pub fn detail(input:&[u8], index:usize, callback:&(impl Fn(&str)->usize + ?Sized)) -> usize {
    if index.checked_add(1).is_none_or(|i|i>input.len()) { return callback("outside"); }
    if input[index]==2 {return callback("pair");}
    5
}
pub fn use_it(input:&[u8], index:usize, err:&dyn Fn(&str)->usize)->usize {
    detail(input,index,err)
}
pub fn twice(input:&[u8], first:&dyn Fn(&str)->usize, second:&dyn Fn(&str)->usize)->usize {
    detail(input,0,first) * 10 + detail(input,1,second)
}
pub fn named(input:&[u8])->usize { detail(input,0,&|s|s.len()+13) }
"#;

fn check_callbacks(root: &Path, strict: bool) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph(tmp.path(), CALLBACK)?;
    let p = &g["sample"];
    let r = Resolver::new(&g)?;
    let (label, report) = emit::generate(root, "sample", p, &BTreeMap::new(), &r)?;
    let record =
        report.iter().find(|v| v["rule"] == "concrete shared callback calls").context("no dynamic instance")?;
    assert_eq!(record["calls"], 3);
    assert_eq!(record["copies"].as_array().unwrap().len(), 1);
    assert_eq!(record["copies"][0]["argument"], "dyn Fn");
    let dir = root.join(label.trim_start_matches("//")).join("src");
    let body = fs::read_to_string(dir.join("lib.rs"))?;
    assert!(body.contains("detail(input,0,&|s|s.len()+13)"));
    assert!(body.contains("pub fn detail("));
    assert_eq!(body.matches("fn __sc0").count(), 1);
    let compact = body.split_whitespace().collect::<String>();
    assert!(compact.contains("callback:&dynFn(&str)->usize"));
    if strict {
        let client = tmp.path().join("main.rs");
        fs::write(
            &client,
            r#"
fn main(){
    let first = |s:&str|s.len();
    let second=|s:&str|s.len()+1;
    assert_eq!(sample::use_it(&[],0,&first),7);
    assert_eq!(sample::use_it(&[0],0,&first),5);
    assert_eq!(sample::twice(&[2],&first,&second),48);
    assert_eq!(sample::twice(&[0,2],&second,&first),54);
    assert_eq!(sample::named(&[2]),17);
    assert_eq!(sample::detail(&[2],0,&second),5);
    println!("borrowed callbacks");
}
"#,
        )?;
        crate::compare::run_units(root, &[("sample".into(), p, &label)], &client, Default::default(), tmp.path(), &r)?;
    } else {
        let check = tmp.path().join("verify");
        fs::create_dir(&check)?;
        let file = check.join("lib.rs");
        let spec = "__sc0,detail,2,dyn Fn";
        let owners = "::use_it,__sc0|::twice,__sc0,__sc0";
        let original = r.slice_calls("sample", p, &p.src, false, "", owners)?;
        fs::write(&file, &body)?;
        assert_eq!(r.slice_calls("sample", p, &check, false, spec, owners)?, original);
        assert!(r.slice_calls("sample", p, &check, false, spec, "::use_it,__sc0|::twice,__sc0").is_err());
        for bad in
            [body.replace("(input,0,first)", "(input,0,second)"), body.replace("(input,1,second)", "(input,0,second)")]
        {
            assert_ne!(bad, body);
            fs::write(&file, bad)?;
            r.check_lints("sample", p, &check, false)?;
            assert_ne!(r.slice_calls("sample", p, &check, false, spec, owners)?, original);
        }
        let altered = body.replace("callback (\"pair\")", "callback (\"other\")");
        assert_ne!(altered, body);
        fs::write(&file, altered)?;
        r.check_lints("sample", p, &check, false)?;
        assert!(r.slice_calls("sample", p, &check, false, spec, owners).is_err());
    }
    Ok(())
}

#[test]
fn callback_copy_keeps_each_dynamic_argument() -> Result<()> {
    check_callbacks(tempfile::tempdir()?.path(), false)
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn run_direct_and_sized_callbacks() -> Result<()> {
    check_callbacks(&crate::staging::workspace()?.0, true)
}

#[test]
fn skip_auto_traits_mutable_and_indirect_callbacks() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let text = r#"
fn visit(cb:&(impl Fn()->usize+?Sized))->usize{cb()}
fn alter(cb:&mut (impl FnMut()->usize+?Sized))->usize{cb()}
pub fn sync(cb:&(dyn Fn()->usize+Sync))->usize{visit(cb)}
pub fn change(cb:&mut dyn FnMut()->usize)->usize{alter(cb)}
pub struct Holder<'a>(pub &'a dyn Fn()->usize);
pub fn get(h:Holder<'_>)->usize{visit(h.0)}
"#;
    let g = graph(tmp.path(), text)?;
    let p = &g["sample"];
    let rows = Resolver::new(&g)?.discover("sample", p, &p.src)?;
    assert!(plan(&p.src, &rows)?.local.is_empty());
    assert!(Input::parse("dyn Hidden").is_err());
    Ok(())
}
