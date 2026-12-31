use super::*;
use crate::{emit, graph};

const SOURCE: &str = r#"
pub fn pick(bytes: &[u8], at: usize) -> Option<u32> {
    let digit = |offset| bytes.get(offset).and_then(|byte| (*byte as char).to_digit(16));
    let read = |j| bytes.get(j).map(|b| *b as u32);
    let present = |k| bytes.get(k).filter(|b| **b > 0);
    let typed = |idx: usize| bytes.get(idx).map(|b| *b as u32);
    let placeholder = |idx: _| bytes.get(idx).map(|b| *b as u32);
    digit(at).or(read(at)).or(typed(at)).or(placeholder(at)).or(present(at).map(|_| 1))
}
"#;

fn setup(tmp: &Path, text: &str) -> Result<Package> {
    let src = tmp.join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), text)?;
    Ok(Package { src, edition: "2024".into(), ..Default::default() })
}

#[test]
fn resolved_indices_only() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let p = setup(tmp.path(), SOURCE)?;
    let rows = r.discover("indices", &p, &p.src)?;
    let edit = apply(&p.src, "indices", &p, &r, &rows)?;
    assert_eq!(edit["sites"].as_array().unwrap().len(), 3);
    for (i, n) in [0, 3].into_iter().enumerate() {
        assert_eq!(edit["levels"][i]["mir_opt_level"], n);
        assert_eq!(edit["levels"][i]["comparisons"].as_array().unwrap().len(), 2);
    }
    let mut expected = SOURCE.to_string();
    for key in ["offset", "j", "k"] {
        expected = expected.replace(&format!("|{key}|"), &format!("|{key}: usize|"));
    }
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, expected);
    assert!(!r.discover("indices", &p, &p.src)?.contains("closure_index\tinferred"));
    Ok(())
}

#[test]
fn custom_lookup_ranges_other_locals_and_macro_indices_are_untouched() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let p = setup(
        tmp.path(),
        r#"
struct Shelf;
impl Shelf { fn get(&self,i:usize)->Option<u8> {Some(i as u8)} }
macro_rules! reader { ($b:ident)=>{ |n| $b.get(n).map(|x|*x) } }
pub fn read(bytes:&[u8], i:usize) {
    let custom=|x| Shelf.get(x).map(|b|b);
    let range=|r| bytes.get(r).map(|s:&[u8]|s.len());
    let local=|_i| bytes.get(i).map(|x|*x);
    let expanded=reader!(bytes);
    let _=(custom(i),range(0..i),local(i),expanded(i));
}
"#,
    )?;
    let rows = r.discover("indices", &p, &p.src)?;
    assert!(!rows.contains("closure_index\tinferred"));
    let p = setup(tmp.path(), &format!("#[cfg(not(test))]\n{SOURCE}"))?;
    let rows = r.discover("indices", &p, &p.src)?;
    assert!(apply(&p.src, "indices", &p, &r, &rows).unwrap_err().to_string().contains("differ under cfg(test)"));
    Ok(())
}

#[test]
#[ignore = "requires the locked Bald dependencies"]
fn package_metadata() -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let name = "bald-args-package-metadata";
    let flags = ["--release", "--lib"].map(String::from);
    let mut g = graph::load(repo, &[name.into()], false, &flags)?;
    let selected = graph::closure(&g, &[name.into()])?;
    g.retain(|k, _| selected.contains(k));
    crate::script::collect(repo, &mut g, &[name.into()], false, &flags)?;
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    let p = &g[name];
    emit::copy(&p.src, &src)?;
    let r = Resolver::new(&g)?;
    let id = graph::ident(name);
    let rows = r.discover(&id, p, &src)?;
    let edit = apply(&src, &id, p, &r, &rows)?;
    assert_eq!(edit["sites"].as_array().unwrap().len(), 2);
    assert_eq!(
        fs::read_to_string(src.join("lib.rs"))?,
        fs::read_to_string(p.src.join("lib.rs"))?
            .replace("|offset| bytes.get(offset)", "|offset: usize| bytes.get(offset)")
            .replace("|index| bytes.get(index)", "|index: usize| bytes.get(index)")
    );
    Ok(())
}
