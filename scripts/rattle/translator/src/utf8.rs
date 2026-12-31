//! Fold a checked UTF-8 conversion in a string constant. Rattle's decoder
//! is not const. Keep the producer and verify the literal against its entire
//! output at compile time, including when compiling the generated Rattle.
use crate::{graph::Package, resolve::Resolver};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs, ops::Range, path::Path};
use syn::{Expr, ItemConst, Pat, Type, spanned::Spanned};

struct Site {
    name: String,
    position: String,
    call: String,
    data: String,
    table: Range<usize>,
    range: Range<usize>,
}

fn arm<'a>(a: &'a syn::Arm, variant: &str) -> Option<(&'a Pat, &'a Expr)> {
    let Pat::TupleStruct(p) = &a.pat else { return None };
    if !a.attrs.is_empty()
        || a.guard.is_some()
        || p.qself.is_some()
        || !p.attrs.is_empty()
        || !p.path.is_ident(variant)
        || p.elems.len() != 1
    {
        return None;
    }
    Some((p.elems.first()?, &a.body))
}

fn site(c: &ItemConst, path: &Path) -> Option<Site> {
    let Type::Reference(r) = c.ty.as_ref() else { return None };
    if r.mutability.is_some()
        || !matches!(r.elem.as_ref(), Type::Path(p) if p.qself.is_none() && p.path.is_ident("str"))
    {
        return None;
    }
    let Expr::Match(m) = c.expr.as_ref() else { return None };
    let Expr::Call(f) = m.expr.as_ref() else { return None };
    let Expr::Path(callee) = f.func.as_ref() else { return None };
    let Expr::Reference(borrow) = f.args.first()? else { return None };
    let Expr::Path(table) = borrow.expr.as_ref() else { return None };
    let [ok, err] = m.arms.as_slice() else { return None };
    let (Pat::Ident(binding), Expr::Path(v)) = arm(ok, "Ok")? else { return None };
    let (Pat::Wild(wild), Expr::Macro(fail)) = arm(err, "Err")? else { return None };
    if !m.attrs.is_empty()
        || !f.attrs.is_empty()
        || !callee.attrs.is_empty()
        || callee.qself.is_some()
        || callee.path.segments.last()?.ident != "from_utf8"
        || f.args.len() != 1
        || !borrow.attrs.is_empty()
        || borrow.mutability.is_some()
        || !table.attrs.is_empty()
        || table.qself.is_some()
        || !table.path.segments.iter().all(|s| s.arguments.is_none())
        || !binding.attrs.is_empty()
        || binding.by_ref.is_some()
        || binding.subpat.is_some()
        || v.qself.is_some()
        || !v.attrs.is_empty()
        || !v.path.is_ident(&binding.ident)
        || !wild.attrs.is_empty()
        || !fail.attrs.is_empty()
        || !fail.mac.path.is_ident("panic")
        || fail.mac.parse_body::<syn::LitStr>().is_err()
    {
        return None;
    }
    let pos = |s: proc_macro2::Span| format!("{}:{}", path.display(), s.byte_range().start);
    Some(Site {
        name: c.ident.to_string(),
        position: pos(c.ident.span()),
        call: pos(callee.span()),
        data: pos(table.span()),
        table: table.span().byte_range(),
        range: m.span().byte_range(),
    })
}

#[derive(Default)]
struct Facts {
    declarations: BTreeMap<String, Vec<String>>,
    decoders: BTreeMap<String, (String, String)>,
    strings: BTreeMap<String, String>,
}

impl Facts {
    fn parse(output: String) -> Result<Self> {
        let mut facts = Self::default();
        ensure!(output.lines().next_back() == Some("strings-complete"), "incomplete constant inventory");
        for line in output.lines() {
            match line.split('\t').collect::<Vec<_>>().as_slice() {
                ["constant", id, position] => {
                    facts.declarations.entry((*position).into()).or_default().push((*id).into())
                }
                ["decode", id, call, data] => ensure!(
                    facts.decoders.insert((*id).into(), ((*call).into(), (*data).into())).is_none(),
                    "duplicate decoder identity"
                ),
                ["string", id, text] => {
                    ensure!(facts.strings.insert((*id).into(), (*text).into()).is_none(), "duplicate string identity")
                }
                ["strings-complete"] => (),
                _ => anyhow::bail!("unexpected constant inventory entry"),
            }
        }
        Ok(facts)
    }

    fn lookup(&self, site: &Site) -> Result<Option<(&str, &str)>> {
        let Some(ids) = self.declarations.get(&site.position) else { return Ok(None) };
        ensure!(ids.len() == 1, "{}: ambiguous string constant", site.name);
        let id = &ids[0];
        let Some((call, data)) = self.decoders.get(id) else { return Ok(None) };
        ensure!(call == &site.call && data == &site.data, "{}: unexpected decoder span", site.name);
        let text = self.strings.get(id).with_context(|| format!("{}: cannot evaluate UTF-8 constant", site.name))?;
        Ok(Some((id, text)))
    }
}

fn checked_literal(table: &str, text: &str) -> String {
    format!(
        r#"{{
    let __bald_source: &[u8] = &{table};
    let __bald_text = {text};
    let __bald_bytes = __bald_text.as_bytes();
    ::core::assert!(__bald_source.len() == __bald_bytes.len());
    let mut __bald_i = 0;
    while __bald_i < __bald_bytes.len() {{
        ::core::assert!(__bald_source[__bald_i] == __bald_bytes[__bald_i]);
        __bald_i += 1;
    }}
    __bald_text
}}"#
    )
}

pub fn apply(src: &Path, id: &str, p: &Package, resolver: &Resolver<'_>) -> Result<Vec<Value>> {
    let mut paths = vec![];
    crate::specialize::files(src, &mut paths)?;
    paths.sort();
    let mut files = vec![];
    for path in paths {
        let source = fs::read_to_string(&path)?;
        if !source.contains("from_utf8") || !source.contains("const") {
            continue;
        }
        let Ok(tree) = syn::parse_file(&source) else { continue };
        let sites: Vec<_> = tree
            .items
            .iter()
            .filter_map(|item| match item {
                syn::Item::Const(c) => site(c, &path),
                _ => None,
            })
            .collect();
        if !sites.is_empty() {
            files.push((path, source, sites))
        }
    }
    if files.is_empty() {
        return Ok(vec![]);
    }
    let facts = |test, selected: &[String]| Facts::parse(resolver.strings(id, p, src, test, selected)?);
    let normal = facts(false, &[])?;
    let tests = facts(true, &[])?;
    let mut expected = [BTreeMap::new(), BTreeMap::new()];
    let mut changes = vec![];
    for (path, mut source, sites) in files {
        let file = path.strip_prefix(src)?;
        let mut edits = vec![];
        for site in sites {
            let pair = (normal.lookup(&site)?, tests.lookup(&site)?);
            let ((a, text), (b, other)) = match pair {
                (None, None) => continue,
                (Some(a), Some(b)) => (a, b),
                _ => anyhow::bail!("{}: decoder resolution differs in test mode", site.name),
            };
            ensure!(text == other, "{}: UTF-8 bytes differ in test mode", site.name);
            for (map, key) in expected.iter_mut().zip([a, b]) {
                ensure!(map.insert(key.to_owned(), text.to_owned()).is_none(), "duplicate constant site");
            }
            let bytes = syn::parse_str::<syn::LitStr>(text)?.value();
            let table = source.get(site.table).context("invalid table span")?;
            changes.push(json!({"kind":"const-utf8","file":file,"name":site.name,"table":table,
                "bytes":bytes.len(),"sha256":crate::reports::digest_bytes(bytes.as_bytes())}));
            edits.push((site.range, checked_literal(table, text)));
        }
        if !edits.is_empty() {
            for (range, value) in edits.into_iter().rev() {
                source.replace_range(range, &value);
            }
            fs::write(path, source)?;
        }
    }
    if !changes.is_empty() {
        for (test, map) in [false, true].into_iter().zip(expected) {
            let ids = map.keys().cloned().collect::<Vec<_>>();
            ensure!(facts(test, &ids)?.strings == map, "checked UTF-8 constant changed after translation");
        }
    }
    Ok(changes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::Graph;
    use std::process::Command;

    const FIXTURE: &str = r#"
// Multibyte span before both sites — ε
const fn bytes() -> [u8;9] {
    let mut b = [0;9];
    b[0]=0xc3; b[1]=0xa9; b[2]=b'"'; b[3]=b'\\'; b[4]=b'\n';
    b[6]=b'x'; b[7]=b'\t'; b[8]=b'!';
    b
}
const DATA: [u8;9] = bytes();
pub const TEXT:&str = match core::str::from_utf8(&DATA) {
    Ok(t)=>t, Err(_)=>panic!("invalid text"),
};
const EMPTY:[u8;0] = [];
pub const OTHER:&str = match std::str::from_utf8(&crate::EMPTY) {
    Ok(empty)=>empty, Err(_)=>panic!("empty"),
};
pub fn text()-> &'static str { TEXT }
"#;

    fn translate(original: &str, resolver: &Resolver<'_>) -> Result<(String, Vec<Value>)> {
        let tmp = tempfile::tempdir()?;
        fs::write(tmp.path().join("lib.rs"), original)?;
        let p = Package { src: tmp.path().into(), edition: "2024".into(), ..Default::default() };
        let edits = apply(&p.src, "sample", &p, resolver)?;
        Ok((fs::read_to_string(p.src.join("lib.rs"))?, edits))
    }

    #[test]
    fn utf8_requires_the_resolved_const_pattern() -> Result<()> {
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let (generated, edits) = translate(FIXTURE, &resolver)?;
        assert_eq!(edits.len(), 2);
        assert_eq!(edits[0]["table"], "DATA");
        assert_eq!(edits[0]["bytes"], 9);
        assert_eq!(edits[1]["table"], "crate::EMPTY");
        assert_eq!(edits[1]["bytes"], 0);
        assert_eq!(edits[1]["sha256"], "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
        assert!(!generated.contains("from_utf8") && !generated.contains("unsafe"));
        assert_eq!(translate(&generated, &resolver)?, (generated.clone(), vec![]));
        let tmp = tempfile::tempdir()?;
        let path = tmp.path().join("sample.rs");
        for broken in [generated.replace("b'x'", "b'y'"), generated.replace("é", "")] {
            assert_ne!(broken, generated);
            fs::write(&path, broken)?;
            let out = Command::new("rustc")
                .args(["--edition=2024", "--crate-type=lib", "--emit=metadata"])
                .arg(&path)
                .arg("--out-dir")
                .arg(tmp.path())
                .output()?;
            assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains("E0080"));
        }

        let negative = r#"
const DATA:[u8;1]=[b'a'];
static BUFFER:[u8;1]=[b'b'];
const fn from_utf8(_: &[u8])->Result<&'static str,()> {Ok("other")}
const FAKE:&str=match from_utf8(&DATA){Ok(t)=>t,Err(_)=>panic!("error")};
const STORAGE:&str=match core::str::from_utf8(&BUFFER){Ok(t)=>t,Err(_)=>panic!("error")};
const FALLBACK:&str=match core::str::from_utf8(&DATA){Ok(t)=>t,Err(_)=>""};
const DIFFERENT:&str=match core::str::from_utf8(&DATA){Ok(_t)=>"other",Err(_)=>panic!("error")};
const UNCHECKED:&str=unsafe {core::str::from_utf8_unchecked(&DATA)};
pub fn at_runtime()->&'static str{match core::str::from_utf8(&DATA){Ok(t)=>t,Err(_)=>panic!("error")}}
"#;
        assert_eq!(translate(negative, &resolver)?, (negative.into(), vec![]));
        let different = FIXTURE.replace("b'x'", "if cfg!(test) {b'y'} else {b'x'}");
        assert!(translate(&different, &resolver).unwrap_err().to_string().contains("bytes differ in test mode"));
        let absent = FIXTURE
            .replace("pub const TEXT", "#[cfg(not(test))] pub const TEXT")
            .replace("pub fn text", "#[cfg(not(test))] pub fn text");
        assert!(translate(&absent, &resolver).unwrap_err().to_string().contains("resolution differs in test mode"));
        Ok(())
    }

    #[test]
    #[ignore = "requires the Rattle compiler and prebuilt interfaces"]
    fn utf8_rattle_rejects_stale_tables() -> Result<()> {
        let (_, tools) = crate::staging::workspace()?;
        let graph = Graph::new();
        let (generated, _) = translate(FIXTURE, &Resolver::new(&graph)?)?;
        let tmp = tempfile::tempdir()?;
        let name = "sample".to_string();
        let root = tmp.path().join("sample/src");
        fs::create_dir_all(&root)?;
        let labels = BTreeMap::from([(name.clone(), "//sample".into())]);
        let graph = BTreeMap::from([(name.clone(), Package { edition: "2024".into(), ..Default::default() })]);
        let run = |code: &str| -> Result<()> {
            fs::write(root.join("lib.rs"), code)?;
            crate::probe::run(tmp.path(), &tools, &graph, std::slice::from_ref(&name), &labels, tmp.path())
        };
        run(&generated).with_context(|| fs::read_to_string(tmp.path().join("probes.json")).unwrap_or_default())?;
        for stale in [generated.replace("b'x'", "b'y'"), generated.replace('é', "")] {
            assert!(run(&stale).is_err());
            let reason = fs::read_to_string(tmp.path().join("probes.json"))?;
            assert!(reason.contains("computing this constant panics"), "{reason}");
        }
        Ok(())
    }
}
