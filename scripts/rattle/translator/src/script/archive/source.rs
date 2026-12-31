//! Bindings sometimes select a checked-in Rust file using an item include.
//! Ask rustc which attributes are active in this package. Require the
//! original expansion and module MIR before changing any extern syntax.
use super::*;
use crate::expansion::tokens;
use syn::{Item, ItemMacro, spanned::Spanned};

fn expand(
    src: &Path,
    id: &str,
    p: &Package,
    r: &Resolver<'_>,
    text: &mut String,
    calls: &[&ItemMacro],
) -> Result<Value> {
    let active = crate::resources::tables::selected_root(src, id, p, r, text, calls)?;
    let mut modes = vec![];
    for test in [false, true] {
        modes.push((
            test,
            r.reads(id, p, src, test)?,
            r.expansion(id, p, src, test, false)?,
            r.module_mir(id, p, src, test)?,
        ));
    }
    let mut edits = vec![];
    let mut inputs = vec![];
    for (call, enabled) in calls.iter().zip(active) {
        let range = call.span().byte_range();
        if !enabled {
            edits.push((range, String::new()));
            continue;
        }
        let file = call.mac.parse_body::<syn::LitStr>().context("active binding include needs a literal file")?.value();
        let path = src.join(&file);
        ensure!(
            Path::new(&file).file_name().is_some_and(|name| name == file.as_str())
                && file.ends_with(".rs")
                && path.is_file()
                && !path.is_symlink(),
            "expected adjacent Rust binding file"
        );
        let key = format!("{:?}", path.canonicalize()?);
        ensure!(modes.iter().all(|(_, reads, ..)| reads.contains(&key)), "unconfirmed binding input {file}");
        let data = fs::read_to_string(&path)?;
        let body = syn::parse_file(&data)?;
        ensure!(
            body.attrs.is_empty()
                && body.shebang.is_none()
                && !body.items.is_empty()
                && body.items.iter().all(|item| matches!(
                    item,
                    Item::Const(_) | Item::Enum(_) | Item::ForeignMod(_) | Item::Struct(_) | Item::Type(_)
                )),
            "expected C binding declarations in {file}"
        );
        let stream = data.parse().map_err(|_| anyhow::anyhow!("invalid binding tokens"))?;
        ensure!(!locations::location_dependent(stream, true), "nested or location-dependent binding include");
        inputs.push(json!({"input":file,"sha256":digest_bytes(data.as_bytes())}));
        edits.push((range, format!("\n{data}\n")));
    }
    replace(text, edits);
    fs::write(src.join("lib.rs"), &*text)?;
    for (test, _, before, mir) in modes {
        let after = r.expansion(id, p, src, test, false)?;
        ensure!(tokens(&before)? == tokens(&after)?, "binding include changed expansion in test={test}");
        let now = r.module_mir(id, p, src, test)?;
        ensure!(
            crate::resources::modules::unpack(&mir)?.1 == crate::resources::modules::unpack(&now)?.1,
            "binding include changed Rust MIR in test={test}"
        );
    }
    Ok(
        json!({"rule":"selected binding includes","classification":"automatic","inactive":calls.len()-inputs.len(),"inputs":inputs}),
    )
}

// Binding crates can split active extern blocks across modules. Select
// only blocks containing a resolved declaration from this build. Leave
// inactive files, includes and unrelated tokens alone.
#[derive(Default)]
struct Blocks {
    wanted: BTreeSet<usize>,
    edits: BTreeSet<usize>,
}
impl<'ast> syn::visit::Visit<'ast> for Blocks {
    fn visit_item_foreign_mod(&mut self, m: &'ast syn::ItemForeignMod) {
        if !m.abi.name.as_ref().is_some_and(|s| s.value() == "C") {
            return;
        }
        // syn keeps explicit safe declarations as verbatim tokens.
        // rustc has resolved each declaration already. An explicit block
        // needs no syntax edits, even for those declarations.
        if m.unsafety.is_some() {
            let range = m.span().byte_range();
            self.wanted.retain(|at| !range.contains(at));
            return;
        }
        for item in &m.items {
            if let syn::ForeignItem::Fn(f) = item
                && self.wanted.remove(&f.sig.ident.span().byte_range().start)
            {
                self.edits.insert(m.abi.extern_token.span.byte_range().start);
            }
        }
    }
}

fn externs(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<usize> {
    use syn::visit::Visit;
    let mut files = BTreeMap::<PathBuf, Blocks>::new();
    for test in [false, true] {
        for line in r.imports(id, p, src, test)?.lines().filter(|l| l.starts_with("import\t")) {
            let site = line.rsplit_once('\t').context("missing foreign location")?.1;
            let (path, byte) = crate::storage::at(src, site)?;
            files.entry(path).or_default().wanted.insert(byte);
        }
    }
    let mut count = 0;
    for (file, mut blocks) in files {
        let mut text = fs::read_to_string(&file)?;
        blocks.visit_file(&syn::parse_file(&text)?);
        ensure!(blocks.wanted.is_empty(), "unmatched foreign declaration in {}", file.display());
        if blocks.edits.is_empty() {
            continue;
        }
        count += blocks.edits.len();
        for i in blocks.edits.into_iter().rev() {
            ensure!(text.get(i..).is_some_and(|s| s.starts_with("extern")), "invalid foreign block span");
            text.insert_str(i, "unsafe ");
        }
        fs::write(file, text)?;
    }
    Ok(count)
}

pub(in crate::script) fn prepare(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<Vec<Value>> {
    let Some(library) = p.script.as_ref().and_then(|s| s.archive.as_ref()) else { return Ok(vec![]) };
    let path = src.join("lib.rs");
    let mut text = fs::read_to_string(&path)?;
    let tree = syn::parse_file(&text)?;
    let calls = tree
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Macro(m) if m.ident.is_none() && m.mac.path.is_ident("include") => Some(m),
            _ => None,
        })
        .collect::<Vec<_>>();
    let mut changes = vec![];
    if retention::active(library) {
        ensure!(calls.is_empty(), "native retention overlaps a binding include");
        changes.push(retention::prepare(library, &p.src, &r.imports(id, p, &p.src, false)?, &tree, &mut text)?);
        fs::write(&path, &text)?;
    }
    if calls.iter().any(|m| m.mac.parse_body::<syn::LitStr>().is_ok()) {
        changes.push(expand(src, id, p, r, &mut text, &calls)?);
    }
    let count = externs(src, id, p, r)?;
    if count > 0 {
        changes.push(json!({"rule":"explicit unsafe C blocks","classification":"foreign","count":count}));
    }
    Ok(changes)
}
