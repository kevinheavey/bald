//! Give an initialized static a typed backing word. Expose the same
//! shared reference and keep the original atomic implementation, lock-free
//! assertion, and operations. No change to the representation of locals.
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{spanned::Spanned, visit::Visit};

#[derive(Default)]
struct Sites<'a> {
    statics: BTreeMap<usize, &'a syn::ItemStatic>,
    uses: BTreeMap<usize, &'a syn::ExprPath>,
}
impl<'a> Visit<'a> for Sites<'a> {
    fn visit_item_static(&mut self, x: &'a syn::ItemStatic) {
        self.statics.insert(x.ident.span().byte_range().start, x);
        syn::visit::visit_item_static(self, x)
    }
    fn visit_expr_path(&mut self, x: &'a syn::ExprPath) {
        self.uses.insert(x.span().byte_range().start, x);
        syn::visit::visit_expr_path(self, x)
    }
}

pub(super) fn at(src: &Path, site: &str) -> Result<(PathBuf, usize)> {
    let (file, n) = site.rsplit_once(':').context("expanded storage operation")?;
    let path = Path::new(file);
    ensure!(
        path.starts_with(src) && path.canonicalize()?.starts_with(src.canonicalize()?),
        "storage site outside crate"
    );
    Ok((path.into(), n.parse()?))
}

fn backing(item: &syn::ItemStatic, input: &str, arg: usize) -> Result<(Range<usize>, String)> {
    ensure!(
        matches!(item.vis, syn::Visibility::Inherited)
            && matches!(item.mutability, syn::StaticMutability::None)
            && item
                .attrs
                .iter()
                .all(|a| a.path().is_ident("cfg") || a.path().is_ident("doc") || a.path().is_ident("allow")),
        "static with public identity or special attributes"
    );
    let syn::Type::Path(t) = &*item.ty else { bail!("storage type is not a path") };
    let syn::PathArguments::AngleBracketed(args) = &t.path.segments.last().context("missing type")?.arguments else {
        bail!("storage requires a named payload")
    };
    let Some(syn::GenericArgument::Type(value)) = args.args.first() else { bail!("expected storage payload") };
    ensure!(args.args.len() == 1 && t.qself.is_none(), "complex storage payload");
    let syn::Expr::Call(call) = &*item.expr else { bail!("expected direct constructor") };
    let Some(syn::Expr::Path(path)) = call.args.first() else { bail!("expected function item") };
    ensure!(
        path.span().byte_range().start == arg
            && call.args.len() == 1
            && path.attrs.is_empty()
            && call.attrs.is_empty()
            && matches!(&*call.func, syn::Expr::Path(_)),
        "constructor argument mismatch"
    );
    let name = &item.ident;
    let outer = &input[t.span().byte_range()];
    let inner = &input[value.span().byte_range()];
    let target = &input[path.span().byte_range()];
    // The name only exists inside this block. Even safe code elsewhere
    // in the same module gets just the original shared cell interface.
    let code = format!(
        r#"const {name}: &{outer} = {{
    #[repr(transparent)]
    struct __BaldStorage(::core::cell::UnsafeCell<{inner}>);
    // SAFETY: the only access is through the original Sync static type.
    unsafe impl ::core::marker::Sync for __BaldStorage {{}}
    static __BALD_WORD: __BaldStorage = __BaldStorage(::core::cell::UnsafeCell::new({target}));
    const _: () = assert!(::core::mem::size_of::<__BaldStorage>() == 8);
    const _: () = assert!(::core::mem::align_of::<__BaldStorage>() == 8);
    const _: () = assert!(::core::mem::size_of::<{outer}>() == 8);
    const _: () = assert!(::core::mem::align_of::<{outer}>() == 8);
    // SAFETY: both wrappers are transparent around UnsafeCell. Rustc
    // confirmed the identical initialized function pointer at offset zero.
    unsafe {{ &*(&__BALD_WORD as *const __BaldStorage as *const {outer}) }}
}};"#
    );
    Ok((item.static_token.span.byte_range().start..item.semi_token.span.byte_range().end, code))
}

#[derive(Default)]
struct File {
    declarations: BTreeMap<usize, (usize, String)>,
    uses: BTreeSet<usize>,
}

pub fn rewrite(src: &Path, facts: &str) -> Result<Vec<Value>> {
    let mut changes = vec![];
    let mut sites = BTreeMap::<PathBuf, File>::new();
    let mut known = BTreeSet::new();
    ensure!(facts.contains("storage-complete"), "missing static inventory");
    for line in facts.lines().filter_map(|l| l.strip_prefix("typed_static\t")) {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [loc, arg, def] = fields.as_slice() else { bail!("malformed static evidence") };
        let (p, n) = at(src, loc)?;
        let (file, a) = at(src, arg)?;
        ensure!(file == p, "constructor outside declaration");
        let old = sites.entry(p).or_default().declarations.insert(n, (a, def.to_string()));
        ensure!(old.is_none_or(|(b, id)| b == a && id == *def), "different initial target under cfg");
        known.insert(*loc);
    }
    for line in facts.lines().filter_map(|l| l.strip_prefix("static_use\t")) {
        let (owner, site) = line.split_once('\t').context("malformed static use")?;
        ensure!(known.contains(owner), "missing static declaration");
        let (p, n) = at(src, site)?;
        sites.entry(p).or_default().uses.insert(n);
    }
    let mut staged = vec![];
    for (file, changeset) in sites {
        let input = fs::read_to_string(&file)?;
        ensure!(!input.contains("__BaldStorage") && !input.contains("__BALD_WORD"), "reserved storage item");
        let syntax = syn::parse_file(&input)?;
        let mut items = Sites::default();
        items.visit_file(&syntax);
        let mut edits = vec![];
        for (n, (arg, _)) in &changeset.declarations {
            edits.push(backing(items.statics.get(n).context("static missing from source")?, &input, *arg)?);
        }
        for n in &changeset.uses {
            let path = items.uses.get(n).context("static use inside macro or generated code")?;
            ensure!(path.attrs.is_empty() && path.qself.is_none(), "attributed or qualified static");
            let range = path.span().byte_range();
            edits.push((range.clone(), format!("(*{})", &input[range])));
        }
        edits.sort_by_key(|e| e.0.start);
        let mut output = input;
        let mut next = output.len();
        for (range, text) in edits.into_iter().rev() {
            ensure!(range.end <= next, "overlapping static edits");
            next = range.start;
            output.replace_range(range, &text)
        }
        changes.push(json!({"classification":"experimental","rule":"typed static initialization","file":file.strip_prefix(src)?,
            "initializers":changeset.declarations,"uses":changeset.uses,
            "limit":"A private initialized word backs the original transparent type. The unsafe storage view and Sync implementation require a Rattle proof."}));
        staged.push((file, output));
    }
    for (file, text) in staged {
        fs::write(file, text)?
    }
    Ok(changes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        emit,
        graph::{Graph, Package},
        resolve::Resolver,
    };
    use std::process::Command;

    const SAMPLE: &str = r#"
use core::{cell::UnsafeCell as Cell,mem::MaybeUninit as Word};
#[repr(transparent)]
struct Handle<T>{payload:Cell<Word<T>>}
unsafe impl<T:Send> Sync for Handle<T>{}
impl<T> Handle<T>{
    const fn from_fn(x:T)->Self{Self{payload:Cell::new(Word::new(x))}}
}
type F = fn(u32)->u32;
fn plus(x:u32)->u32{x+1}
fn minus(x:u32)->u32{x-1}
const fn different(_:F)->Handle<F>{Handle::from_fn(minus)}
static WORK:Handle<F>=Handle::from_fn(plus);
static OTHER:Handle<F>=different(plus);
pub fn load()->fn(u32)->u32{
    let at:&Handle<F>=&WORK;
    let again=&crate::WORK;
    assert!(core::ptr::eq(at,again));
    unsafe{ (*at.payload.get()).assume_init() }
}
#[test]
fn call(){assert_eq!(load()(4),5)}
"#;

    fn fixture(dir: &Path, source: &str) -> Result<Package> {
        let src = dir.join("src");
        fs::create_dir_all(&src)?;
        fs::write(src.join("lib.rs"), source)?;
        Ok(Package { src, edition: "2024".into(), test: true, ..Default::default() })
    }

    #[test]
    fn matches_evaluated_pointer_and_preserves_borrowed_identity() -> Result<()> {
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let tmp = tempfile::tempdir()?;
        let root = tmp.path();
        let p = fixture(root, SAMPLE)?;
        let (label, edits) = emit::generate(root, "rotate", &p, &BTreeMap::new(), &resolver)?;
        let changes =
            edits.iter().find(|e| e["rule"] == "typed static initialization").context("missing typed edit")?;
        assert_eq!(changes["uses"].as_array().unwrap().len(), 2);
        let path = root.join(label.trim_start_matches("//")).join("src/lib.rs");
        let after = fs::read_to_string(&path)?;
        assert!(after.contains("const WORK: &Handle<F>"));
        assert!(after.contains("static OTHER:Handle<F>=different(plus);"));
        let exe = root.join("call");
        ensure!(
            Command::new("rustc")
                .arg(path)
                .args(["--edition=2024", "--test", "--cap-lints=allow", "-o"])
                .arg(&exe)
                .status()?
                .success(),
            "compilation"
        );
        ensure!(Command::new(exe).status()?.success(), "static identity changed");
        assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, SAMPLE);
        Ok(())
    }

    #[test]
    fn declines_special_linkage_different_layout_and_macro_paths() -> Result<()> {
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let tmp = tempfile::tempdir()?;
        for prefix in ["pub ", "#[used] ", "#[unsafe(no_mangle)] "] {
            let p = fixture(tmp.path(), &SAMPLE.replace("static WORK:", &format!("{prefix}static WORK:")))?;
            let facts = resolver.storage("rotate", &p, &p.src, false)?;
            assert!(rewrite(&p.src, &facts).unwrap_err().to_string().contains("public identity"));
        }
        let p = fixture(tmp.path(), &SAMPLE.replace("repr(transparent)", "repr(C)"))?;
        assert!(rewrite(&p.src, &resolver.storage("rotate", &p, &p.src, false)?)?.is_empty());
        let p = fixture(
            tmp.path(),
            &SAMPLE.replace("let again=&crate::WORK;", "let again=&crate::WORK;assert!(core::ptr::eq(again,&WORK));"),
        )?;
        assert!(rewrite(&p.src, &resolver.storage("rotate", &p, &p.src, false)?).is_err());
        Ok(())
    }
}
