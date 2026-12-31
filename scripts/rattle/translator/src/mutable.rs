//! Represent a private static used solely through raw address formation.
//! The original program must still synchronize accesses to the pointee.
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{Expr, Ident, spanned::Spanned, visit::Visit};

#[derive(Default)]
struct Sites<'a> {
    defs: BTreeMap<usize, &'a syn::ItemStatic>,
    uses: BTreeMap<usize, &'a Expr>,
}

impl<'a> Visit<'a> for Sites<'a> {
    fn visit_item_static(&mut self, x: &'a syn::ItemStatic) {
        self.defs.insert(x.ident.span().byte_range().start, x);
        syn::visit::visit_item_static(self, x)
    }
    fn visit_expr(&mut self, e: &'a Expr) {
        if matches!(e, Expr::RawAddr(_) | Expr::Macro(_)) {
            self.uses.insert(e.span().byte_range().start, e);
        }
        syn::visit::visit_expr(self, e)
    }
}

fn rows(facts: &str) -> Result<BTreeSet<&str>> {
    ensure!(facts.lines().any(|s| s == "storage-complete"), "incomplete static inventory");
    let mut sites = BTreeSet::new();
    for line in facts.lines().filter(|s| s.starts_with("mutable_static\t") || s.starts_with("mutable_site\t")) {
        ensure!(sites.insert(line), "shared source for two mutable static sites");
    }
    Ok(sites)
}

fn declaration(input: &str, item: &syn::ItemStatic, n: usize) -> Result<(Range<usize>, String)> {
    ensure!(
        matches!(item.vis, syn::Visibility::Inherited)
            && matches!(item.mutability, syn::StaticMutability::Mut(_))
            && item.attrs.iter().all(|a| a.path().is_ident("doc")),
        "only private unconditional mutable storage can be translated"
    );
    let helper = format!("__BaldStorage{n}");
    ensure!(!input.contains(&helper), "static storage name collision");
    let ty = &input[item.ty.span().byte_range()];
    let name = &item.ident;
    let init = &input[item.expr.span().byte_range()];
    // Keep the raw cell private and the exposed value at offset zero.
    // Require a transferable, shareable payload, even though Rust itself
    // permits a static mut with a non-Send type. No lock is introduced.
    let result = format!(
        "#[repr(transparent)] struct {helper}(::core::cell::UnsafeCell<{ty}>); \
        unsafe impl ::core::marker::Sync for {helper} where {ty}: ::core::marker::Send + ::core::marker::Sync {{}} \
        static {name}: {helper} = {helper}(::core::cell::UnsafeCell::new({init}));"
    );
    Ok((item.static_token.span().byte_range().start..item.semi_token.span().byte_range().end, result))
}

fn reference(e: &Expr, name: &Ident, kind: &str, form: &str, at: usize) -> Result<String> {
    let access = match kind {
        "mut" => "get()",
        "const" => "get().cast_const()",
        _ => bail!("unsupported static raw pointer kind"),
    };
    let ident = match e {
        Expr::RawAddr(raw) if form == "raw" && raw.attrs.is_empty() => {
            ensure!(
                matches!(raw.mutability, syn::PointerMutability::Mut(_)) == (kind == "mut"),
                "mismatched raw borrow"
            );
            let Expr::Path(path) = &*raw.expr else { bail!("expected a direct static path") };
            ensure!(path.attrs.is_empty() && path.qself.is_none(), "qualified or conditional static");
            path.path.get_ident().context("qualified static")?.clone()
        }
        Expr::Macro(call) if call.attrs.is_empty() && form != "raw" => {
            ensure!(
                call.mac.path.segments.last().is_some_and(|s| s.ident == form)
                    && form == if kind == "mut" { "addr_of_mut" } else { "addr_of" },
                "ambiguous address macro"
            );
            call.mac.parse_body::<Ident>().context("indirect address macro")?
        }
        _ => bail!("unrecognized static reference"),
    };
    ensure!(ident == *name && ident.span().byte_range().start == at, "mismatched static binding");
    Ok(format!("{name}.0.{access}"))
}

type Edits = BTreeMap<PathBuf, Vec<(Range<usize>, String)>>;

// With no test dependencies available, require an exact census of every
// identifier in the tree, including cfg-disabled and nested macro tokens.
fn occurrences(src: &Path, name: &Ident) -> Result<usize> {
    use proc_macro2::{TokenStream, TokenTree};
    fn count(ts: TokenStream, name: &Ident) -> usize {
        ts.into_iter()
            .map(|token| match token {
                TokenTree::Group(g) => count(g.stream(), name),
                TokenTree::Ident(i) => usize::from(i == *name),
                _ => 0,
            })
            .sum()
    }
    let mut total = 0;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let path = entry.path();
        if entry.file_type()?.is_dir() {
            total += occurrences(&path, name)?;
        } else if path.extension().is_some_and(|e| e == "rs") {
            let tokens = fs::read_to_string(&path)?
                .parse()
                .map_err(|_| anyhow::anyhow!("cannot inventory {}", path.display()))?;
            total += count(tokens, name);
        }
    }
    Ok(total)
}

pub fn rewrite(src: &Path, primary: &str, other: Option<&str>) -> Result<Vec<Value>> {
    let records = rows(primary)?;
    if let Some(test) = other {
        ensure!(rows(test)? == records, "mutable static bindings change under cfg(test)");
    }
    let mut edits = Edits::new();
    let mut changes = Vec::new();
    let mut matched = 0;
    for row in records.iter().filter_map(|r| r.strip_prefix("mutable_static\t")) {
        let (origin, reachable) = row.split_once('\t').context("missing static visibility")?;
        ensure!(reachable == "false", "public mutable static");
        let (file, n) = crate::storage::at(src, origin)?;
        let input = fs::read_to_string(&file)?;
        let syntax = syn::parse_file(&input)?;
        let mut sites = Sites::default();
        sites.visit_file(&syntax);
        let item = sites.defs.get(&n).context("missing direct mutable static")?;
        let pending = edits.entry(file.clone()).or_default();
        pending.push(declaration(&input, item, n)?);
        let prefix = format!("mutable_site\t{origin}\t");
        let mut forms = vec![];
        for use_at in records.iter().filter_map(|r| r.strip_prefix(&prefix)) {
            let bits: Vec<_> = use_at.split('\t').collect();
            let [parent, kind, form, path] = bits.as_slice() else {
                bail!("mutable static {} used outside raw address formation", item.ident);
            };
            let (module, offset) = crate::storage::at(src, parent)?;
            let (source, pos) = crate::storage::at(src, path)?;
            ensure!(source == file && module == file, "mutable static used outside defining file");
            let e = sites.uses.get(&offset).context("indirect mutable static reference")?;
            let replacement = reference(e, &item.ident, kind, form, pos)?;
            pending.push((e.span().byte_range(), replacement));
            forms.push(json!({"offset":offset,"pointer":kind,"source":form}));
            matched += 1;
        }
        ensure!(!forms.is_empty(), "mutable static with no direct uses");
        if other.is_none() {
            ensure!(occurrences(src, &item.ident)? == 1 + forms.len(), "unaccounted mutable static occurrence");
        }
        changes.push(json!({"rule":"raw static storage","file":file.strip_prefix(src)?,
            "static":item.ident.to_string(), "sites":forms, "synchronization":"original caller obligations"}));
    }
    ensure!(changes.len() + matched == records.len(), "missing static origin");
    for (file, mut plan) in edits {
        let mut text = fs::read_to_string(&file)?;
        plan.sort_by_key(|p| p.0.start);
        let mut end = text.len();
        for (range, value) in plan.into_iter().rev() {
            ensure!(range.end <= end, "overlapping static rewrites");
            end = range.start;
            text.replace_range(range, &value);
        }
        fs::write(file, text)?;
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

    const SRC: &str = r#"
use std::ptr;
use std::sync::{Arc, Once};
static mut CACHE: Option<Arc<usize>> = None;
static FIRST: Once = Once::new();
fn init() {
    FIRST.call_once(|| unsafe {
        ptr::addr_of_mut!(CACHE).write(Some(Arc::new(61)));
    });
}
pub fn get() -> &'static Arc<usize> {
    init();
    unsafe { (&*ptr::addr_of!(CACHE)).as_ref().unwrap() }
}
pub fn raw() -> (*const Option<Arc<usize>>, *mut Option<Arc<usize>>) {
    (&raw const CACHE, &raw mut CACHE)
}
#[test]
fn publish() {
    std::thread::scope(|s| {
        for _ in 0..8 {
            s.spawn(|| {
                let (x,y) = raw();
                assert_eq!(x, y.cast_const());
                assert_eq!(**get(), 61);
                assert!(std::ptr::eq(get(), get()));
            });
        }
    });
}
"#;

    #[test]
    fn direct_addresses_keep_the_same_location() -> Result<()> {
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let tmp = tempfile::tempdir()?;
        let src = tmp.path().join("src");
        fs::create_dir(&src)?;
        let file = src.join("lib.rs");
        fs::write(&file, SRC)?;
        let p = Package { src: src.clone(), edition: "2024".into(), test: true, ..Default::default() };
        let (label, edits) = emit::generate(tmp.path(), "raw_cell", &p, &BTreeMap::new(), &resolver)?;
        let applied = edits.iter().find(|v| v["rule"] == "raw static storage").context("missing raw cell")?;
        assert_eq!(applied["sites"].as_array().unwrap().len(), 4);
        let after = tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs");
        assert_eq!(fs::read_to_string(&file)?, SRC);
        let code = fs::read_to_string(&after)?;
        assert!(!code.contains("static mut"));
        assert!(code.contains("FIRST.call_once"));
        for input in [&file, &after] {
            let exe = tmp.path().join("check");
            ensure!(
                Command::new("rustc")
                    .arg(input)
                    .args(["--edition=2024", "--test", "-O", "-o"])
                    .arg(&exe)
                    .status()?
                    .success(),
                "storage client compile failed"
            );
            ensure!(Command::new(exe).status()?.success(), "storage client failed");
        }
        for example in [
            SRC.replace("static mut", "pub static mut"),
            SRC.replace("static mut", "#[unsafe(no_mangle)] static mut"),
            SRC.replace("static mut", "#[cfg(target_os=\"linux\")] static mut"),
            SRC.replace("fn init() {", "fn init() { unsafe { CACHE = None; }"),
            SRC.replace("fn init() {", "fn init() { #[cfg(test)] let _ = &raw const CACHE;"),
            SRC.replace("&raw const CACHE", "ptr::addr_of!((CACHE))"),
            SRC.replace("fn init() {", "fn init() { let _ = stringify!(CACHE); unsafe { let _ = CACHE.is_none(); }")
                .replace("use std::ptr;", "#![allow(static_mut_refs)] use std::ptr;"),
            SRC.replace("use std::ptr;", "use std::ptr; macro_rules! loc { () => { &raw const CACHE } }")
                .replace("&raw const CACHE,", "loc!(),"),
        ] {
            fs::write(&file, &example)?;
            let lib = resolver.storage("raw_cell", &p, &src, false)?;
            let test = resolver.storage("raw_cell", &p, &src, true)?;
            ensure!(rewrite(&src, &lib, Some(&test)).is_err(), "accepted {example}");
            assert_eq!(fs::read_to_string(&file)?, example);
        }
        Ok(())
    }
}
