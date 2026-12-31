//! A private constant that computes the nonzero allocation layout of
//! a generic struct. Require the same HIR and uses in both configurations.
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};
use syn::{spanned::Spanned, visit::Visit};

#[derive(Default)]
struct Sites<'a> {
    defs: BTreeMap<usize, &'a syn::ImplItemConst>,
    fields: BTreeMap<usize, &'a syn::Field>,
    paths: BTreeMap<usize, &'a syn::ExprPath>,
}
impl<'a> Visit<'a> for Sites<'a> {
    fn visit_impl_item_const(&mut self, c: &'a syn::ImplItemConst) {
        self.defs.insert(c.ident.span().byte_range().start, c);
        syn::visit::visit_impl_item_const(self, c)
    }
    fn visit_field(&mut self, f: &'a syn::Field) {
        if let Some(i) = &f.ident {
            self.fields.insert(i.span().byte_range().start, f);
        }
    }
    fn visit_expr_path(&mut self, p: &'a syn::ExprPath) {
        self.paths.insert(p.span().byte_range().start, p);
        syn::visit::visit_expr_path(self, p)
    }
}
fn rows(facts: &str) -> Result<BTreeSet<&str>> {
    ensure!(facts.lines().any(|s| s == "storage-complete"), "missing layout inventory");
    let mut found = BTreeSet::new();
    for line in facts.lines().filter(|s| s.starts_with("checked_layout\t") || s.starts_with("layout_use\t")) {
        ensure!(found.insert(line), "layout site used by two modules");
    }
    Ok(found)
}
pub fn rewrite(src: &Path, discovery: &str, other: &str) -> Result<Vec<Value>> {
    let rows1 = rows(discovery)?;
    ensure!(rows1 == rows(other)?, "layout bindings change under cfg(test)");
    let mut changes = Vec::new();
    let mut edits = BTreeMap::new();
    let mut uses = BTreeSet::new();
    for row in rows1.iter().filter_map(|s| s.strip_prefix("checked_layout\t")) {
        let (owner, rest) = row.split_once('\t').context("missing layout site")?;
        let (field_type, field) = rest.split_once('\t').context("missing layout witness")?;
        let (file, n) = crate::storage::at(src, owner)?;
        let (decl, at) = crate::storage::at(src, field)?;
        ensure!(file == decl, "layout witness outside the module");
        let input = fs::read_to_string(&file)?;
        let syntax = syn::parse_file(&input)?;
        let mut sites = Sites::default();
        sites.visit_file(&syntax);
        let witness = sites.fields.get(&at).context("missing direct field")?;
        let docs = |a: &syn::Attribute| a.path().is_ident("doc");
        ensure!(witness.attrs.iter().all(docs), "conditional layout field");
        let c = sites.defs.get(&n).context("expected direct inherent layout")?;
        ensure!(
            matches!(c.vis, syn::Visibility::Inherited)
                && c.attrs.iter().all(docs)
                && c.generics.params.is_empty()
                && c.generics.where_clause.is_none()
                && c.defaultness.is_none(),
            "layout needs a private constant"
        );
        let syn::Expr::Block(expr) = &c.expr else { anyhow::bail!("missing direct layout body") };
        ensure!(
            expr.attrs.is_empty() && expr.label.is_none() && expr.block.stmts.len() == 3,
            "nonstandard layout body"
        );
        let name = format!("__bald_alloc_layout_{n}");
        ensure!(!input.contains(&name), "reserved layout helper");
        let body = &input[expr.block.span().byte_range()];
        let ty = &input[c.ty.span().byte_range()];
        let start = c.const_token.span.byte_range().start;
        let code = format!(
            "#[inline(always)] const fn {name}() -> {ty} {{ const _: () = ::core::assert!(::core::mem::size_of::<{field_type}>() != 0); {body} }}"
        );
        let pending = edits.entry(file.clone()).or_insert_with(Vec::new);
        pending.push((start..c.semi_token.span.byte_range().end, code));
        let mut calls = Vec::new();
        let prefix = format!("layout_use\t{owner}\t");
        for line in rows1.iter().filter(|s| s.starts_with(&prefix)) {
            let (use_at, kind) = line[prefix.len()..].split_once('\t').context("bad layout use")?;
            let path = kind.strip_prefix("std::alloc::").or_else(|| kind.strip_prefix("alloc::alloc::"));
            ensure!(
                matches!(path, Some("alloc" | "alloc_zeroed" | "dealloc" | "handle_alloc_error")),
                "layout escapes allocation: {kind}"
            );
            let (source, offset) = crate::storage::at(src, use_at)?;
            ensure!(source == file, "layout used outside defining module");
            let p = sites.paths.get(&offset).context("missing direct layout reference")?;
            let segments = &p.path.segments;
            ensure!(
                p.qself.is_none()
                    && p.attrs.is_empty()
                    && p.path.leading_colon.is_none()
                    && segments.len() == 2
                    && segments[0].ident == "Self"
                    && segments[1].ident == c.ident
                    && segments.iter().all(|s| s.arguments.is_empty()),
                "only direct Self layout reads supported"
            );
            pending.push((p.span().byte_range(), format!("Self::{name}()")));
            calls.push(kind);
            uses.insert(line);
        }
        ensure!(!calls.is_empty(), "no direct reads of layout");
        changes.push(json!({"rule":"checked allocation layout","file":file.strip_prefix(src)?,"constant":c.ident.to_string(),"calls":calls,"nonzero_field":witness.ident.as_ref().unwrap().to_string(),"guard":field_type}));
    }
    ensure!(uses.len() + changes.len() == rows1.len(), "missing layout owner");
    for (file, mut list) in edits {
        list.sort_by_key(|e| e.0.start);
        let mut text = fs::read_to_string(&file)?;
        let mut end = text.len();
        for (range, replacement) in list.into_iter().rev() {
            ensure!(range.end <= end, "overlapping layout rewrites");
            end = range.start;
            text.replace_range(range, &replacement);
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
    const CODE: &str = r#"
use std::alloc::{Layout as Shape,alloc_zeroed,handle_alloc_error,dealloc};
struct Slot<T>{link:std::sync::atomic::AtomicPtr<T>,payload:T}
impl<T> Slot<T>{
    const SIZE: Shape = {
        let shape = Shape::new::<Self>();
        assert!(shape.size()!=0,"must have storage");
        shape
    };
    fn check(){
        unsafe {
            let p=alloc_zeroed(Self::SIZE);
            if p.is_null(){handle_alloc_error(Self::SIZE)}
            for i in 0..std::mem::size_of::<Self>() {assert_eq!(*p.add(i),0u8)}
            dealloc(p,Self::SIZE);
        }
    }
}
#[test] fn layouts(){Slot::<()>::check();Slot::<u32>::check();Slot::<[u128; 21]>::check();}
"#;

    #[test]
    fn only_nonzero_by_value_layouts() -> Result<()> {
        let graph = Graph::new();
        let tmp = tempfile::tempdir()?;
        let src = tmp.path().join("src");
        fs::create_dir(&src)?;
        let file = src.join("lib.rs");
        fs::write(&file, CODE)?;
        let p = Package { src: src.clone(), edition: "2024".into(), test: true, ..Default::default() };
        let resolver = Resolver::new(&graph)?;
        let (label, edits) = emit::generate(tmp.path(), "slots", &p, &BTreeMap::new(), &resolver)?;
        let applied = edits.iter().find(|e| e["rule"] == "checked allocation layout").context("missing layout")?;
        assert_eq!(applied["calls"].as_array().unwrap().len(), 3);
        let after = tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs");
        let text = fs::read_to_string(&after)?;
        assert!(text.contains("const fn __bald_alloc_layout_"));
        assert!(text.contains("must have storage"));
        assert_eq!(fs::read_to_string(&file)?, CODE);
        let exe = tmp.path().join("tests");
        ensure!(
            Command::new("rustc")
                .arg(after)
                .args(["--edition=2024", "--test", "-O", "-o"])
                .arg(&exe)
                .status()?
                .success(),
            "layouts failed to build"
        );
        ensure!(Command::new(&exe).status()?.success(), "layouts failed");
        for example in [
            CODE.replace("shape.size()!=0", "shape.size()!=1"),
            CODE.replace("Shape::new::<Self>()", "Shape::new::<T>()"),
            CODE.replace("link:std::sync::atomic::AtomicPtr<T>,", ""),
            CODE.replace("assert!(shape.size()!=0,", "debug_assert!(shape.size()!=0,"),
        ] {
            fs::write(&file, example)?;
            let facts = resolver.storage("slots", &p, &src, false)?;
            assert!(rows(&facts)?.is_empty());
        }
        for example in [
            CODE.replace("const SIZE", "pub const SIZE"),
            CODE.replace("link:", "#[cfg(target_os=\"linux\")] link:"),
            CODE.replace("let p=", "let _borrow = &Self::SIZE;let p="),
            CODE.replace("let p=", "#[cfg(test)] let _ = alloc_zeroed(Self::SIZE);let p="),
        ] {
            fs::write(&file, &example)?;
            let lib = resolver.storage("slots", &p, &src, false)?;
            let test = resolver.storage("slots", &p, &src, true)?;
            assert!(rewrite(&src, &lib, &test).is_err() || rows(&lib)?.is_empty());
            assert_eq!(fs::read_to_string(&file)?, example);
        }
        Ok(())
    }
}
