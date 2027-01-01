//! Carry the width proof through a lossy decoder without changing its
//! fallback character, tuple, or the generic value passed to its reader.
use super::{
    reader::{Names, Routine},
    syntax::{name, same},
};
use anyhow::{Result, ensure};
use std::path::Path;
use syn::{Expr, Item, ItemFn, Pat, Stmt, spanned::Spanned};

pub(super) struct Replacement {
    pub routine: Routine,
    pub definition: usize,
    pub call: usize,
    pub callee: usize,
}

fn candidate(text: &str, f: &ItemFn, names: &Names, callee: usize) -> Result<Option<Replacement>> {
    let [Stmt::Expr(Expr::Match(m), None)] = f.block.stmts.as_slice() else { return Ok(None) };
    let Expr::Call(c) = &*m.expr else { return Ok(None) };
    let Expr::Path(p) = &*c.func else { return Ok(None) };
    if !p.path.is_ident(names["caller"].as_str()) || m.arms.len() != 2 {
        return Ok(None);
    }
    let Some(routine) = Routine::parse(text, f, "char")? else { return Ok(None) };
    let Pat::Tuple(pair) = &m.arms[0].pat else { return Ok(None) };
    let Some(Pat::TupleStruct(found)) = pair.elems.first() else { return Ok(None) };
    let (Some(ch), Some(n)) = (found.elems.first().and_then(name), pair.elems.last().and_then(name)) else {
        return Ok(None);
    };
    let Pat::Tuple(pair) = &m.arms[1].pat else { return Ok(None) };
    let Some(k) = pair.elems.last().and_then(name) else { return Ok(None) };
    let Expr::Tuple(unavailable) = &*m.arms[1].body else { return Ok(None) };
    let Some(Expr::Lit(fallback)) = unavailable.elems.first() else { return Ok(None) };
    if !matches!(fallback.lit, syn::Lit::Char(_)) {
        return Ok(None);
    }
    let literal = &text[fallback.span().byte_range()];
    if !same(
        &text[m.span().byte_range()],
        &format!(
            "match {}({}) {{ (Some({ch}), {n}) => ({ch},{n}), (None,{k})=>({literal},{k}), }}",
            names["caller"], routine.arg
        ),
    )? {
        return Ok(None);
    }
    Ok(Some(Replacement {
        routine,
        definition: f.sig.ident.span().byte_range().start,
        call: c.func.span().byte_range().start,
        callee,
    }))
}

pub(super) fn recognize(text: &str, file: &syn::File, names: &mut Names, callee: usize) -> Result<Option<Replacement>> {
    let mut selected = None;
    for item in &file.items {
        let Item::Fn(f) = item else { continue };
        let Some(found) = candidate(text, f, names, callee)? else { continue };
        if selected.replace(found).is_some() {
            return Ok(None);
        }
    }
    if let Some(r) = &selected {
        names.insert("lossy", r.routine.name.clone());
    }
    Ok(selected)
}

impl Replacement {
    pub fn verify(&self, path: &Path, rows: &str, moved: Option<(usize, usize)>) -> Result<()> {
        let (def, at) = match moved {
            None => (self.callee, self.call),
            Some((primary, replacement)) => (primary, replacement + (self.call - self.definition)),
        };
        let prefix = format!("use\t{}:{def}\t{}:{at}\t", path.display(), path.display());
        ensure!(rows.lines().filter(|line| line.starts_with(&prefix)).count() == 1, "changed fallback decoder call");
        Ok(())
    }
}
