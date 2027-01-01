//! Certify the language accepted by a pair of validation loops. This
//! layer needs both the scalar spelling and the closed table lookup.
//! The skip branch needs a separate prefix theorem. When the scanner
//! dispatch can be resolved, give it a checked postcondition. Its
//! implementation is still responsible for proving that contract.
pub(super) mod casts;
pub(super) mod dispatch;
mod shape;
mod sites;

use super::{
    Plan, Sites, lookup,
    reader::Names,
    render::MODULE,
    syntax::{function, parameter, same},
};
use crate::checked_edits::Edits;
use anyhow::{Context, Result, ensure};
use std::{fs, path::Path};
use syn::{Item, Stmt, spanned::Spanned};

pub(super) struct Validation {
    original: String,
    pub(super) rust: String,
    leading: String,
    scanner: sites::Scanner,
}

pub(super) fn recognize(
    text: &str,
    ast: &syn::File,
    s: &Sites,
    rows: &str,
    closed: &lookup::Validation,
    names: &mut Names,
) -> Result<Option<Validation>> {
    let outer = function(ast, closed.outer).context("missing closed validator")?;
    let Some(mut roles) = shape::recognize(text, outer, names)? else { return Ok(None) };
    let Some(f) = sites::find(ast, &roles["boundary"]) else { return Ok(None) };
    let Some(b) = f.sig.inputs.first().and_then(parameter) else { return Ok(None) };
    let leading = &text[f.sig.fn_token.span.byte_range().start..f.span().byte_range().end];
    if !matches!(f.vis, syn::Visibility::Inherited)
        || !f.attrs.iter().all(|a| a.path().is_ident("doc"))
        || !same(leading, &format!("fn {}({b}: u8) -> bool {{ ({b} & 192) != 128 }}", roles["boundary"]))?
    {
        return Ok(None);
    }
    roles.insert("boundary_arg", b);
    ensure!(roles.keys().all(|k| !names.contains_key(k)), "duplicate validation binding");
    names.extend(roles);
    let offset = outer.vis.span().byte_range().start - outer.span().byte_range().start;
    let scanner = sites::Stage { parent: &s.file, file: &s.file, parent_ast: ast, moved: ast, module: &s.module, rows }
        .verify(names)?;
    Ok(Some(Validation {
        original: closed.original[offset..].into(),
        rust: sites::project(closed.edited[offset..].into())?,
        leading: leading.into(),
        scanner,
    }))
}

impl Validation {
    pub fn compare(&self, plan: &Plan, test: &str) -> Result<()> {
        let ast = syn::parse_file(&fs::read_to_string(&plan.file)?)?;
        let observed = sites::Stage {
            parent: &plan.file,
            file: &plan.file,
            parent_ast: &ast,
            moved: &ast,
            module: &plan.module,
            rows: test,
        }
        .verify(&plan.names)?;
        ensure!(observed == self.scanner, "different scan in test and library");
        Ok(())
    }

    pub fn verify(&self, plan: &Plan, src: &Path, copy: &Path, file: &Path, rows: &str) -> Result<()> {
        let parent = copy.join(plan.file.strip_prefix(src)?);
        let moved = syn::parse_file(&fs::read_to_string(file)?)?;
        let parent_ast = syn::parse_file(&fs::read_to_string(&parent)?)?;
        let observed =
            sites::Stage { parent: &parent, file, parent_ast: &parent_ast, moved: &moved, module: &plan.module, rows }
                .verify(&plan.names)?;
        if let Some(prefix) = &plan.prefix {
            prefix.verify(copy, observed, rows)
        } else {
            self.scanner.check(src, copy, observed)
        }
    }

    pub fn export(&self, plan: &Plan, edits: &mut Edits, src: &Path, code: &str) -> Result<()> {
        for (item, name, vis) in
            [(&self.original, &plan.names["validator"], "pub "), (&self.leading, &plan.names["boundary"], "")]
        {
            ensure!(code.matches(item).count() == 1, "changed or ambiguous validation routine");
            let start = code.find(item).context("missing validation routine")?;
            let mut replacement = format!("{vis}use self::{MODULE}::{name};");
            replacement.push_str(&"\n".repeat(item.matches('\n').count()));
            edits.push(src, &plan.file, start..start + item.len(), replacement, name, "validation contract")?;
        }
        Ok(())
    }

    pub fn emit(&self, out: &mut String, id: &str, n: &Names, contracts: bool) -> Result<()> {
        if contracts {
            out.push_str("ghost { from Rattle.core.specs.Text.Utf8 use IsUtf8 };\n");
            out.push_str("ghost { from native.List use take };\n");
            out.push_str("ghost { from Prim.Native.Nat use ◌+◌ };\n");
            out.push_str("ghost { from Rattle.core.specs.Text.Utf8Error use IsError };\n");
            out.push_str(&format!("ghost {{ from Rattle.{id}.specs.ByteMachine use Cuts, ValidTo }};\n"));
            out.push_str("ghost { from std.Logic use ◌⊎◌ };\n");
        }
        out.push_str(&format!("use super::{};\n", n["error"]));
        if n.get("source") != n.get("scanner") {
            out.push_str(&format!("use super::{};\n", n["scanner"]));
        }
        let mut leading = self.leading.clone();
        let mut rust = self.rust.clone();
        if contracts {
            let b = &n["boundary_arg"];
            let f = syn::parse_str::<syn::ItemFn>(&leading)?;
            leading.insert_str(
                f.block.brace_token.span.open().byte_range().start,
                &format!("ensures {{ result ≡ true → ({b} < 128) ⊎ (192 ≤ {b}) }} "),
            );
            let outer = syn::parse_str::<syn::ItemFn>(&rust)?;
            let (xs, pos, valid) = (&n["bytes"], &n["rejected"], &n["valid"]);
            let check =
                format!("ensures {{ elim result [ Ok _ ↦ IsUtf8 {xs}.now | Err e ↦ ValidTo {xs}.now e.{valid} ] }} ");
            let invalid = &n["invalid"];
            // A standalone recovery call sees only the prefix ending at
            // the fault. The fast loop separately proves stability when
            // passing the position of an actual rejecting transition.
            let recover = format!(
                "ensures {{ Cuts {xs}.now {pos} → IsError (take ({pos} + 1) {xs}.now) result.{valid} result.{invalid} }} "
            );
            let accurate = format!(
                "{check}ensures accurate {{ elim result [ Ok _ ↦ ⊤ | Err e ↦ IsError {xs}.now e.{valid} e.{invalid} ] }} "
            );
            let inner = outer.block.stmts.iter().rev().filter_map(|s| match s {
                Stmt::Item(Item::Fn(f)) => Some(f),
                _ => None,
            });
            for f in inner.chain(std::iter::once(&outer)) {
                let clause = if f.sig.ident == n["recover"] { &recover } else { &accurate };
                rust.insert_str(f.block.brace_token.span.open().byte_range().start, clause);
            }
        }
        out.push_str(&format!("pub(super) {leading}\n{rust}\n"));
        Ok(())
    }
}
