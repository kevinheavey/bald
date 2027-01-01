//! Attach the exact leading-run obligation to a local, cfg-dispatched
//! prefix query. Keep the selected backend and every call in it intact.
//! The obligation is a postcondition to prove, never an assumed fact.
use super::{Names, Validation, parameter, same, sites};
use crate::{checked_edits::Edits, reports::digest_bytes, storage::at};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
};
use syn::{Expr, ItemFn, Stmt, spanned::Spanned};

const MODULE: &str = "rattle_byte_scan";

#[derive(PartialEq, Eq)]
pub struct Dispatch {
    file: PathBuf,
    scope: String,
    name: String,
    backend: String,
    original: String,
    head: String,
    arg: String,
    selected: String,
}

// A direct, by-value forward of the only argument. Do not erase an
// adjustment to the count, a second call, or code outside the cfg arms.
fn forward<'a>(stmt: &'a Stmt, arg: &str) -> Option<&'a syn::Ident> {
    let Stmt::Expr(Expr::Call(call), None) = stmt else { return None };
    let Expr::Path(f) = &*call.func else { return None };
    let Expr::Path(x) = call.args.first()? else { return None };
    (call.attrs.is_empty()
        && f.attrs.is_empty()
        && x.attrs.is_empty()
        && call.args.len() == 1
        && x.path.is_ident(arg)
        && f.qself.is_none()
        && x.qself.is_none())
    .then(|| f.path.get_ident())?
}

fn resolved(rows: &str, target: &str, site: &str) -> bool {
    let prefix = format!("use\t{target}\t{site}\t");
    rows.lines().filter(|l| l.starts_with(&prefix)).count() == 1
}

fn backend<'a>(ast: &'a syn::File, name: &str) -> Option<&'a ItemFn> {
    let f = sites::find(ast, name)?;
    (f.sig.generics.params.is_empty()
        && f.sig.unsafety.is_none()
        && f.sig.abi.is_none()
        && f.sig.asyncness.is_none()
        && f.sig.inputs.len() == 1)
        .then_some(f)
}

impl Dispatch {
    pub fn select(
        src: &Path,
        validation: &Validation,
        names: &Names,
        ordinary: &str,
        test: &str,
    ) -> Result<Option<Self>> {
        let scanner = &validation.scanner;
        let (file, _) = at(src, &scanner.target)?;
        let Some((scope, name)) = scanner.path.rsplit_once("::") else { return Ok(None) };
        let relative = file.strip_prefix(src)?;
        if name != names["skip"] || relative != Path::new(&scope.replace("::", "/")).with_extension("rs") {
            return Ok(None);
        }
        let code = fs::read_to_string(&file)?;
        let ast = syn::parse_file(&code)?;
        let Some(f) = sites::find(&ast, name) else { return Ok(None) };
        let Some(arg) = f.sig.inputs.first().and_then(parameter) else { return Ok(None) };
        let body = f.block.brace_token.span.open().byte_range().start;
        if sites::at(&file, &f.sig.ident) != scanner.target
            || code.contains(MODULE)
            || !f.attrs.iter().all(|a| a.path().is_ident("doc") || a.path().is_ident("inline"))
            || !same(&code[f.vis.span().byte_range().start..body], &format!("pub fn {name}({arg}: &[u8]) -> usize"))?
        {
            return Ok(None);
        }
        let choose = |rows: &str| -> Result<Option<Self>> {
            let mut picked = None;
            for stmt in &f.block.stmts {
                let Stmt::Expr(Expr::Block(arm), None) = stmt else { return Ok(None) };
                let [condition] = arm.attrs.as_slice() else { return Ok(None) };
                let [tail] = arm.block.stmts.as_slice() else { return Ok(None) };
                if !condition.path().is_ident("cfg") || arm.label.is_some() {
                    return Ok(None);
                }
                let Some(call) = forward(tail, &arg) else { return Ok(None) };
                let Some(target) = backend(&ast, &call.to_string()) else { return Ok(None) };
                if !resolved(rows, &sites::at(&file, &target.sig.ident), &sites::at(&file, call)) {
                    continue;
                }
                ensure!(picked.is_none(), "multiple active prefix dispatch arms");
                let part = f.span().byte_range();
                picked = Some(Self {
                    file: relative.into(),
                    scope: scope.to_owned(),
                    name: name.to_owned(),
                    backend: call.to_string(),
                    head: code[part.start..body].into(),
                    original: code[part].into(),
                    arg: arg.clone(),
                    selected: code[arm.block.span().byte_range()].into(),
                });
            }
            Ok(picked)
        };
        let ordinary = choose(ordinary)?;
        ensure!(ordinary == choose(test)?, "different prefix dispatch in test and library");
        Ok(ordinary)
    }

    pub fn edits(&self, src: &Path, edits: &mut Edits) -> Result<()> {
        let file = src.join(&self.file);
        let code = fs::read_to_string(&file)?;
        let mut matches = code.match_indices(&self.original);
        let (at, _) = matches.next().context("changed prefix dispatch")?;
        ensure!(matches.next().is_none() && !code.contains(MODULE), "ambiguous prefix dispatch");
        let mut replacement = format!("mod {MODULE};\npub use self::{MODULE}::{};", self.name);
        replacement.push_str(&"\n".repeat(self.original.matches('\n').count().saturating_sub(1)));
        edits.push(src, &file, at..at + self.original.len(), replacement, &self.name, "prefix postcondition")
    }

    fn child(&self, src: &Path) -> PathBuf {
        src.join(self.file.with_extension("")).join(MODULE)
    }

    pub fn relocated(&self, path: &str) -> Option<String> {
        (path == format!("{}::{}", self.scope, self.name)).then(|| format!("{}::{MODULE}::{}", self.scope, self.name))
    }

    pub fn definition(&self, copy: &Path) -> Result<String> {
        let child = self.child(copy).with_extension("rs");
        let module = syn::parse_file(&fs::read_to_string(&child)?)?;
        let f = sites::find(&module, &self.name).context("missing projected prefix query")?;
        Ok(sites::at(&child, &f.sig.ident))
    }

    pub fn project(&self, src: &Path, id: &str, contracts: bool) -> Result<Value> {
        let base = self.child(src);
        let dir = base.parent().context("missing prefix module")?;
        fs::create_dir_all(dir)?;
        ensure!(
            dir.canonicalize()?.starts_with(src.canonicalize()?)
                && !base.try_exists()?
                && !base.with_extension("rs").try_exists()?
                && !base.with_extension("rt").try_exists()?,
            "conflicting prefix module"
        );
        let file = base.with_extension(if contracts { "rt" } else { "rs" });
        let mut text = String::new();
        if contracts {
            text.push_str(&format!(
                "#![dialect(Rust)]\nghost {{ from Rattle.{id}.specs.ByteMachine use AsciiRun }};\n"
            ));
        }
        text.push_str(&format!("use super::{};\n{}", self.backend, self.head));
        if contracts {
            text.push_str(&format!("ensures {{ AsciiRun {}.now result }} ", self.arg));
        }
        text.push_str(&self.selected);
        text.push('\n');
        fs::write(&file, &text)?;
        Ok(json!({"module":self.scope,"query":self.name,"backend":self.backend,
            "generated":file.strip_prefix(src)?,"sha256":digest_bytes(text.as_bytes()),
            "limit":"The fast-loop theorem needs a complete ASCII run. The dispatch and its selected backend must prove that obligation separately."}))
    }

    pub(super) fn verify(&self, copy: &Path, after: sites::Scanner, rows: &str) -> Result<()> {
        let child = self.child(copy).with_extension("rs");
        let parent = copy.join(&self.file);
        let module = syn::parse_file(&fs::read_to_string(&child)?)?;
        let source = syn::parse_file(&fs::read_to_string(&parent)?)?;
        let f = sites::find(&module, &self.name).context("missing projected prefix query")?;
        let target = backend(&source, &self.backend).context("missing prefix backend")?;
        let [stmt] = f.block.stmts.as_slice() else { anyhow::bail!("unexpected projected prefix body") };
        let call = forward(stmt, &self.arg).context("changed projected prefix call")?;
        ensure!(
            after.path == format!("{}::{MODULE}::{}", self.scope, self.name)
                && after.target == sites::at(&child, &f.sig.ident)
                && call == &self.backend
                && resolved(rows, &sites::at(&parent, &target.sig.ident), &sites::at(&child, call)),
            "changed prefix dispatch after projection"
        );
        Ok(())
    }
}
