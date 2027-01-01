//! The count and next methods need a statement about the number of
//! bytes consumed, even for a non-scalar or truncated prefix. Keep the
//! returned size and every branch of the reader. For the unsigned upper
//! selection, use the same core operation in primitive method form.
use super::{
    Plan, Sites,
    render::MODULE,
    syntax::{init, name, parameter, same},
};
use crate::{checked_edits::Edits, graph::Package, resolve::Resolver};
use anyhow::{Context, Result, ensure};
use std::{collections::BTreeMap, fs, path::Path};
use syn::{Expr, ItemFn, Pat, Stmt, spanned::Spanned};

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Observation {
    view: usize,
    maximum: usize,
    member: bool,
    imported_char: bool,
}

impl Observation {
    pub fn read(file: &Path, caller: usize, rows: &str) -> Result<Option<Self>> {
        let prefix = format!("byte_width\t{}:{caller}\t", file.display());
        let mut choices = rows.lines().filter_map(|row| row.strip_prefix(&prefix));
        let Some(row) = choices.next() else { return Ok(None) };
        ensure!(choices.next().is_none(), "ambiguous byte width");
        let parts = row.split('\t').collect::<Vec<_>>();
        let [view, maximum, mode, constructor] = parts.as_slice() else { anyhow::bail!("invalid byte width evidence") };
        let path = format!("{}:", file.display());
        let at = |s: &str| -> Result<usize> { Ok(s.strip_prefix(&path).context("nonlocal byte width")?.parse()?) };
        ensure!(
            matches!(*mode, "free" | "member") && matches!(*constructor, "free" | "member"),
            "unknown byte width operation"
        );
        Ok(Some(Self {
            view: at(view)?,
            maximum: at(maximum)?,
            member: *mode == "member",
            imported_char: *constructor == "free",
        }))
    }
}

pub(super) struct Routine {
    original: String,
    rust: String,
    ident: usize,
    body: usize,
    pub name: String,
    generic: String,
    pub arg: String,
}

pub(super) struct Reader {
    primary: Routine,
    pub replacement: Option<super::replacement::Replacement>,
    pub stream: Option<super::stream::Stream>,
    imported_char: bool,
    view: usize,
    maximum: usize,
}

// Permit only ordinary inline public functions with the standard generic
// byte view. Keep their documentation attached to the public re-export.
impl Routine {
    pub(super) fn parse(text: &str, f: &ItemFn, output: &str) -> Result<Option<Self>> {
        let Some(arg) = f.sig.inputs.first().and_then(parameter) else { return Ok(None) };
        let Some(ty) = f.sig.generics.type_params().next() else { return Ok(None) };
        let generic = ty.ident.to_string();
        let name = f.sig.ident.to_string();
        let mut attrs = f.attrs.iter().skip_while(|a| a.path().is_ident("doc"));
        let Some(attr) = attrs.next() else { return Ok(None) };
        let begin = attr.span().byte_range().start;
        let body = f.block.brace_token.span.open().byte_range().start;
        if attrs.next().is_some()
            || !same(
                &text[begin..body],
                &format!("#[inline] pub fn {name}<{generic}: AsRef<[u8]>>({arg}:{generic})->({output},usize)"),
            )?
        {
            return Ok(None);
        }
        let original = text[begin..f.span().byte_range().end].to_owned();
        let ident = f.sig.ident.span().byte_range().start - begin;
        Ok(Some(Self { rust: original.clone(), original, ident, body: body - begin, name, generic, arg }))
    }

    pub fn emit(&self, out: &mut String, contracts: bool, spelling: bool) {
        let (decl, body) = self.rust.split_at(self.body);
        out.push_str(decl);
        if contracts {
            let Self { generic, arg, .. } = self;
            let exact = if spelling { " × Written bytes result.0 result.1" } else { "" };
            out.push_str(&format!(
                "ensures {{ (bytes : List ℕ) × {generic}-AsSlice.as_ref_gives {arg} bytes × Width bytes result.1{exact} }} "
            ));
        }
        out.push_str(body);
        out.push('\n');
    }

    pub fn export(&self, edits: &mut Edits, src: &Path, file: &Path, code: &str) -> Result<()> {
        ensure!(code.matches(&self.original).count() == 1, "ambiguous or stale byte reader");
        let begin = code.find(&self.original).unwrap();
        let mut use_item = format!("pub use self::{MODULE}::{};", self.name);
        use_item.push_str(&"\n".repeat(self.original.matches('\n').count()));
        edits.push(src, file, begin..begin + self.original.len(), use_item, &self.name, "byte consumption contract")
    }
}

pub(super) type Names = BTreeMap<&'static str, String>;

// The DFA slice, header, step, increments and scalar branch have already
// been recognized. Inspect the remaining return paths and reject an extra
// statement, direction change or operator with different ownership.
pub(super) fn recognize(
    text: &str,
    tree: &syn::File,
    f: &ItemFn,
    sites: &Sites,
    rows: &str,
    names: &mut Names,
) -> Result<Option<Reader>> {
    let Some(observation) = &sites.width else { return Ok(None) };
    if observation.member {
        return Ok(None);
    }
    let Some(mut primary) = Routine::parse(text, f, "Option<char>")? else { return Ok(None) };
    let [Stmt::Local(view), Stmt::Expr(Expr::Match(first), None), _, Stmt::Expr(Expr::While(w), _), last] =
        f.block.stmts.as_slice()
    else {
        return Ok(None);
    };
    let [_, ascii, _] = first.arms.as_slice() else { return Ok(None) };
    let Pat::TupleStruct(tag) = &ascii.pat else { return Ok(None) };
    let Some(Pat::Reference(b)) = tag.elems.first() else { return Ok(None) };
    let Some(b) = name(&b.pat) else { return Ok(None) };
    let Some(Expr::MethodCall(method)) = init(view) else { return Ok(None) };
    let Some(Stmt::Expr(Expr::If(branch), _)) = w.body.stmts.last() else { return Ok(None) };
    let Some((_, reject)) = &branch.else_branch else { return Ok(None) };
    let Expr::If(reject) = &**reject else { return Ok(None) };
    let [Stmt::Expr(Expr::Return(ret), _)] = reject.then_branch.stmts.as_slice() else { return Ok(None) };
    let Some(Expr::Tuple(pair)) = ret.expr.as_deref() else { return Ok(None) };
    let Some(Expr::Call(maximum)) = pair.elems.last() else { return Ok(None) };
    let Some(other) = maximum.args.last() else { return Ok(None) };
    let buffer = &names["buffer"];
    let arg = &primary.arg;
    let index = &names["index"];
    let ch = &names["ch"];
    if method.method.span().byte_range().start != observation.view
        || maximum.func.span().byte_range().start != observation.maximum
        || !same(&text[view.span().byte_range()], &format!("let {buffer} = {arg}.as_ref();"))?
        || !same(
            &text[first.span().byte_range()],
            &format!(
                "match {buffer}.first() {{
            None => return (None,0), Some(&{b}) if {b} <= 127 => return (Some({b} as char),1), _ => {{}}
        }}"
            ),
        )?
        || !same(&text[branch.then_branch.stmts[1].span().byte_range()], &format!("return (Some({ch}),{index});"))?
        || !same(
            &text[reject.then_branch.span().byte_range()],
            &format!("{{ return (None,cmp::max(1,{index}.saturating_sub(1))); }}"),
        )?
        || !same(&text[last.span().byte_range()], &format!("(None,{index})"))?
    {
        return Ok(None);
    }
    let start = f.span().byte_range().end - primary.original.len();
    let from = observation.maximum - start;
    let to = other.span().byte_range().start - start;
    width_method(&mut primary.rust, from, to)?;
    let replacement = super::replacement::recognize(text, tree, names, sites.caller)?;
    let stream = if let Some(fallback) = &replacement {
        super::stream::recognize(text, tree, &sites.file, rows, fallback, names)?
    } else {
        None
    };
    Ok(Some(Reader {
        primary,
        replacement,
        stream,
        imported_char: observation.imported_char,
        view: observation.view - start,
        maximum: from + "1usize.".len(),
    }))
}

// Only after checking the exact call shape and the primitive operation
// chosen by rustc. The second argument and closing delimiter stay in place.
pub(super) fn width_method(text: &mut String, from: usize, to: usize) -> Result<()> {
    ensure!(!text[from..to].contains('/'), "comment in unsigned maximum");
    text.replace_range(from..to, "1usize.max(");
    Ok(())
}

impl Reader {
    pub fn emit(&self, out: &mut String, id: &str, names: &Names, contracts: bool, spelling: bool) {
        if contracts {
            let claim = if spelling { "Width, Written" } else { "Width" };
            out.push_str(&format!("ghost {{ from Rattle.{id}.specs.ByteMachine use {claim} }};\n"));
        }
        out.push_str(&format!("use super::{};\n", names["fail"]));
        if self.imported_char {
            out.push_str("use super::char;\n");
        }
        self.primary.emit(out, contracts, spelling);
        if let Some(fallback) = &self.replacement {
            fallback.routine.emit(out, contracts, false);
        }
        if let Some(stream) = &self.stream {
            stream.emit(out, id, names, contracts);
        }
    }

    pub fn exports(&self, edits: &mut Edits, src: &Path, file: &Path, code: &str) -> Result<()> {
        self.primary.export(edits, src, file, code)?;
        if let Some(fallback) = &self.replacement {
            fallback.routine.export(edits, src, file, code)?;
        }
        if let Some(stream) = &self.stream {
            stream.consume(edits, src, file, code, &self.primary.name)?;
        }
        Ok(())
    }

    pub fn check_calls(&self, path: &Path, rows: &str) -> Result<()> {
        if let Some(fallback) = &self.replacement {
            fallback.verify(path, rows, None)?;
        }
        if let Some(stream) = &self.stream {
            stream.verify(path, rows, None, None)?;
        }
        Ok(())
    }

    // Compile the exact source to be published, excluding just ghost
    // clauses. In both configurations the new call must resolve to core
    // Ord::max over usize, with the same byte view and scalar constructor.
    pub fn verify(
        &self,
        plan: &Plan,
        src: &Path,
        id: &str,
        p: &Package,
        r: &Resolver<'_>,
    ) -> Result<Option<super::valid_text::Checked>> {
        let tmp = tempfile::tempdir()?;
        let copy = tmp.path().join("src");
        crate::emit::copy(src, &copy)?;
        let (file, code) = plan.project(src, &copy, id)?;
        let start = code.find(&self.primary.rust).context("missing width reader")?;
        let mut modes = Vec::new();
        for test in [false, true] {
            let rows = r.discover_mode(id, p, &copy, test)?;
            let observed = super::sites(&copy, &rows)?.context("lost projected byte decoder")?;
            if let Some(validation) = &plan.language {
                validation.verify(plan, src, &copy, &file, &rows)?;
            }
            if let Some(casts) = &plan.casts {
                casts.verify(plan, &copy, &file, &rows)?;
            }
            let expected = Observation {
                view: start + self.view,
                maximum: start + self.maximum,
                member: true,
                imported_char: self.imported_char,
            };
            ensure!(
                observed.file == file && observed.width == Some(expected),
                "changed reader operations after projection"
            );
            if let Some(fallback) = &self.replacement {
                let base = start + self.primary.ident;
                let moved =
                    code.find(&fallback.routine.rust).context("missing fallback reader")? + fallback.routine.ident;
                fallback.verify(&file, &rows, Some((base, moved)))?;
                if let Some(stream) = &self.stream {
                    stream.verify(&file, &rows, Some((&code, base, moved)), plan.prefix.as_ref())?;
                }
            }
            modes.push(rows);
        }
        super::valid_text::prepare(plan, (src, &copy), &file, id, p, r, &modes)
    }
}

impl Plan {
    // The compiler recheck and optimized differential tests must see
    // exactly the same projection. The dialect and clauses have no
    // runtime implementation of their own.
    pub(super) fn project(&self, src: &Path, copy: &Path, id: &str) -> Result<(std::path::PathBuf, String)> {
        let module = copy.join(self.module.replace("::", "/"));
        fs::create_dir_all(&module)?;
        let file = module.join(format!("{MODULE}.rs"));
        ensure!(!file.try_exists()?, "reader module collision");
        let code = self.module(id, false)?;
        let edits = self.edits(src)?;
        fs::write(&file, &code)?;
        edits.write(copy)?;
        if let Some(prefix) = &self.prefix {
            prefix.project(copy, id, false)?;
        }
        if let Some(validated) = &self.valid_text {
            validated.project(copy, false)?;
        }
        Ok((file, code))
    }
}
