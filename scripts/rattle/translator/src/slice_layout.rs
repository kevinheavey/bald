//! Core's value-layout operations on a slice or str. Keep a function
//! call so the argument is evaluated exactly once, including for alignment.
//! A valid slice covers at most isize::MAX bytes, including for a ZST.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::{GenericArgument, PathArguments, Type, spanned::Spanned};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Operation {
    Bytes,
    Alignment,
    TextBytes,
    TextAlignment,
}

impl Operation {
    // These paths fit even unqualified size_of_val / align_of_val.
    // A helper lives at the crate root and is private to its descendants.
    fn helper(self) -> &'static str {
        match self {
            Self::Bytes => "__sz",
            Self::Alignment => "__al",
            Self::TextBytes => "__ts",
            Self::TextAlignment => "__ta",
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Bytes => "bytes",
            Self::Alignment => "alignment",
            Self::TextBytes => "text_bytes",
            Self::TextAlignment => "text_alignment",
        }
    }

    fn declaration(self) -> String {
        let (parameters, body) = match self {
            Self::Bytes => ("<T>(s: &[T])", "s.len() * ::core::mem::size_of::<T>()"),
            Self::Alignment => ("<T>(_: &[T])", "::core::mem::align_of::<T>()"),
            Self::TextBytes => ("(s: &str)", "s.len()"),
            Self::TextAlignment => ("(_: &str)", "::core::mem::align_of::<u8>()"),
        };
        format!("#[inline(always)] const fn {}{parameters} -> usize {{ {body} }}\n", self.helper())
    }

    fn callee(self, path: &str) -> Result<String> {
        let expr: syn::ExprPath = syn::parse_str(path)?;
        let mut call = format!("crate::{}", self.helper());
        let args = &expr.path.segments.last().context("missing layout operation")?.arguments;
        if args.is_none() {
            return Ok(call);
        }
        let PathArguments::AngleBracketed(args) = args else { bail!("unexpected layout path") };
        ensure!(args.args.len() == 1, "expected one layout type");
        match (self, args.args.first()) {
            (Self::Bytes | Self::Alignment, Some(GenericArgument::Type(Type::Slice(slice)))) => {
                call.push_str(&format!("::<{}>", &path[slice.elem.span().byte_range()]));
            }
            (Self::TextBytes | Self::TextAlignment, Some(GenericArgument::Type(Type::Path(ty))))
                if ty.path.is_ident("str") => {}
            (_, Some(GenericArgument::Type(Type::Infer(_)))) => {}
            _ => bail!("cannot recover the element type of this unsized layout argument"),
        }
        Ok(call)
    }
}

type Sites = BTreeMap<PathBuf, BTreeMap<usize, (usize, Operation)>>;

fn sites(src: &Path, evidence: &str) -> Result<Sites> {
    let mut result = Sites::new();
    for record in evidence.lines().filter_map(|s| s.strip_prefix("slice_layout\t")) {
        let fields = record.split('\t').collect::<Vec<_>>();
        let [name, kind, lo, hi] = fields.as_slice() else { bail!("unknown slice layout evidence") };
        let op = match (*name, *kind) {
            ("size_of_val", "slice") => Operation::Bytes,
            ("align_of_val", "slice") => Operation::Alignment,
            ("size_of_val", "str") => Operation::TextBytes,
            ("align_of_val", "str") => Operation::TextAlignment,
            _ => bail!("unknown slice operation"),
        };
        let (path, start) = crate::storage::at(src, lo)?;
        let (end_path, end) = crate::storage::at(src, hi)?;
        ensure!(path == end_path && start < end, "invalid layout callee");
        let previous = result.entry(path).or_default().insert(start, (end, op));
        ensure!(previous.is_none(), "ambiguous layout callee");
    }
    Ok(result)
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, evidence: &str) -> Result<Value> {
    let selected = sites(src, evidence)?;
    let other = r.discover_mode(id, p, src, !p.test)?;
    ensure!(!selected.is_empty() && sites(src, &other)? == selected, "layout queries differ under cfg(test)");
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    let operations: BTreeSet<_> = selected.values().flat_map(|sites| sites.values().map(|t| t.1)).collect();
    for file in files {
        let source = fs::read_to_string(file)?;
        for op in &operations {
            ensure!(!source.contains(op.helper()), "layout helper name collision: {}", op.helper());
        }
    }
    let mut calls = Vec::new();
    let mut fixed_width = true;
    for (path, spans) in selected {
        let mut code = fs::read_to_string(&path)?;
        let mut limit = code.len();
        for (lo, (hi, op)) in spans.into_iter().rev() {
            ensure!(hi <= limit, "overlapping layout calls");
            let path_text = code.get(lo..hi).context("invalid layout path")?;
            let mut replacement = op.callee(path_text)?;
            // Preserve columns for every following expression when the new
            // path fits. The only extra declarations go after the source.
            if path_text.is_ascii() && !path_text.contains(['\t', '\n', '\r']) && replacement.len() <= path_text.len() {
                replacement.extend(std::iter::repeat_n(' ', path_text.len() - replacement.len()));
            } else {
                fixed_width = false;
            }
            calls.push(json!({"file":path.strip_prefix(src)?,"byte":lo,"operation":op.name()}));
            code.replace_range(lo..hi, &replacement);
            limit = lo;
        }
        fs::write(path, code)?;
    }
    let mut helper = String::from("\n");
    for op in operations {
        helper.push_str(&op.declaration());
    }
    let lib = src.join("lib.rs");
    fs::write(&lib, fs::read_to_string(&lib)? + &helper)?;
    for test in [false, true] {
        r.check_lints(id, p, src, test).context("Rust rejected an unsized layout helper")?;
    }
    Ok(json!({"rule":"slice layout", "classification":"experimental", "sites":calls,
        "helper_sha256":digest_bytes(helper.as_bytes()), "fixed_width":fixed_width,
        "limit":"Core value layout on slices and str only. Retains the argument borrow. Byte count uses Rust's valid-slice size bound."}))
}

#[cfg(test)]
mod tests;
