use anyhow::{Context, Result, ensure};
use std::{collections::BTreeMap, ops::Range};
use syn::{Expr, Type, spanned::Spanned, visit::Visit};

#[derive(Default)]
pub(super) struct Syntax {
    // Map a whole editable, unexpanded expression to the single operand
    // which survives the edit. In particular a macro argument is opaque.
    spans: BTreeMap<usize, (usize, &'static str, Range<usize>)>,
}

impl Syntax {
    fn keep(&mut self, node: &impl Spanned, op: &'static str, sub: &impl Spanned) {
        let range = node.span().byte_range();
        self.spans.insert(range.start, (range.end, op, sub.span().byte_range()));
    }

    pub(super) fn edit(&self, text: &str, span: Range<usize>, op: &str) -> Result<String> {
        let (end, kind, sub) = self.spans.get(&span.start).context("uneditable raw slice use")?;
        ensure!(*end == span.end, "raw slice operation has additional syntax");
        let before = text.get(span).context("invalid slice parameter span")?;
        ensure!(
            !before.contains(['!', '#', '\r', '\n']) && !before.contains("/*"),
            "macro, attribute or multiline slice use"
        );
        let operand = text.get(sub.clone()).context("invalid slice operand span")?;
        Ok(match (*kind, op) {
            ("decl", "decl") => format!("crate::__RawSlice<{operand}>"),
            ("cast", "call") => format!("crate::__take_slice({operand})"),
            ("cast", "data") => format!("{operand}.0"),
            ("len", "len") => format!("crate::__read_len({operand})"),
            _ => anyhow::bail!("inconsistent raw slice syntax"),
        })
    }
}

impl<'a> Visit<'a> for Syntax {
    fn visit_signature(&mut self, s: &'a syn::Signature) {
        if s.unsafety.is_some() && s.abi.is_none() && s.asyncness.is_none() && s.constness.is_none() {
            for arg in &s.inputs {
                if let syn::FnArg::Typed(p) = arg
                    && p.attrs.is_empty()
                    && let Type::Ptr(ptr) = &*p.ty
                    && ptr.const_token.is_some()
                    && let Type::Slice(slice) = &*ptr.elem
                {
                    self.keep(ptr, "decl", &slice.elem);
                }
            }
        }
        syn::visit::visit_signature(self, s);
    }

    fn visit_expr_cast(&mut self, e: &'a syn::ExprCast) {
        if e.attrs.is_empty() {
            self.keep(e, "cast", &e.expr);
        }
        syn::visit::visit_expr_cast(self, e);
    }

    fn visit_expr_method_call(&mut self, e: &'a syn::ExprMethodCall) {
        if e.attrs.is_empty()
            && e.args.is_empty()
            && e.method == "len"
            && let Expr::Paren(p) = &*e.receiver
            && let Expr::Unary(u) = (match &*p.expr {
                Expr::Reference(r) if r.mutability.is_none() => &*r.expr,
                other => other,
            })
            && matches!(u.op, syn::UnOp::Deref(_))
            && let Expr::Path(path) = &*u.expr
            && path.path.get_ident().is_some()
        {
            self.keep(e, "len", path);
        }
        syn::visit::visit_expr_method_call(self, e);
    }
}
