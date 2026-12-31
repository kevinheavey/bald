//! Only an adjacent, unobserved raw-slice handoff can use the pair
//! representation. Keep the declaration, argument and final consumer.
use anyhow::{Result, ensure};
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};
use syn::{spanned::Spanned, visit::Visit};

const RETYPE: &str = r#"
    #[inline(always)]
    #[expect(unused_unsafe, reason = "Rattle requires unsafe for Vec::into_parts")]
    pub(super) fn __ib<T>(b: crate::__rtalloc::boxed::Box<[T]>) -> (*mut T, usize) {
        let (data, len, _) = unsafe { b.into_vec().into_parts() };
        (data.as_ptr(), len)
    }
    #[inline(always)]
    pub(super) fn _bc<A, B>(parts: (*mut A, usize)) -> (*mut B, usize) {
        (parts.0 as *mut B, parts.1)
    }
"#;
const DECAY: &str = r#"
    #[inline(always)]
    pub(super) unsafe fn __rp<T>(data: *mut T, len: usize) -> (*mut T, usize) {
        let values = unsafe { crate::__rt_wide_core::slice::from_raw_parts_mut(data, len) };
        (values.as_mut_ptr(), len)
    }
"#;

pub(super) fn helpers(ops: &BTreeSet<&str>, result: &mut String) {
    let cast = ops.contains("__ib");
    let borrow = ops.contains("__rp");
    if cast {
        result.push_str("\nuse self::__rt_wide::{__ib, _bc};\n");
    }
    if borrow {
        result.push_str("\nextern crate core as __rt_wide_core;\nuse self::__rt_wide::__rp;\n");
    }
    if cast || borrow {
        result.push_str("mod __rt_wide {\n");
        if cast {
            result.push_str(RETYPE);
        }
        if borrow {
            result.push_str(DECAY);
        }
        result.push_str("}\n");
    }
}

#[derive(Default)]
pub(super) struct Syntax {
    casts: BTreeMap<usize, (usize, String)>,
    types: BTreeMap<usize, (usize, Range<usize>)>,
}

fn wide(ty: &syn::Type) -> bool {
    matches!(ty, syn::Type::Ptr(pointer) if pointer.mutability.is_some()
        && matches!(pointer.elem.as_ref(), syn::Type::Slice(_)))
}

impl<'a> Visit<'a> for Syntax {
    fn visit_block(&mut self, block: &'a syn::Block) {
        for pair in block.stmts.windows(2) {
            if let syn::Stmt::Local(decl) = &pair[0]
                && decl.attrs.is_empty()
                && let syn::Pat::Type(pat) = &decl.pat
                && wide(&pat.ty)
            {
                let span = pat.ty.span().byte_range();
                self.types.insert(span.start, (span.end, pair[1].span().byte_range()));
            }
        }
        syn::visit::visit_block(self, block);
    }

    fn visit_expr_cast(&mut self, cast: &'a syn::ExprCast) {
        if cast.attrs.is_empty()
            && wide(&cast.ty)
            && let syn::Expr::Path(path) = cast.expr.as_ref()
            && path.attrs.is_empty()
            && path.qself.is_none()
            && let Some(name) = path.path.get_ident()
        {
            let span = cast.span().byte_range();
            self.casts.insert(span.start, (span.end, name.to_string()));
        }
        syn::visit::visit_expr_cast(self, cast);
    }
}

impl Syntax {
    pub(super) fn cast(&self, start: usize, end: usize) -> Result<String> {
        let Some((hi, name)) = self.casts.get(&start) else { anyhow::bail!("expected a direct raw slice cast") };
        ensure!(*hi == end, "ambiguous raw slice cast");
        Ok(format!("crate::_bc({name})"))
    }

    pub(super) fn annotation(&self, start: usize, end: usize, consumer: usize) -> Result<()> {
        ensure!(
            self.types.get(&start).is_some_and(|(hi, next)| *hi == end && next.contains(&consumer)),
            "typed slice pointer requires an adjacent consumer"
        );
        Ok(())
    }
}
