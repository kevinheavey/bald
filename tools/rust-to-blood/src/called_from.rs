//! `Location::caller()` in functions with `#[track_caller]`.
//!
//! Blood has no such attribute. A function that asks where it was called from, or that calls such a
//! function, has one more parameter with the text of that place, which each call gives.
use crate::exprs::Cx;
use crate::tr::{R, Tr, no, quote};
use rustc_hir::def_id::DefId;
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::thir::{ExprKind, Thir};
use rustc_middle::ty;
use rustc_span::Span;
use std::rc::Rc;

/// The place that a function was called from, and the body that this is for: a closure in it has its own.
pub type Caller<'tcx> = Option<(String, Rc<Thir<'tcx>>)>;

impl<'tcx> Tr<'tcx> {
    /// Whether a function has a parameter for the place that it is called from.
    pub fn asks_caller(&self, def: DefId) -> bool {
        self.asks_caller_in(def, &mut Vec::new())
    }

    fn asks_caller_in(&self, def: DefId, seen: &mut Vec<DefId>) -> bool {
        let Some(id) = def.as_local().filter(|_| !seen.contains(&def)) else { return false };
        if !self.tracks_caller(def) || self.tcx.hir_maybe_body_owned_by(id).is_none() {
            return false;
        }
        seen.push(def);
        let Ok((thir, _)) = self.tcx.thir_body(id) else { return false };
        let thir = thir.borrow();
        thir.exprs.iter().any(|e| {
            matches!(e.ty.kind(), ty::FnDef(def, _)
                if self.is_location_caller(*def) || self.asks_caller_in(*def, seen))
        })
    }

    fn tracks_caller(&self, def: DefId) -> bool {
        self.tcx.codegen_fn_attrs(def).flags.contains(CodegenFnAttrFlags::TRACK_CALLER)
    }

    fn is_location_caller(&self, def: DefId) -> bool {
        !def.is_local() && self.path(def) == "std::panic::Location::<'a>::caller"
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The text of the place of a call in this body, as Rust tells it to what is called.
    pub fn called_from(&self, span: Span) -> R<String> {
        if let Some((text, body)) = &self.caller
            && Rc::ptr_eq(body, &self.thir)
        {
            return Ok(text.clone());
        }
        let tcx = self.tr.tcx;
        // A function that is no plain call here was not told. A closure in one is called from elsewhere.
        let body = |id: rustc_hir::def_id::LocalDefId| tcx.hir_span_with_body(tcx.local_def_id_to_hir_id(id));
        let around = tcx.hir_body_owners().filter(|&id| body(id).contains(span));
        let inner = around.min_by_key(|&id| body(id).hi() - body(id).lo());
        if inner.is_some_and(|id| !tcx.is_closure_like(id.to_def_id()) && self.tr.tracks_caller(id.to_def_id())) {
            return no(span, "`Location::caller` in a function value");
        }
        let mut named: Vec<_> = (self.thir.exprs.iter())
            .filter_map(|e| match (&e.kind, e.span.source_callsite() == span) {
                (ExprKind::Call { ty, fn_span, .. }, true) => match ty.kind() {
                    ty::FnDef(def, _) if self.tr.is_location_caller(*def) || self.tr.asks_caller(*def) => {
                        Some(*fn_span)
                    }
                    _ => None,
                },
                _ => None,
            })
            .collect();
        named.dedup();
        let [span] = named[..] else { return no(span, "the place of this call, which its function asks for") };
        let span = span.ctxt().outer_expn().expansion_cause().unwrap_or(span);
        let at = tcx.sess.source_map().lookup_char_pos(span.lo());
        let file = at.file.name.prefer_local_unconditionally().to_string();
        // Cargo names the files of a package from the workspace.
        let file = file.rfind("/crates/").or_else(|| file.rfind("/src/")).map_or(&*file, |i| &file[i + 1..]);
        Ok(quote(&format!("{file}:{}:{}", at.line, at.col.0 + 1)))
    }

    /// `Location::caller()`.
    pub fn location_call(&mut self, def: DefId, span: Span) -> R<Option<String>> {
        if !self.tr.is_location_caller(def) {
            return Ok(None);
        }
        self.called_from(span).map(Some)
    }
}
