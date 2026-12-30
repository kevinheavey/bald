//! `rustc_demangle`, which Blood's `std` doesn't have: see `runtime/demangle.blood`.
use crate::exprs::Cx;
use crate::fmt::Spec;
use crate::tr::{R, Tr, no};
use rustc_middle::thir::ExprId;
use rustc_middle::ty::Ty;
use rustc_span::Span;

pub fn demangle_type(path: &str) -> Option<&'static str> {
    Some(match path {
        "rustc_demangle::Demangle" => "rs.Demangle",
        "rustc_demangle::TryDemangleError" => "()",
        _ => return None,
    })
}

impl Tr<'_> {
    /// Whether the package needs that runtime.
    pub fn demangles(&self) -> bool {
        self.fns.iter().any(|f| {
            [&f.head, &f.result, &f.body]
                .iter()
                .any(|text| text.contains("rs.Demangle") || text.contains("rs.try_demangle"))
        })
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    pub fn demangle_call(&mut self, path: &str, args: &[ExprId], span: Span) -> R<String> {
        if path != "rustc_demangle::try_demangle" {
            return no(span, format!("`{path}`"));
        }
        let name = self.view(args[0])?;
        Ok(format!("rs.try_demangle({name})"))
    }

    /// The text of `{:#}`, the only form that Bald prints: without the hash.
    pub fn demangled_text(&self, x: &str, t: Ty<'tcx>, spec: &Spec) -> Option<String> {
        (self.tr.adt_is(t, "Demangle") && spec.only_alternate()).then(|| format!("{x}.shown"))
    }
}
