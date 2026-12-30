//! `std::mem::discriminant`: the number of an enum's variant.
use crate::exprs::Cx;
use crate::tr::{R, field_name, no, variant_name};
use rustc_hir::def::CtorKind;
use rustc_middle::thir::ExprId;
use rustc_middle::ty;
use rustc_span::Span;

impl Cx<'_, '_> {
    /// Blood doesn't tell the number, so a `match` gives it.
    pub fn kind_number(&mut self, e: ExprId, span: Span) -> R<String> {
        let of = self.et(e).peel_refs();
        let ty::Adt(def, _) = of.kind() else { return no(span, format!("the discriminant of `{of}`")) };
        if !def.is_enum() || !def.did().is_local() {
            return no(span, format!("the discriminant of `{of}`"));
        }
        let x = self.place(e)?;
        let arms: Vec<_> = def
            .variants()
            .iter()
            .enumerate()
            .map(|(i, v)| {
                let names: Vec<_> = v.fields.iter().map(|f| format!("{}: _", field_name(f))).collect();
                let fields = match v.ctor_kind() {
                    Some(CtorKind::Const) => String::new(),
                    Some(CtorKind::Fn) => format!("({})", vec!["_"; v.fields.len()].join(", ")),
                    None => format!(" {{ {} }}", names.join(", ")),
                };
                format!("    .{}{fields} => {i}", variant_name(v))
            })
            .collect();
        Ok(self.temp("kind", "u64", &format!("match {x} {{\n{}\n}}", arms.join("\n"))))
    }
}
