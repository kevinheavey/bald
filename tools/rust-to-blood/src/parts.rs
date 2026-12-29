//! Values taken apart, where Blood does not let a part leave a variable that holds views.

use crate::exprs::Cx;
use crate::gaps::mentions;
use crate::tr::{R, field_name};
use rustc_hir::def_id::DefId;
use rustc_middle::thir::{ExprId, ExprKind};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

impl<'tcx> Cx<'_, 'tcx> {
    /// A function that is one expression and moves fields out of a parameter takes the whole apart:
    /// Blood moves no field with views out of a variable that stays.
    pub fn part_params(&mut self, lines: &mut [String], span: Span) -> R<()> {
        let [line] = lines else { return Ok(()) };
        for (name, t) in self.params.clone() {
            let ty::Adt(def, _) = t.kind() else { continue };
            if !def.is_struct()
                || !def.did().is_local()
                || !self.tr.holds_view(t)
                || self.tr.dropped(t) != crate::host::Dropped::Never
                || !line.contains(&format!("move {name}."))
            {
                continue;
            }
            let fields: Vec<_> = def.non_enum_variant().fields.iter().collect();
            let mut text = line.clone();
            let mut patterns = Vec::new();
            for field in fields {
                let field = field_name(field);
                let part = format!("move {name}.{field}");
                let ends = |at: usize| {
                    !text[at + part.len()..].starts_with(|c: char| c.is_alphanumeric() || "_.[".contains(c))
                };
                let Some(at) = text.match_indices(&part).map(|m| m.0).find(|&at| ends(at)) else {
                    patterns.push(format!("{field}: _"));
                    continue;
                };
                let other = self.fresh(&field);
                text.replace_range(at..at + part.len(), &format!("move {other}"));
                patterns.push(format!("{field}: {other}"));
            }
            // Only what is moved whole, and once.
            if mentions(&text, &name) {
                continue;
            }
            let shown = self.tr.ty(t, span)?;
            *line = format!("match move {name} {{\n{shown} {{ {} }} => {text}\n}}", patterns.join(", "));
        }
        Ok(())
    }

    /// What an arm found, as the value of the arm. Blood takes no `clone()` there of a
    /// `Copy` value with views: a tuple is written from its parts, a struct gets a name.
    pub fn handed(&mut self, v: &str, t: Ty<'tcx>, span: Span) -> R<String> {
        if self.tr.is_copy(t) && self.tr.holds_view(t) && self.is_path(v) {
            match t.kind() {
                ty::Tuple(ts) => {
                    let parts = (0..ts.len()).map(|i| format!("{v}.{i}")).collect::<Vec<_>>();
                    return Ok(format!("({})", parts.join(", ")));
                }
                ty::Adt(def, _) if def.did().is_local() => {
                    let shown = self.tr.ty(t, span)?;
                    return Ok(self.temp("kept", &shown, v));
                }
                _ => {}
            }
        }
        Ok(self.passed(v, t))
    }

    /// `match` on a parameter that holds views and is used only here, by its name: it moves.
    pub fn last_use(&self, e: ExprId, text: String) -> String {
        let ExprKind::VarRef { id } = self.thir[self.peel(e)].kind else { return text };
        let t = self.et(e);
        let given = self.params.iter().any(|(name, of)| *name == text && *of == t);
        let once =
            self.thir.exprs.iter().filter(|e| matches!(e.kind, ExprKind::VarRef { id: of } if of == id)).count() == 1;
        let whole = given && once && !t.is_ref() && !self.tr.is_copy(t) && self.tr.holds_view(t);
        if whole && !self.thir.exprs.iter().any(|e| matches!(e.kind, ExprKind::Loop { .. } | ExprKind::Closure(_))) {
            return format!("move {text}");
        }
        text
    }

    /// The list that a `&[T]` argument is made from, through `Deref`.
    pub fn listed_in(&self, e: ExprId) -> Ty<'tcx> {
        self.et(self.lent_from(e)).peel_refs()
    }

    pub fn lent_from(&self, e: ExprId) -> ExprId {
        let mut e = self.uncoerced(e);
        while let ExprKind::Call { fun, args, .. } = &self.thir[e].kind
            && matches!(*self.et(*fun).kind(), ty::FnDef(def, _) if self.is_deref(def))
        {
            e = self.uncoerced(args[0]);
        }
        e
    }

    fn is_deref(&self, def: DefId) -> bool {
        self.tr.path(def) == "std::ops::Deref::deref"
    }
}
