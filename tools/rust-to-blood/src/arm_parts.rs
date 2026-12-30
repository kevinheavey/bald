//! What an arm finds in an enum, in a function whose result has references inside. Blood ties a view of that
//! to the variable of the arm, but what a function returns to what the function is lent.
use crate::exprs::{Cx, is_name};
use crate::pats::Tested;
use crate::tr::{FnOut, R, variant_name};
use rustc_hir::def::CtorKind;
use rustc_middle::thir::{Pat, PatKind};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use std::collections::BTreeSet;

/// Whether this is a type of the crates that are translated.
pub fn is_local(t: Ty<'_>) -> bool {
    matches!(t.kind(), ty::Adt(def, _) if def.did().is_local())
}

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether the result can keep a reference to a part of an enum beside something else, or in a list.
    pub fn result_keeps(&self) -> bool {
        let Some(t) = self.output() else { return false };
        let struct_ = |t: Ty<'tcx>| t.is_ref() && t.peel_refs().is_adt();
        t.walk().filter_map(|part| part.as_type()).any(|t| match t.kind() {
            ty::Tuple(ts) => ts.iter().any(|t| struct_(t) && is_local(t.peel_refs())),
            _ => ["Vec", "HashSet"].iter().any(|n| self.tr.adt_is(t, n)) && crate::models::generic_first(t).is_ref(),
        })
    }

    /// Whether the function is lent a list of references to add to.
    pub fn adds_references(&self) -> bool {
        self.params.iter().any(|(_, t)| {
            let of = t.peel_refs();
            t.ref_mutability() == Some(ty::Mutability::Mut)
                && self.tr.adt_is(of, "Vec")
                && crate::models::generic_first(of).is_ref()
        })
    }

    /// Whether the arms of such a function bind references to parts of a local enum.
    pub fn finds_parts<'p>(&self, t: Ty<'tcx>, mut pats: impl Iterator<Item = &'p Pat<'tcx>>) -> bool
    where
        'tcx: 'p,
    {
        let of = t.peel_refs();
        let part = |pat: &Pat<'tcx>| self.found_part(pat).is_some();
        of.is_enum() && is_local(of) && !self.tr.is_copy(of) && self.result_keeps() && pats.any(part)
    }

    /// The parts of a pattern for a variant that are references by themselves.
    fn found_part<'p>(&self, mut pat: &'p Pat<'tcx>) -> Option<(&'p Pat<'tcx>, Vec<usize>)> {
        while let PatKind::Deref { subpattern, .. } = &pat.kind {
            pat = subpattern;
        }
        let PatKind::Variant { subpatterns, .. } = &pat.kind else { return None };
        let mut parts = Vec::new();
        for sub in subpatterns {
            match &sub.pattern.kind {
                PatKind::Wild => {}
                PatKind::Binding { subpattern: None, ty, .. } if self.mono(*ty).is_ref() => {
                    parts.push(sub.field.as_usize());
                }
                _ => return None,
            }
        }
        (!parts.is_empty()).then_some((pat, parts))
    }

    /// The statements that give the variables of an arm such views of `whole`; the pattern then binds nothing.
    pub fn found_by_function(
        &mut self,
        pat: &Pat<'tcx>,
        t: Ty<'tcx>,
        whole: &str,
        tested: &mut Tested<'tcx>,
        span: Span,
    ) -> R<Vec<String>> {
        if !is_name(whole) || !tested.conds.is_empty() || !self.finds_parts(t, std::iter::once(pat)) {
            return Ok(Vec::new());
        }
        let Some((pat, parts)) = self.found_part(pat) else { return Ok(Vec::new()) };
        let (ty::Adt(def, args), PatKind::Variant { variant_index, .. }) = (t.peel_refs().kind(), &pat.kind) else {
            return Ok(Vec::new());
        };
        let variant = def.variant(*variant_index);
        if tested.binds.len() != parts.len() || variant.ctor_kind() != Some(CtorKind::Fn) {
            return Ok(Vec::new());
        }
        let (from, short, name) =
            (self.tr.ty(t.peel_refs(), span)?, self.tr.short(t.peel_refs()), variant_name(variant));
        let mut lines = Vec::new();
        let mut own = Vec::new();
        for (&part, (_, var, of, _)) in parts.iter().zip(&tested.binds) {
            let field = variant.fields[rustc_abi::FieldIdx::from_usize(part)].ty(self.tr.tcx, args);
            let field = self.tr.tcx.normalize_erasing_regions(self.tr.env(), field);
            // A reference that is in the enum already needs none of this.
            if field.is_ref() || of.peel_refs() != field {
                return Ok(Vec::new());
            }
            let shown = self.tr.ty(field, span)?;
            let list: Vec<_> = (0..variant.fields.len()).map(|i| if i == part { "part" } else { "_" }).collect();
            let list = list.join(", ");
            let given = self.tr.helper(
                format!("{from} lends {name} {part}"),
                format!("{short}_lent_{name}_{part}").to_lowercase(),
                |_, helper| {
                    Ok(FnOut {
                        name: helper.to_owned(),
                        head: format!("fn {helper}(whole: {from})"),
                        result: format!(" -> view {shown} from {{ whole }}"),
                        body: format!(
                            "{{\nmatch whole {{\n.{name}({list}) => part\n_ => rs.unreachable<view {shown}>()\n}}\n}}"
                        ),
                        calls: BTreeSet::new(),
                        needs: BTreeSet::new(),
                    })
                },
            )?;
            lines.push((var.clone(), format!("let {var}: view {shown} = {given}({whole})")));
            own.push(given);
        }
        self.calls.extend(own);
        tested.text = format!(".{name}({})", vec!["_"; variant.fields.len()].join(", "));
        for (var, _) in &lines {
            self.see_view(var);
        }
        Ok(lines.into_iter().map(|(_, line)| line).collect())
    }
}
