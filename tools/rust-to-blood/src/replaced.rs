//! `HashMap::insert` on a map whose values hold references. Blood can't hand such a value back,
//! so only what the caller asks about it is written.
use crate::exprs::Cx;
use crate::pats::is_mut_ref as is_mut;
use crate::tr::{R, Tr, no};
use rustc_middle::thir::ExprId;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use rustc_span::def_id::DefId;
use std::collections::HashSet;

impl<'tcx> Tr<'tcx> {
    /// Whether there is a reference in a type, other than one to a text.
    fn holds_list(&self, t: Ty<'tcx>, seen: &mut HashSet<Ty<'tcx>>) -> bool {
        match t.kind() {
            ty::Ref(_, of, _) => !of.is_str(),
            ty::Tuple(ts) => ts.iter().any(|t| self.holds_list(t, seen)),
            ty::Array(t, _) => self.holds_list(*t, seen),
            ty::Adt(def, args) if def.did().is_local() => {
                seen.insert(t)
                    && def.all_fields().any(|f| {
                        let field = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                        !self.owned_list(*def, f) && self.holds_list(field, seen)
                    })
            }
            ty::Adt(_, args) => args.types().any(|t| self.holds_list(t, seen)),
            _ => false,
        }
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The arguments of such an `insert`, as Blood takes them.
    fn view_insert(&mut self, e: ExprId, span: Span) -> R<Option<Vec<String>>> {
        let Some((name, args)) = self.lookup_call(e) else { return Ok(None) };
        if name != "HashMap::insert" || !self.inserts_views(self.et(args[0]).peel_refs()) {
            return Ok(None);
        }
        let mut texts = self.operands(&args, |cx, i, e| match i {
            0 if is_mut(cx.et(e)) => cx.mut_place(e),
            0 => cx.place(e),
            _ => cx.val(e),
        })?;
        for (x, &e) in texts.iter_mut().zip(&args).skip(1) {
            let given = self.et(e);
            *x = self.to_keep(false, x, given, span)?;
            if given.is_ref() {
                *x = self.stored(x, given, span)?;
            }
        }
        Ok(Some(texts))
    }

    pub fn inserts_views(&self, map: Ty<'tcx>) -> bool {
        let ty::Adt(_, of) = map.kind() else { return false };
        self.tr.collection(map) == Some("HashMap") && self.tr.holds_list(of.type_at(1), &mut HashSet::new())
    }

    /// `map.insert(k, v);`
    pub fn only_put(&mut self, e: ExprId, span: Span) -> R<Option<String>> {
        let texts = self.view_insert(e, span)?;
        Ok(texts.map(|a| format!("std.Map.put(mut {})", a.join(", "))))
    }

    /// `map.insert(k, v).is_some()` and `.is_none()`
    pub fn put_over(&mut self, name: &str, args: &[ExprId], span: Span) -> R<Option<String>> {
        let none = name == "Option::is_none";
        if !none && name != "Option::is_some" {
            return Ok(None);
        }
        let texts = self.view_insert(self.borrowed_arg(args[0]), span)?;
        Ok(texts.map(|a| format!("{}rs.put_over(mut {})", if none { "!" } else { "" }, a.join(", "))))
    }

    /// Refuse an `insert` whose old value is used.
    pub fn old_value(&self, map: Ty<'tcx>, span: Span) -> R<()> {
        if self.inserts_views(map) { no(span, format!("the old value of an `insert` into `{map}`")) } else { Ok(()) }
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The crate's own `From` behind a conversion, if it returns a view that can't leave a Blood function.
    pub fn copying_from(
        &mut self,
        name: &str,
        args: &[ExprId],
        to: Ty<'tcx>,
        span: Span,
    ) -> R<Option<(DefId, ty::GenericArgsRef<'tcx>)>> {
        if !matches!(name, "From::from" | "Into::into") {
            return Ok(None);
        }
        let from = self.et(args[0]);
        if from == to {
            return Ok(None);
        }
        let tcx = self.tr.tcx;
        let of = tcx.get_diagnostic_item(rustc_span::sym::From).unwrap();
        let method = tcx.associated_items(of).in_definition_order().find(|i| i.is_fn()).unwrap().def_id;
        let Ok((def, args)) = self.resolve(method, tcx.mk_args(&[to.into(), from.into()]), span) else {
            return Ok(None);
        };
        Ok((def.is_local() && self.tr.copies_text(def)).then_some((def, args)))
    }
}
