//! `bald_parallel_write::SeededOnce`, a cell that is filled once and keeps what fills it in the same
//! memory until then.
//!
//! The one seed there is, is the storage of the link. Blood names no arena, so the seed is not
//! kept, and the cell is one like any other.
use crate::exprs::Cx;
use crate::tr::{R, Tr, no};
use rustc_hir::def_id::DefId;
use rustc_middle::thir::ExprId;
use rustc_middle::ty::{self, GenericArgsRef, Ty};
use rustc_span::Span;

const SEEDED: &str = "bald_parallel_write::SeededOnce";

impl<'tcx> Tr<'tcx> {
    /// `T` of a `SeededOnce<&LinkStorage, T>`.
    pub fn seeded_of(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let ty::Adt(def, args) = t.kind() else { return None };
        if !def.did().is_local() || self.full_path(def.did()) != SEEDED {
            return None;
        }
        let seed = args.type_at(0);
        let storage = seed.is_ref()
            && (seed.peel_refs().ty_adt_def())
                .is_some_and(|s| self.full_path(s.did()) == "bald_input_storage::LinkStorage");
        storage.then(|| args.type_at(1))
    }

    /// Whether this function gives what such a cell holds.
    pub fn lends_seeded(&self, def: DefId) -> bool {
        self.tcx.opt_item_name(def).is_some_and(|n| matches!(n.as_str(), "get" | "get_or_init"))
            && self.tcx.inherent_impl_of_assoc(def).is_some_and(|of| {
                let of = self.tcx.type_of(of).instantiate_identity().skip_norm_wip().ty_adt_def();
                of.is_some_and(|of| of.did().is_local() && self.full_path(of.did()) == SEEDED)
            })
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    pub fn seeded_call(
        &mut self,
        def: DefId,
        generic: GenericArgsRef<'tcx>,
        args: &[ExprId],
        span: Span,
    ) -> R<Option<String>> {
        let Some(of) = self.tr.tcx.inherent_impl_of_assoc(def) else { return Ok(None) };
        let of = self.tr.tcx.type_of(of).instantiate(self.tr.tcx, generic).skip_norm_wip();
        let Some(inner) = self.tr.seeded_of(self.mono(of)) else { return Ok(None) };
        self.tr.translated.insert(def.expect_local());
        // A look gives a copy, which has references of its own.
        if !self.tr.is_record(inner) {
            return no(span, format!("a `SeededOnce` of a `{inner}`"));
        }
        let method = self.tr.tcx.item_name(def);
        if method.as_str() != "new" && !self.open_cells.is_empty() {
            return no(span, "a `SeededOnce` beside a cell that is a variable");
        }
        match method.as_str() {
            "new" if !self.effects(args[0]) => self.boxed_once_call("new", &[], inner, span),
            "get" => {
                let cell = self.cell_place(args[0], span)?;
                let held = self.take_held(&cell, inner, false, false, span)?;
                self.copy_out(&held, inner, span).map(Some)
            }
            "get_or_init" => {
                let clo = self.closure_of(args[1])?;
                let storage = self.closure_sig(&clo, span)?.0[0];
                let cell = self.cell_place(args[0], span)?;
                let seed = self.fresh("seed");
                self.fixed.insert(seed.clone());
                let value = self.fill_and_look(&cell, inner, span, |cx| {
                    // The cell gets a copy of what the storage keeps, so a loop around has it once.
                    let around: Vec<bool> = cx.loops.iter_mut().map(|l| std::mem::take(&mut l.collects)).collect();
                    let outer = std::mem::replace(&mut cx.seeding, true);
                    let made = cx.buffer(|cx| cx.apply(&clo, vec![(seed.clone(), storage)], span));
                    cx.seeding = outer;
                    cx.loops.iter_mut().zip(around).for_each(|(l, collects)| l.collects = collects);
                    let (mut lines, value) = made?;
                    // Only the arena, which has no name, may be asked for something.
                    let mut names = vec![seed.clone()];
                    lines.retain(|line| {
                        let other = line.strip_suffix(&format!(" = {seed}")).and_then(|l| l.strip_prefix("let "));
                        names.extend(other.and_then(|l| l.split(':').next()).map(str::to_owned));
                        other.is_none()
                    });
                    let named = |text: &String| {
                        crate::once::words(text).any(|w| names.iter().any(|n| w.split('.').next() == Some(n)))
                    };
                    if lines.iter().any(named) || named(&value) {
                        return no(span, "a `SeededOnce` whose value takes more from the storage than memory");
                    }
                    cx.out.extend(lines);
                    Ok(value)
                })?;
                Ok(Some(value))
            }
            _ => no(span, format!("`{method}` of a `SeededOnce`")),
        }
    }
}
