//! A private constant may select a native function for this target.
//! Rattle's address for an imported function can differ from its C
//! address. Require every use to call through the pointer unchanged.
//! Visit const bodies too, so another constant can't leak an address.
use super::{DefKind, TyCtxt, TypeckResults, hir, hir::def_id::DefId, ty};
use std::collections::{BTreeSet, HashMap};
use ty::adjustment::{Adjust, PointerCoercion};

#[derive(Default)]
struct Sites {
    import: Option<DefId>,
    calls: usize,
    escapes: bool,
}

#[derive(Default)]
pub(super) struct Callees(HashMap<DefId, Sites>);

impl Callees {
    pub(super) fn initializer<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        ck: &TypeckResults<'tcx>,
        import: DefId,
        e: &hir::Expr<'tcx>,
    ) -> Option<()> {
        let owner = e.hir_id.owner.def_id;
        let id = owner.to_def_id();
        if tcx.def_kind(id) != DefKind::Const
            || tcx.def_kind(tcx.parent(id)) != DefKind::Mod
            || tcx.generics_of(id).count() != 0
            || !matches!(tcx.visibility(id),ty::Visibility::Restricted(m) if m.to_def_id()==tcx.parent(id))
            || tcx.hir_body_owned_by(owner).value.hir_id != e.hir_id
            || !matches!(ck.expr_adjustments(e),[a] if matches!(a.kind,Adjust::Pointer(PointerCoercion::ReifyFnPointer(_))))
        {
            return None;
        }
        let ptr = tcx.type_of(id).instantiate_identity().skip_norm_wip();
        if ck.expr_ty_adjusted(e) != ptr
            || !matches!(ptr.kind(), ty::FnPtr(..))
            || ptr.fn_sig(tcx) != tcx.fn_sig(import).instantiate_identity().skip_norm_wip()
        {
            return None;
        }
        let sites = self.0.entry(id).or_default();
        if sites.import.replace(import).is_some() {
            sites.escapes = true;
            return None;
        }
        Some(())
    }

    pub(super) fn reference(&mut self, id: DefId, direct: bool) {
        let sites = self.0.entry(id).or_default();
        if direct {
            sites.calls += 1;
        } else {
            sites.escapes = true;
        }
    }

    pub(super) fn finish(self, tcx: TyCtxt<'_>, result: &mut BTreeSet<String>) {
        let mut paths = BTreeSet::new();
        for (alias, sites) in self.0 {
            let Some(import) = sites.import else { continue };
            let path = tcx.def_path_str(alias);
            let symbol = tcx.item_name(import);
            if !paths.insert(path.clone()) {
                result.insert(format!("unsupported\tambiguous private function constant {path}"));
            } else if sites.escapes || sites.calls == 0 {
                result.insert(format!("unsupported\t{path} must only call {symbol}"));
            } else {
                result.insert(format!("private-call\t{path}\t{symbol}\t{}", sites.calls));
            }
        }
    }
}
