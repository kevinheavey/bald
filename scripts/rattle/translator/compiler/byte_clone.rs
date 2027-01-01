//! Check the selected alloc's generic Cow Clone implementation before
//! moving its operations onto the view's owner. Cloning an owned
//! payload via its vector could choose different capacity and reuse.
//!
//! The verifier follows the edges from START_BLOCK. Each arm must
//! account for all its statements, moves, dispatches and drops. A
//! different optimization, including extra inlining, needs review.
use super::{DefKind, TyCtxt, ty};
use rustc_middle::mir::{
    self, BasicBlock as Block, Body, Local, Operand, Place, ProjectionElem as P, Rvalue, Statement, StatementKind as S,
    TerminatorKind as K, UnwindAction as U,
};
use rustc_span::sym;

struct Dispatch<'tcx> {
    tcx: TyCtxt<'tcx>,
    cow: ty::AdtDef<'tcx>,
    borrowed: ty::Ty<'tcx>,
}

fn direct(place: Place<'_>, arg: usize) -> bool {
    place.local.as_usize() == arg && matches!(&place.projection[..], [P::Deref])
}

fn dead(s: &Statement<'_>, local: Local) -> bool {
    matches!(s.kind, S::StorageDead(l) if l == local)
}

fn jump(b: &mir::BasicBlockData<'_>) -> Option<Block> {
    let K::Goto { target } = b.terminator().kind else {
        return None;
    };
    Some(target)
}

impl<'tcx> Dispatch<'tcx> {
    fn split(&self, body: &Body<'tcx>, bb: Block, arg: usize) -> Option<(Block, Block)> {
        let block = &body[bb];
        let [read] = block.statements.as_slice() else {
            return None;
        };
        let S::Assign(pair) = &read.kind else {
            return None;
        };
        let Rvalue::Discriminant(p) = pair.1 else {
            return None;
        };
        let K::SwitchInt { discr: Operand::Move(tmp), targets } = &block.terminator().kind else {
            return None;
        };
        let unreachable = &body[targets.otherwise()];
        if !direct(p, arg)
            || tmp.as_local().is_none()
            || pair.0 != *tmp
            || targets.iter().count() != 2
            || !unreachable.statements.is_empty()
            || !matches!(unreachable.terminator().kind, K::Unreachable)
        {
            return None;
        }
        let arm = |name: &str| {
            let (i, _) = self.cow.variants().iter_enumerated().find(|(_, v)| v.name.as_str() == name)?;
            let tag = self.cow.discriminant_for_variant(self.tcx, i).val;
            targets.iter().find(|(t, _)| *t == tag).map(|(_, bb)| bb)
        };
        Some((arm("Borrowed")?, arm("Owned")?))
    }

    fn load(&self, live: &Statement<'tcx>, read: &Statement<'tcx>, arg: usize, op: &str) -> Option<Local> {
        let S::StorageLive(tmp) = live.kind else {
            return None;
        };
        let S::Assign(pair) = &read.kind else {
            return None;
        };
        let (field, name) = match (op, &pair.1) {
            ("copy", Rvalue::Use(Operand::Copy(p), _)) => (p, "Borrowed"),
            ("shared", Rvalue::Ref(_, mir::BorrowKind::Shared, p)) => (p, "Owned"),
            ("mutable", Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, p)) => (p, "Owned"),
            _ => return None,
        };
        let [P::Deref, P::Downcast(_, variant), P::Field(index, _)] = &field.projection[..] else {
            return None;
        };
        (pair.0.as_local() == Some(tmp)
            && field.local.as_usize() == arg
            && index.as_usize() == 0
            && self.cow.variant(*variant).name.as_str() == name)
            .then_some(tmp)
    }

    fn construct(&self, step: &Statement<'tcx>, op: &str, from: Local) -> Option<()> {
        let S::Assign(pair) = &step.kind else {
            return None;
        };
        let Rvalue::Aggregate(kind, fields) = &pair.1 else {
            return None;
        };
        let mir::AggregateKind::Adt(d, v, types, None, None) = **kind else {
            return None;
        };
        if d != self.cow.did()
            || pair.0.as_local() != Some(mir::RETURN_PLACE)
            || types.types().next()? != self.borrowed
            || fields.len() != 1
            || self.cow.variant(v).name.as_str() != op
        {
            return None;
        }
        let p = match (op, fields.iter().next()?) {
            ("Borrowed", Operand::Copy(p)) | ("Owned", Operand::Move(p)) => p,
            _ => return None,
        };
        (p.as_local() == Some(from)).then_some(())
    }

    fn call(&self, body: &Body<'tcx>, bb: Block, op: &str, operands: &[Local]) -> Option<(Block, Local)> {
        let K::Call { func, args, destination, target: Some(next), unwind: U::Continue, .. } =
            &body[bb].terminator().kind
        else {
            return None;
        };
        if args.len() != operands.len()
            || !args.iter().zip(operands).all(|(a, l)| matches!(a.node, Operand::Move(p) if p.as_local() == Some(*l)))
        {
            return None;
        }
        let tcx = self.tcx;
        let (method, params) = func.const_fn_def()?;
        if tcx.def_kind(method) != DefKind::AssocFn || tcx.item_name(method).as_str() != op {
            return None;
        }
        let owned = tcx.get_diagnostic_item(sym::to_owned_method)?;
        let tr = tcx.trait_of_assoc(method)?;
        let subject = params.type_at(0);
        let ok = match op {
            "borrow" => {
                let ty::Alias(_, ty::AliasTy { kind: ty::Projection { def_id }, args, .. }) = *subject.kind() else {
                    return None;
                };
                tcx.is_diagnostic_item(sym::Borrow, tr)
                    && params.len() == 2
                    && params.type_at(1) == self.borrowed
                    && args.len() == 1
                    && args.type_at(0) == self.borrowed
                    && tcx.trait_of_assoc(def_id)? == tcx.trait_of_assoc(owned)?
                    && tcx.item_name(def_id).as_str() == "Owned"
            }
            "clone" => {
                tcx.lang_items().clone_trait()? == tr
                    && params.len() == 1
                    && matches!(*subject.kind(), ty::Adt(d, a) if d == self.cow && a.types().next() == Some(self.borrowed))
            }
            "to_owned" | "clone_into" => {
                tr == tcx.trait_of_assoc(owned)? && params.len() == 1 && subject == self.borrowed
            }
            _ => false,
        };
        ok.then_some((*next, destination.as_local()?))
    }

    fn clone_op(&self, body: &Body<'tcx>) -> Option<()> {
        let (borrowed, owned) = self.split(body, mir::START_BLOCK, 1)?;
        let [start, read, make, stop] = body[borrowed].statements.as_slice() else {
            return None;
        };
        let v = self.load(start, read, 1, "copy")?;
        self.construct(make, "Borrowed", v)?;
        let [live, shared] = body[owned].statements.as_slice() else {
            return None;
        };
        let handle = self.load(live, shared, 1, "shared")?;
        let (copy, view) = self.call(body, owned, "borrow", &[handle])?;
        let [storage] = body[copy].statements.as_slice() else {
            return None;
        };
        let (wrap, value) = self.call(body, copy, "to_owned", &[view])?;
        let [owner, release, end] = body[wrap].statements.as_slice() else {
            return None;
        };
        self.construct(owner, "Owned", value)?;
        let done = jump(&body[borrowed])?;
        (body.arg_count == 1
            && body.basic_blocks.len() == 7
            && dead(stop, v)
            && matches!(storage.kind, S::StorageLive(l) if l == value)
            && dead(release, value)
            && dead(end, handle)
            && jump(&body[wrap])? == done
            && body[done].statements.is_empty()
            && matches!(body[done].terminator().kind, K::Return))
        .then_some(())
    }

    fn clone_from_op(&self, body: &Body<'tcx>) -> Option<()> {
        // Only the pair (Owned, Owned) borrows both payloads.
        // Both other paths must end at the same clone-and-replace.
        let (fallback, owner) = self.split(body, mir::START_BLOCK, 1)?;
        let (other, reuse) = self.split(body, owner, 2)?;
        let [a, unique, b, shared, c] = body[reuse].statements.as_slice() else {
            return None;
        };
        let dest = self.load(a, unique, 1, "mutable")?;
        let source = self.load(b, shared, 2, "shared")?;
        let (copy, view) = self.call(body, reuse, "borrow", &[source])?;
        let (release, out) = self.call(body, copy, "clone_into", &[view, dest])?;
        let [x, y, z] = body[release].statements.as_slice() else {
            return None;
        };
        if fallback != other
            || out != mir::RETURN_PLACE
            || !matches!(c.kind, S::StorageLive(l) if l == view)
            || !body[copy].statements.is_empty()
            || !dead(x, view)
            || !dead(y, source)
            || !dead(z, dest)
        {
            return None;
        }
        let done = jump(&body[release])?;
        let [live] = body[fallback].statements.as_slice() else {
            return None;
        };
        let (drop, fresh) = self.call(body, fallback, "clone", &[Local::from_usize(2)])?;
        let K::Drop { place, target, unwind: U::Cleanup(clean), replace: true, .. } = body[drop].terminator().kind
        else {
            return None;
        };
        let [assign, stop] = body[target].statements.as_slice() else {
            return None;
        };
        let [cleanup] = body[clean].statements.as_slice() else {
            return None;
        };
        // Assignment installs the new value even if destruction of
        // the previous destination unwinds.
        let replace = |s: &Statement<'tcx>| {
            matches!(&s.kind, S::Assign(pair) if pair.0 == place
                && matches!(pair.1, Rvalue::Use(Operand::Move(p), _) if p.as_local() == Some(fresh)))
        };
        (body.arg_count == 2
            && body.basic_blocks.len() == 11
            && direct(place, 1)
            && matches!(live.kind, S::StorageLive(l) if l == fresh)
            && body[drop].statements.is_empty()
            && replace(assign)
            && dead(stop, fresh)
            && jump(&body[target])? == done
            && replace(cleanup)
            && body[clean].is_cleanup
            && matches!(body[clean].terminator().kind, K::UnwindResume)
            && body[done].statements.is_empty()
            && matches!(body[done].terminator().kind, K::Return))
        .then_some(())
    }
}

pub(super) fn inspect(tcx: TyCtxt<'_>) -> Option<()> {
    let cow = tcx.get_diagnostic_item(sym::Cow)?;
    let tr = tcx.lang_items().clone_trait()?;
    let mut impls = tcx.all_impls(tr).filter(|&imp| {
        imp.krate == cow.krate
            && matches!(*tcx.type_of(imp).instantiate_identity().skip_norm_wip().kind(), ty::Adt(d, _) if d.did() == cow)
    });
    let imp = impls.next()?;
    if impls.next().is_some() {
        return None;
    }
    let ty::Adt(cow, types) = *tcx.type_of(imp).instantiate_identity().skip_norm_wip().kind() else {
        return None;
    };
    let dispatch = Dispatch { tcx, cow, borrowed: types.types().next()? };
    let body = |name: &str| {
        let item = tcx.associated_items(imp).in_definition_order().find(|i| i.name().as_str() == name)?;
        let id = item.def_id;
        let method = item.trait_item_def_id()?;
        if tcx.trait_of_assoc(method)? != tr
            || tcx.item_name(method).as_str() != name
            || !tcx.is_mir_available(id)
            || !tcx.promoted_mir(id).is_empty()
        {
            return None;
        }
        Some(tcx.optimized_mir(id))
    };
    dispatch.clone_op(body("clone")?)?;
    dispatch.clone_from_op(body("clone_from")?)?;
    Some(())
}
