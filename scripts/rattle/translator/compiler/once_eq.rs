//! Resolve equality on the standard OnceLock and compare the generated
//! helper with the pinned sysroot's own PartialEq implementation.
use super::*;
use hir::def_id::DefId;
use rustc_middle::mir::{
    Body, Local, Location,
    visit::{MutVisitor, PlaceContext},
};
use std::collections::BTreeMap;

const NAME: &str = "__bald_once_eq";

fn standard<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Option<ty::Ty<'tcx>> {
    let ty::Adt(adt, args) = t.kind() else { return None };
    let id = adt.did();
    if id.is_local()
        || tcx.item_name(id).as_str() != "OnceLock"
        || id.krate != tcx.get_diagnostic_item(rustc_span::sym::Mutex)?.krate
        || tcx.def_path(id).to_string_no_crate_verbose() != "::sync::once_lock::OnceLock"
        || args.len() != 1
    {
        return None;
    }
    args[0].as_type()
}

pub fn inspect<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
    if e.span.from_expansion() {
        return None;
    }
    match e.kind {
        ExprKind::Binary(op, l, r) if matches!(op.node, hir::BinOpKind::Eq) => {
            let t = ck.expr_ty(l);
            let elem = standard(tcx, t)?;
            let def = ck.type_dependent_def_id(e.hir_id)?;
            if ck.expr_ty(r) != t
                || tcx.trait_of_assoc(def) != tcx.lang_items().eq_trait()
                || l.span.from_expansion()
                || r.span.from_expansion()
                || op.span.from_expansion()
            {
                return None;
            }
            let args = ck.node_args(e.hir_id);
            if args.len() != 2 || args[0].as_type() != Some(t) || args[1].as_type() != Some(t) {
                return None;
            }
            println!("once_comparison\t{}\t{}\t{elem:?}", location(tcx, e.span), location(tcx, e.span.shrink_to_hi()));
        }
        ExprKind::Call(f, [_, _]) => {
            let ExprKind::Path(ref path) = f.kind else { return None };
            let Res::Def(DefKind::Fn, id) = ck.qpath_res(path, f.hir_id) else { return None };
            if !id.is_local() || !tcx.parent(id).is_crate_root() || tcx.item_name(id).as_str() != NAME {
                return None;
            }
            let elem = ck.node_args(f.hir_id).first()?.as_type()?;
            println!("once_result\t{}\t{elem:?}", location(tcx, f.span));
        }
        _ => return None,
    }
    Some(())
}

// Standard library MIR can have gaps in its local numbering. Renumber
// locals in order of first occurrence, fixing the return place and
// arguments. Include storage lifetimes, projections and unwind edges.
struct Renumber<'tcx> {
    tcx: TyCtxt<'tcx>,
    locals: BTreeMap<Local, Local>,
}
impl<'tcx> MutVisitor<'tcx> for Renumber<'tcx> {
    fn tcx(&self) -> TyCtxt<'tcx> {
        self.tcx
    }
    // The sysroot may retain variable location records that do not
    // participate in any instruction or storage lifetime.
    fn visit_statement_debuginfo(&mut self, _: &mut rustc_middle::mir::StmtDebugInfo<'tcx>, _: Location) {}
    fn visit_local(&mut self, local: &mut Local, _: PlaceContext, _: Location) {
        let next = Local::from_usize(self.locals.len());
        *local = *self.locals.entry(*local).or_insert(next);
    }
}

fn code<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<Vec<String>> {
    if body.arg_count != 2 || body.spread_arg.is_some() || body.coroutine.is_some() {
        return None;
    }
    let mut remap = Renumber { tcx, locals: BTreeMap::new() };
    for v in 0..=body.arg_count {
        let local = Local::from_usize(v);
        remap.locals.insert(local, local);
    }
    let mut out = Vec::new();
    for (index, bb) in body.basic_blocks.iter_enumerated() {
        let mut bb = bb.clone();
        remap.visit_basic_block_data(index, &mut bb);
        out.push(format!("{index:?}:cleanup={}", bb.is_cleanup));
        for statement in bb.statements {
            out.push(format!("{:?}", statement.kind))
        }
        out.push(format!("{:?}", bb.terminator?.kind));
    }
    let mut declarations = vec![String::new(); remap.locals.len()];
    for (old, new) in remap.locals {
        let d = &body.local_decls[old];
        declarations[new.as_usize()] = format!("{:?} {:?}", d.mutability, d.ty);
    }
    out.extend(declarations);
    Some(out)
}

fn compare(tcx: TyCtxt<'_>, helper: DefId) -> Option<Vec<String>> {
    let t = tcx.fn_sig(helper).instantiate_identity().skip_norm_wip().skip_binder().inputs()[0].peel_refs();
    standard(tcx, t)?;
    let eq = tcx.lang_items().eq_trait()?;
    let mut methods = vec![];
    tcx.for_each_relevant_impl(eq, t, |imp| {
        let tr = tcx.impl_trait_ref(imp).skip_binder();
        if tr.self_ty() == t && tr.args.type_at(1) == t {
            for a in tcx.associated_items(imp).in_definition_order() {
                if tcx.item_name(a.def_id).as_str() == "eq" {
                    methods.push(a.def_id)
                }
            }
        }
    });
    let [source] = methods.as_slice() else { return None };
    if !tcx.is_mir_available(*source) || !tcx.promoted_mir(helper).is_empty() || !tcx.promoted_mir(*source).is_empty() {
        return None;
    }
    let original = code(tcx, tcx.optimized_mir(*source))?;
    let actual = code(tcx, tcx.optimized_mir(helper))?;
    (original == actual).then_some(original)
}

pub struct Check;
impl Callbacks for Check {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        for item in tcx.hir_free_items() {
            let id = item.owner_id.to_def_id();
            if !tcx.parent(id).is_crate_root()
                || !matches!(tcx.def_kind(id), DefKind::Fn)
                || tcx.item_name(id).as_str() != NAME
            {
                continue;
            }
            let rows = ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!(compare(tcx, id)));
            if let Some(rows) = rows {
                for row in rows {
                    println!("mir\t{row}")
                }
                println!("once-mir-complete");
            }
        }
        Compilation::Stop
    }
}
