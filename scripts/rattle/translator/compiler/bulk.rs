//! Identify the exact standard library Extend implementation, including
//! its allocator, and recover standalone statement macro expansions.
use super::*;
use hir::def_id::DefId;
use rustc_ast::visit as ast_visit;
use rustc_span::{
    hygiene::{ExpnKind, MacroKind},
    sym,
};

fn path(tcx: TyCtxt<'_>, id: DefId) -> String {
    tcx.def_path(id).to_string_no_crate_verbose()
}

fn global(tcx: TyCtxt<'_>, t: ty::Ty<'_>, alloc: DefId) -> bool {
    matches!(t.kind(),ty::Adt(adt,_) if adt.did().krate==alloc.krate && path(tcx,adt.did())=="::alloc::Global")
}

pub(super) fn kind<'tcx>(tcx: TyCtxt<'tcx>, target: ty::Ty<'tcx>, item: ty::Ty<'tcx>) -> Option<&'static str> {
    let ty::Adt(def, args) = *target.kind() else { return None };
    let alloc = tcx.get_diagnostic_item(sym::Vec)?;
    if def.did().krate == alloc.krate
        && path(tcx, def.did()) == "::collections::btree::set::BTreeSet"
        && args.len() == 2
        && global(tcx, args.type_at(1), alloc)
        && matches!(item.kind(),ty::Ref(_,t,hir::Mutability::Not) if *t==args.type_at(0))
    {
        return Some("set");
    }
    if def.did().krate == alloc.krate
        && path(tcx, def.did()) == "::string::String"
        && let ty::Adt(b, a) = *item.kind()
        && b.is_box()
        && a.len() == 2
        && a.type_at(0).is_str()
        && global(tcx, a.type_at(1), alloc)
    {
        return Some("boxed");
    }
    let std = tcx.get_diagnostic_item(sym::HashMap)?.krate;
    if def.did().krate != std || path(tcx, def.did()) != "::ffi::os_str::OsString" {
        return None;
    }
    let os =
        |t: ty::Ty| matches!(t.kind(),ty::Adt(b,_) if b.did().krate==std && path(tcx,b.did())=="::ffi::os_str::OsStr");
    match *item.kind() {
        ty::Ref(_, s, hir::Mutability::Not) if os(s) => Some("os_ref"),
        ty::Adt(_, _) if item == target => Some("os_string"),
        ty::Adt(b, a) if tcx.is_diagnostic_item(sym::Cow, b.did()) && os(a.type_at(1)) => Some("os_cow"),
        _ => None,
    }
}

pub(super) fn inspect<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    let (state, method, args, receiver, input) = match e.kind {
        ExprKind::MethodCall(name, recv, [arg], _) if matches!(name.ident.name.as_str(), "extend" | "__rt_extend") => {
            let m = ck.type_dependent_def_id(e.hir_id)?;
            let tr = tcx.trait_of_assoc(m)?;
            let state = match name.ident.name.as_str() {
                "extend" if extend::is_extend(tcx, tr) => "standard",
                "__rt_extend" if tr.is_local() && path(tcx, tr) == "::__rt_bulk::Append" => "translated",
                _ => return None,
            };
            (state, m, ck.node_args(e.hir_id), recv, arg)
        }
        _ => return None,
    };
    if args.len() != 3 {
        return None;
    }
    let target = args[0].as_type()?;
    let item = args[1].as_type()?;
    let input_ty = args[2].as_type()?;
    let kind = kind(tcx, target, item)?;
    if join::vector(tcx, input_ty) != Some(item)
        || ck.expr_ty(input) != input_ty
        || !ck.expr_adjustments(input).is_empty()
    {
        return None;
    }
    let borrow = match *ck.expr_ty(receiver).kind() {
        ty::Ref(_, t, hir::Mutability::Mut) if t == target => "reference",
        _ if ck.expr_ty(receiver) == target => "value",
        _ => return None,
    };
    let env = ty::TypingEnv::post_analysis(tcx, owner);
    let resolved = ty::Instance::try_resolve(tcx, env, method, args).ok()??;
    let ty::InstanceKind::Item(id) = resolved.def else { return None };
    let imp = tcx.impl_of_assoc(id)?;
    if tcx.impl_trait_ref(imp).skip_binder().def_id != tcx.trait_of_assoc(method)?
        || ty::InstanceKind::Item(id).requires_caller_location(tcx)
        || (state == "translated") != id.is_local()
        || (state == "translated" && tcx.parent(imp) != tcx.parent(tcx.trait_of_assoc(method)?))
    {
        return None;
    }
    let span = e.span.source_callsite();
    let form = if e.span.from_expansion() { "macro" } else { "direct" };
    println!(
        "bulk_extend\t{state}\t{}\t{kind}\t{borrow}\t{form}\t{}\t{}\t{:?}",
        path(tcx, owner.to_def_id()),
        location(tcx, span),
        location(tcx, span.shrink_to_hi()),
        tcx.def_path_hash(id)
    );
    Some(())
}

pub struct Blocks;
struct Expanded<'tcx>(TyCtxt<'tcx>);
impl<'a> ast_visit::Visitor<'a> for Expanded<'_> {
    fn visit_block(&mut self, b: &'a rustc_ast::Block) {
        if !b.span.from_expansion()
            && let Some(first) = b.stmts.first()
            && first.span.from_expansion()
        {
            let call = first.span.source_callsite();
            if b.stmts.iter().all(|s| {
                // rustc may retain the semicolon of a nested statement
                // invocation as an empty statement without an origin.
                if s.span.is_dummy() && matches!(s.kind, rustc_ast::StmtKind::Empty) {
                    return true;
                }
                let origin = s.span.source_callsite();
                s.span.from_expansion()
                    && origin.lo() == call.lo()
                    && origin.hi() == call.hi()
                    && !origin.from_expansion()
                    && matches!(s.span.ctxt().outer_expn_data().kind, ExpnKind::Macro(MacroKind::Bang, _))
                    && s.span.ctxt().outer_expn_data().macro_def_id.is_some_and(|d| d.is_local())
            }) {
                let body = b.stmts.iter().map(rustc_ast_pretty::pprust::stmt_to_string).collect::<Vec<_>>().join(" ");
                // A quoted string, comment or a new macro would require an
                // exact spelling check beyond this statement-only adapter.
                if !body.contains(['\r', '\t', '"', '\'', '!', '#', '/']) && body.contains(".extend(") {
                    println!(
                        "bulk_block\t{}\t{}\t{}\t{}\t{}",
                        location(self.0, call),
                        location(self.0, call.shrink_to_hi()),
                        location(self.0, b.span),
                        location(self.0, b.span.shrink_to_hi()),
                        body.replace('\n', " ")
                    );
                }
            }
        }
        ast_visit::walk_block(self, b)
    }
}
impl Callbacks for Blocks {
    fn after_expansion<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let krate = tcx.resolver_for_lowering().1.borrow();
        let mut visitor = Expanded(tcx);
        for it in &krate.items {
            ast_visit::Visitor::visit_item(&mut visitor, it);
        }
        println!("bulk-complete");
        Compilation::Stop
    }
}
