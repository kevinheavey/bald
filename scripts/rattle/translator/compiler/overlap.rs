//! Layout and use evidence for private, non-generic unions and the records
//! which contain them. Only the translator selects the requested definitions.
use super::{
    Callbacks, Compilation, Compiler, DefKind, ExprKind, LocalDefId, TyCtxt, TypeckResults, Visitor, hir, intravisit,
    location, ty,
};
use hir::def_id::DefId;
use rustc_span::hygiene::{ExpnKind, MacroKind};
use std::collections::{BTreeSet, HashSet};

pub struct Inspect(pub BTreeSet<String>, pub BTreeSet<String>);

fn path(tcx: TyCtxt<'_>, id: DefId) -> String {
    tcx.def_path(id).to_string_no_crate_verbose()
}

pub fn candidate(tcx: TyCtxt<'_>, id: DefId) {
    let def = tcx.adt_def(id);
    if !def.repr().c()
        && !def.repr().packed()
        && tcx.generics_of(id).count() == 0
        && !tcx.effective_visibilities(()).is_exported(id.expect_local())
        && tcx.def_kind(tcx.parent(id)) == DefKind::Mod
    {
        println!("overlap_root\t{}", path(tcx, id));
    }
}

fn instantiated<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Option<String> {
    let ty::Adt(def, _) = t.kind() else { return None };
    if !def.did().is_local() || def.is_enum() {
        return None;
    }
    Some(format!("{}|{t}", path(tcx, def.did())))
}

struct Layouts<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    visited: BTreeSet<String>,
    roots: &'a HashSet<DefId>,
}

impl<'tcx> Layouts<'_, 'tcx> {
    fn visit(&mut self, t: ty::Ty<'tcx>) -> Option<()> {
        let tcx = self.tcx;
        let Some(key) = instantiated(tcx, t) else { return Some(()) };
        if !self.visited.insert(key.clone()) {
            return Some(());
        }
        let ty::Adt(def, args) = t.kind() else { return None };
        let id = def.did();
        // Nested unions outside the selected closure need their own review.
        if def.is_union() && !self.roots.contains(&id) {
            return None;
        }
        let env = ty::TypingEnv::fully_monomorphized();
        let layout = tcx.layout_of(env.as_query_input(t)).ok()?;
        let at = location(tcx, tcx.def_ident_span(id)?);
        let kind = if self.roots.contains(&id) { "storage" } else { "record" };
        let private = !tcx.effective_visibilities(()).is_exported(id.expect_local());
        let generic = !args.is_empty();
        let copy = tcx.type_is_copy_modulo_regions(env, t);
        if t.needs_drop(tcx, env)
            || def.repr().packed()
            || tcx.def_kind(tcx.parent(id)) != DefKind::Mod
            || (kind == "storage" && (!copy || !private || !args.is_empty()))
        {
            return None;
        }
        println!(
            "shape\t{kind}\t{key}\t{at}\t{}\t{}\t{copy}\t{private}\t{generic}",
            layout.size.bytes(),
            layout.align.abi.bytes()
        );
        // After translation the raw storage is a struct. The original
        // variant offsets are checked against its byte array separately.
        if kind == "storage" && !def.is_union() {
            // Follow the marker too. A concrete generic member might
            // have no other reference once the union itself disappears.
            let mut fields = def.non_enum_variant().fields.iter();
            let (Some(bytes), Some(marker), None) = (fields.next(), fields.next(), fields.next()) else { return None };
            let data = bytes.ty(tcx, args).skip_norm_wip();
            if layout.fields.offset(0).bytes() != 0 || tcx.layout_of(env.as_query_input(data)).ok()?.size != layout.size
            {
                return None;
            }
            let ty::Adt(phantom, params) = marker.ty(tcx, args).skip_norm_wip().kind() else { return None };
            if !phantom.is_phantom_data() {
                return None;
            }
            let ty::Tuple(members) = params.type_at(0).kind() else { return None };
            for member in members.iter() {
                self.visit(member)?;
            }
            return Some(());
        }
        for (i, field) in def.non_enum_variant().fields.iter().enumerate() {
            let inner = field.ty(tcx, args).skip_norm_wip();
            let dims = tcx.layout_of(env.as_query_input(inner)).ok()?;
            if def.is_union() && !tcx.type_is_copy_modulo_regions(env, inner) {
                return None;
            }
            let info = instantiated(tcx, inner).unwrap_or_default();
            println!(
                "member\t{key}\t{}\t{}\t{inner}\t{}\t{}\t{}\t{info}",
                field.name,
                location(tcx, tcx.def_ident_span(field.did)?),
                layout.fields.offset(i).bytes(),
                dims.size.bytes(),
                dims.align.abi.bytes()
            );
            self.visit(inner)?;
        }
        Some(())
    }
}

struct Uses<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
    roots: &'a HashSet<DefId>,
    owner: LocalDefId,
    layouts: &'a BTreeSet<String>,
}

// __ov_read creates a reference to the entire field. A wildcard or
// partial destructure could leave part (or all) of it uninitialized in
// an otherwise valid Rust program. Do not introduce that reference.
fn complete_read(pat: &hir::Pat<'_>) -> bool {
    use hir::{BindingMode as Mode, PatKind as Pat};
    let binding = |p: &hir::Pat<'_>| matches!(p.kind, Pat::Binding(Mode::NONE | Mode::MUT | Mode::REF, _, _, None));
    binding(pat)
        || matches!(pat.kind, Pat::Struct(_, fields, None)
        if !fields.is_empty() && fields.iter().all(|field| binding(field.pat)))
}

impl<'tcx> Uses<'_, 'tcx> {
    fn root(&self, t: ty::Ty<'tcx>) -> Option<DefId> {
        let id = t.ty_adt_def()?.did();
        self.roots.contains(&id).then_some(id)
    }
    fn emit(&self, id: DefId, e: &hir::Expr<'_>, kind: &str, member: &str, t: ty::Ty<'tcx>) {
        let tcx = self.tcx;
        println!(
            "operation\t{}\t{}\t{kind}\t{member}\t{t}\t{}\t{}",
            path(tcx, id),
            path(tcx, self.owner.to_def_id()),
            location(tcx, e.span),
            location(tcx, e.span.shrink_to_hi())
        );
    }
    fn generated_clone(&self, ty: ty::Ty<'tcx>) -> bool {
        let tcx = self.tcx;
        let Some((id, DefKind::Impl { of_trait: true })) = tcx.assoc_parent(self.owner.to_def_id()) else {
            return false;
        };
        // Only trust the real core derive in the input. The generated
        // impl in the rewritten output preserves the original field order.
        let expansion = tcx.def_span(id).ctxt().outer_expn_data();
        let builtin = matches!(expansion.kind, ExpnKind::Macro(MacroKind::Derive, name) if name.as_str() == "Clone")
            && expansion.macro_def_id.is_some_and(|d| tcx.crate_name(d.krate) == rustc_span::sym::core);
        let output = self.roots.iter().all(|id| !tcx.adt_def(*id).is_union());
        (builtin || output)
            && tcx.is_automatically_derived(id)
            && Some(tcx.impl_trait_ref(id).skip_binder().def_id) == tcx.lang_items().clone_trait()
            && tcx.type_of(id).instantiate_identity().skip_norm_wip().ty_adt_def() == ty.ty_adt_def()
    }
    fn after(&self, e: &hir::Expr<'tcx>, callee: &hir::Expr<'tcx>, args: &[hir::Expr<'tcx>]) {
        let ty::FnDef(func, _) = *self.ck.expr_ty(callee).kind() else { return };
        let tcx = self.tcx;
        let Some((impl_id, DefKind::Impl { of_trait: false })) = tcx.assoc_parent(func) else { return };
        if !func.is_local() {
            return;
        }
        let Some(id) = self.root(tcx.type_of(impl_id).instantiate_identity().skip_norm_wip()) else { return };
        let name = tcx.item_name(func);
        if let Some(member) = name.as_str().strip_prefix("__ov_make_")
            && let [value] = args
        {
            self.emit(id, e, "made", member, self.ck.expr_ty_adjusted(value));
        } else if let Some(member) = name.as_str().strip_prefix("__ov_read_")
            && let ty::Ref(_, t, hir::Mutability::Not) = *self.ck.expr_ty(e).kind()
        {
            self.emit(id, e, "view", member, t);
        }
    }
}

impl<'tcx> Visitor<'tcx> for Uses<'_, 'tcx> {
    fn visit_pat(&mut self, pat: &'tcx hir::Pat<'tcx>) {
        if matches!(pat.kind, hir::PatKind::Struct(..))
            && let Some(id) = self.root(self.ck.pat_ty(pat))
        {
            println!("refuse\tunion pattern in {}", path(self.tcx, id));
        }
        intravisit::walk_pat(self, pat);
    }
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        let tcx = self.tcx;
        match e.kind {
            ExprKind::Field(base, member)
                if let Some(id) = self.root(self.ck.expr_ty_adjusted(base))
                    && tcx.adt_def(id).is_union() =>
            {
                let regular = match tcx.parent_hir_node(e.hir_id) {
                    hir::Node::LetStmt(stmt) => {
                        stmt.init.is_some_and(|init| init.hir_id == e.hir_id) && complete_read(stmt.pat)
                    }
                    hir::Node::Expr(parent) => match parent.kind {
                        ExprKind::AddrOf(hir::BorrowKind::Ref, hir::Mutability::Not, _) => true,
                        ExprKind::MethodCall(_, receiver, _, _) => {
                            receiver.hir_id == e.hir_id
                                && matches!(self.ck.expr_ty_adjusted(e).kind(), ty::Ref(_, _, hir::Mutability::Not))
                        }
                        _ => false,
                    },
                    _ => false,
                };
                if !regular || !self.ck.expr_adjustments(base).is_empty() {
                    println!("refuse\tunsupported access to {}.{}", path(tcx, id), member.name);
                }
                self.emit(id, e, "read", member.name.as_str(), self.ck.expr_ty(e));
            }
            ExprKind::Struct(_, fields, tail) => {
                let t = self.ck.expr_ty(e);
                if let Some(id) = self.root(t)
                    && tcx.adt_def(id).is_union()
                {
                    if let [field] = fields
                        && matches!(tail, hir::StructTailExpr::None)
                    {
                        self.emit(id, e, "make", field.ident.name.as_str(), self.ck.expr_ty_adjusted(field.expr));
                    } else {
                        println!("refuse\tunion update");
                    }
                }
                // A generic record may have other instantiations elsewhere.
                // An unbounded constructor could change observable drop order.
                if let Some(adt) = t.ty_adt_def()
                    && !adt.is_union()
                    && adt.did().is_local()
                    && tcx.generics_of(adt.did()).count() > 0
                    && self.layouts.contains(&path(tcx, adt.did()))
                    && !self.generated_clone(t)
                    && t.needs_drop(tcx, ty::TypingEnv::post_analysis(tcx, self.owner))
                {
                    println!("refuse\tpotentially dropping generic field in {}", path(tcx, adt.did()));
                }
            }
            ExprKind::Call(callee, args) => self.after(e, callee, args),
            _ => {}
        }
        intravisit::walk_expr(self, e);
    }
}

impl Callbacks for Inspect {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let mut roots = HashSet::new();
        let mut records = vec![];
        for item in tcx.hir_free_items() {
            let id = item.owner_id.to_def_id();
            if !matches!(tcx.def_kind(id), DefKind::Struct | DefKind::Union) {
                continue;
            }
            if self.0.contains(&path(tcx, id)) {
                roots.insert(id);
                println!("root\t{}\t{}", path(tcx, id), tcx.adt_def(id).is_union());
            }
            if tcx.generics_of(id).count() == 0 {
                records.push(id);
            }
        }
        let mut layout = Layouts { tcx, roots: &roots, visited: Default::default() };
        let mut names = BTreeSet::new();
        for id in records {
            if (roots.contains(&id)
                || self.1.contains(&path(tcx, id))
                || tcx.adt_def(id).all_fields().any(|field| {
                    tcx.type_of(field.did)
                        .instantiate_identity()
                        .skip_norm_wip()
                        .ty_adt_def()
                        .is_some_and(|d| roots.contains(&d.did()))
                }))
                && layout.visit(tcx.type_of(id).instantiate_identity().skip_norm_wip()).is_none()
            {
                println!("refuse\tunsupported layout in {}", path(tcx, id));
            }
        }
        for key in layout.visited {
            names.insert(key.split_once('|').unwrap().0.to_owned());
        }
        for owner in tcx.hir_body_owners() {
            let body = tcx.hir_body_owned_by(owner);
            Uses { tcx, ck: tcx.typeck(owner), roots: &roots, owner, layouts: &names }.visit_expr(body.value);
        }
        println!("complete");
        Compilation::Stop
    }
}
