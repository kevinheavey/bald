//! Validate hardware immediates before monomorphization. rustc synthesizes
//! a const argument for certain legacy stdarch calls. Keep enough source
//! evidence to move exactly the final argument to an explicit turbofish.
use super::{ConstKind, DefKind, ExprKind, Res, TyCtxt, hir, intravisit, location, ty};
use hir::def_id::DefId;
use rustc_middle::ty::consts::ConstExt;
use std::collections::{BTreeSet, HashMap};

fn byte(value: ty::Const<'_>) -> Option<u8> {
    let integer = value.try_to_value()?.try_to_scalar()?.try_to_scalar_int().ok()?;
    u8::try_from(integer.to_uint(integer.size())).ok()
}

fn item(tcx: TyCtxt<'_>, method: DefId) -> DefId {
    tcx.associated_item(method).trait_item_def_id().unwrap_or(method)
}

#[derive(Default)]
struct Values {
    known: BTreeSet<u8>,
    unresolved: bool,
}

struct Uses<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    calls: &'a mut HashMap<DefId, Values>,
}

impl<'tcx> intravisit::Visitor<'tcx> for Uses<'_, 'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::All;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        let tcx = self.tcx;
        if !tcx.has_typeck_results(e.hir_id.owner.def_id) {
            intravisit::walk_expr(self, e);
            return;
        }
        let def = match e.kind {
            ExprKind::MethodCall(..) => tcx.typeck(e.hir_id.owner.def_id).type_dependent_def_id(e.hir_id),
            ExprKind::Path(ref qpath) => {
                let resolution = tcx.typeck(e.hir_id.owner.def_id).qpath_res(qpath, e.hir_id);
                if let Res::Def(DefKind::AssocFn, id) = resolution { Some(id) } else { None }
            }
            _ => None,
        };
        if let Some(id) = def
            && id.is_local()
            && tcx.def_kind(id) == DefKind::AssocFn
            && let Some(values) = self.calls.get_mut(&item(tcx, id))
        {
            let args = tcx.typeck(e.hir_id.owner.def_id).node_args(e.hir_id);
            let mut constants = args.iter().filter_map(|a| a.as_const());
            if let Some(v) = constants.next().and_then(byte)
                && constants.next().is_none()
            {
                values.known.insert(v);
            } else {
                values.unresolved = true;
            }
        }
        intravisit::walk_expr(self, e);
    }
}

// Forwarding through a private local trait method is safe to analyze only
// when all control values are fixed by the two caller inventories. Reject
// public traits, const parameters on the receiver and unresolved callers.
fn private_parameter(tcx: TyCtxt<'_>, method: DefId, param: ty::ParamConst) -> Option<DefId> {
    if tcx.def_kind(method) != DefKind::AssocFn {
        return None;
    }
    let decl = item(tcx, method);
    let tr = tcx.trait_of_assoc(decl)?;
    if !tr.is_local() || tcx.visibility(tr).is_public() {
        return None;
    }
    for id in [method, decl] {
        let params = tcx.generics_of(id);
        let [arg] = params.own_params.as_slice() else { return None };
        if !matches!(arg.kind, ty::GenericParamDefKind::Const { .. }) || (id == method && arg.index != param.index) {
            return None;
        }
        if params.parent_count != 0
            && (0..params.parent_count)
                .any(|i| matches!(params.param_at(i, tcx).kind, ty::GenericParamDefKind::Const { .. }))
        {
            return None;
        }
    }
    Some(decl)
}

#[derive(Default)]
pub struct Capture {
    calls: HashMap<DefId, Values>,
    parameters: Vec<(String, String, DefId, String)>,
}

impl Capture {
    pub fn record<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        e: &'tcx hir::Expr<'tcx>,
        path: &hir::Path<'tcx>,
        name: &str,
    ) -> Option<()> {
        let legacy = path.segments.last()?.args?.span_ext.is_dummy();
        let (owner, _) = tcx.hir_parent_iter(e.hir_id).find_map(|(_, node)| node.associated_body())?;
        if !tcx.has_typeck_results(owner) {
            return None;
        }
        let args = tcx.typeck(owner).node_args(e.hir_id);
        if args.len() != 1 {
            return None;
        }
        let value = args[0].as_const()?;
        let site = location(tcx, e.span);
        let token = if let Some(v) = byte(value) {
            println!("vector_control\t{name}\t{v}\t{site}");
            v.to_string()
        } else {
            let ConstKind::Param(param) = value.kind() else { return None };
            let def = private_parameter(tcx, tcx.typeck_root_def_id_local(owner).to_def_id(), param)?;
            self.calls.entry(def).or_default();
            self.parameters.push((name.to_owned(), site.clone(), def, param.name.to_string()));
            param.name.to_string()
        };
        if legacy {
            let hir::Node::Expr(call) = tcx.parent_hir_node(e.hir_id) else { return None };
            let ExprKind::Call(func, actual) = call.kind else { return None };
            if func.hir_id != e.hir_id
                || call.span.from_expansion()
                || e.span.from_expansion()
                || call.span.lo() != e.span.lo()
            {
                return None;
            }
            let end = location(tcx, call.span.shrink_to_hi());
            println!("vector_legacy\t{name}\t{site}\t{end}\t{}\t{token}", actual.len());
        }
        Some(())
    }

    pub fn finish(mut self, tcx: TyCtxt<'_>) {
        if self.calls.is_empty() {
            return;
        }
        tcx.hir_walk_toplevel_module(&mut Uses { tcx, calls: &mut self.calls });
        for (name, site, def, param) in self.parameters {
            let values = &self.calls[&def];
            if values.unresolved || values.known.is_empty() {
                println!("vector_control\t{name}\t?\t{site}");
                continue;
            }
            let nums = values.known.iter().map(u8::to_string).collect::<Vec<_>>().join(",");
            let method = tcx.def_path(def).to_string_no_crate_verbose();
            println!("vector_parameter\t{name}\t{nums}\t{site}\t{method}\t{param}");
        }
    }
}
