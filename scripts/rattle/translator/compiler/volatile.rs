//! Follow one type parameter through inherent methods into volatile
//! MaybeUninit accesses. Record only observed call edges and concrete layouts.
use super::{
    Callbacks, Compilation, Compiler, DefKind, ExprKind, TyCtxt, TypeckResults, Visitor, hir, intravisit, location, ty,
};
use hir::def_id::DefId;
use rustc_abi::{AddressSpace, BackendRepr, Primitive};
use std::collections::BTreeSet;

pub struct Inspect(pub String);

fn key(tcx: TyCtxt<'_>, id: DefId) -> String {
    format!("{}{}", tcx.crate_name(id.krate), tcx.def_path(id).to_string_no_crate_verbose())
}

// The original and helper must have the same scalar-pair representation,
// both as a T and as a MaybeUninit<T>. In particular, a byte array would
// give a different LLVM volatile store despite identical layout dimensions.
fn pair<'t>(tcx: TyCtxt<'t>, t: ty::Ty<'t>) -> Option<String> {
    let ty::Adt(def, args) = *t.kind() else { return None };
    let id = def.did();
    let env = ty::TypingEnv::fully_monomorphized();
    if !id.is_local()
        || !def.is_struct()
        || !args.is_empty()
        || tcx.def_kind(tcx.parent(id)) != DefKind::Mod
        || def.repr().packed()
        || def.repr().align.is_some()
        || t.needs_drop(tcx, env)
        || def.non_enum_variant().fields.len() != 2
        || tcx.def_ident_span(id)?.from_expansion()
    {
        return None;
    }
    let pointer = Primitive::Pointer(AddressSpace::ZERO);
    for ty in [t, ty::Ty::new_maybe_uninit(tcx, t)] {
        let layout = tcx.layout_of(env.as_query_input(ty)).ok()?;
        if layout.size.bytes() != 16
            || layout.align.abi.bytes() != 8
            || !matches!(layout.backend_repr, BackendRepr::ScalarPair{a,b,b_offset}
                if a.primitive()==pointer && b.primitive()==pointer && b_offset.bytes()==8)
        {
            return None;
        }
    }
    let layout = tcx.layout_of(env.as_query_input(t)).ok()?;
    let mut fields = vec![];
    for (i, f) in def.non_enum_variant().fields.iter().enumerate() {
        let field = tcx.type_of(f.did).instantiate_identity().skip_norm_wip();
        let what = match field.kind() {
            ty::RawPtr(..) => "data",
            ty::FnPtr(..) => "function",
            _ => return None,
        };
        let dims = tcx.layout_of(env.as_query_input(field)).ok()?;
        if dims.size.bytes() != 8 || dims.align.abi.bytes() != 8 {
            return None;
        }
        fields.push(format!("{}:{}:{what}", f.name, layout.fields.offset(i).bytes()));
    }
    Some(format!("{}\t{}\t{}\t{}", key(tcx, id), location(tcx, tcx.def_ident_span(id)?), fields[0], fields[1]))
}

fn parameter(tcx: TyCtxt<'_>, id: DefId) -> Option<String> {
    if tcx.def_kind(id) != DefKind::AssocFn
        || tcx.trait_of_assoc(id).is_some()
        || !tcx.generics_of(id).own_params.is_empty()
    {
        return None;
    }
    let imp = tcx.impl_of_assoc(id)?;
    let [p] = tcx.generics_of(imp).own_params.as_slice() else { return None };
    if !matches!(p.kind, ty::GenericParamDefKind::Type { .. }) || p.index != 0 {
        return None;
    }
    Some(p.name.to_string())
}

struct Uses<'a, 't> {
    provider: &'a str,
    tcx: TyCtxt<'t>,
    owner: DefId,
    ck: &'t TypeckResults<'t>,
    rows: &'a mut BTreeSet<String>,
}
impl<'t> Uses<'_, 't> {
    fn observe(&mut self, e: &'t hir::Expr<'t>) -> Option<()> {
        let tcx = self.tcx;
        let (id, args) = match e.kind {
            ExprKind::Path(_) => {
                let ty::FnDef(id, args) = *self.ck.expr_ty(e).kind() else { return None };
                (id, args.skip_binder())
            }
            ExprKind::MethodCall(..) => (self.ck.type_dependent_def_id(e.hir_id)?, self.ck.node_args(e.hir_id)),
            _ => return None,
        };
        let provider = tcx.crate_name(self.owner.krate).as_str() == self.provider;
        let owner = || key(tcx, self.owner);
        let op = if id.krate == tcx.lang_items().sized_trait()?.krate && tcx.def_kind(id) == DefKind::Fn {
            match tcx.def_path(id).to_string_no_crate_verbose().as_str() {
                "::ptr::read_volatile" => Some("read"),
                "::ptr::write_volatile" => Some("write"),
                _ => None,
            }
        } else {
            None
        };
        let site = || location(tcx, e.span);
        if provider && let Some(op) = op {
            let valid = || -> Option<String> {
                let param = parameter(tcx, self.owner)?;
                let ty::Adt(def, ty_args) = *args.type_at(0).kind() else { return None };
                if Some(def.did()) != tcx.lang_items().maybe_uninit()
                    || !matches!(ty_args.type_at(0).kind(),ty::Param(p) if p.index==0 && p.name.as_str()==param)
                    || !matches!(tcx.parent_hir_node(e.hir_id),hir::Node::Expr(parent)
                        if matches!(parent.kind,ExprKind::Call(fun,_) if fun.hir_id==e.hir_id))
                    || e.span.from_expansion()
                {
                    return None;
                }
                Some(param)
            };
            self.rows.insert(format!("access\t{}\t{op}\t{}\t{}", owner(), site(), valid().as_deref().unwrap_or("-")));
        } else if tcx.crate_name(id.krate).as_str() == self.provider && parameter(tcx, id).is_some() {
            let arg = args.first()?.as_type()?;
            let callee = key(tcx, id);
            if provider {
                let forwarded = matches!(arg.kind(),ty::Param(p) if p.index==0 && parameter(tcx,self.owner).as_deref()==Some(p.name.as_str()));
                self.rows.insert(format!("edge\t{callee}\t{}\t{forwarded}", owner()));
            } else {
                let payload = pair(tcx, arg).unwrap_or_else(|| "-".into());
                self.rows.insert(format!("client\t{callee}\t{}\t{}\t{payload}", owner(), site()));
            }
        }
        Some(())
    }
}
impl<'t> Visitor<'t> for Uses<'_, 't> {
    fn visit_expr(&mut self, e: &'t hir::Expr<'t>) {
        self.observe(e);
        intravisit::walk_expr(self, e);
    }
}

impl Callbacks for Inspect {
    fn after_analysis<'t>(&mut self, _: &Compiler, tcx: TyCtxt<'t>) -> Compilation {
        let mut rows = BTreeSet::new();
        for owner in tcx.hir_body_owners() {
            let id = owner.to_def_id();
            if tcx.crate_name(id.krate).as_str() == self.0
                && let Some(p) = parameter(tcx, id)
                && let Some(span) = tcx.def_ident_span(id)
            {
                rows.insert(format!("method\t{}\t{}\t{p}", key(tcx, id), location(tcx, span)));
            }
            let body = tcx.hir_body_owned_by(owner);
            Uses { provider: &self.0, tcx, owner: id, ck: tcx.typeck(owner), rows: &mut rows }.visit_body(body);
        }
        for row in rows {
            println!("{row}");
        }
        println!("volatile-complete");
        Compilation::Stop
    }
}
