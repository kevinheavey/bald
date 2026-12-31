//! The Rust dialect adds a Drop bound that the opaque C void type
//! does not meet. For a type private to one function, identify exactly
//! which instances are used, then instantiate the original *typed* MIR.
//! Never search the displayed MIR for a type parameter's spelling.
use super::*;
use hir::def_id::DefId;
use rustc_middle::mir::{self, pretty::MirWriter};
use std::collections::HashMap;
use std::io::Write;

pub struct Inspect;

struct Candidate {
    parameter: Option<DefId>,
    outside: usize,
    valid: bool,
}

fn local(tcx: TyCtxt<'_>, id: DefId) -> bool {
    let mut at = tcx.opt_parent(id);
    while let Some(parent) = at {
        match tcx.def_kind(parent) {
            DefKind::Fn | DefKind::AssocFn => return true,
            DefKind::Mod => at = tcx.opt_parent(parent),
            _ => return false,
        }
    }
    false
}

fn candidate(tcx: TyCtxt<'_>, id: DefId, void: DefId) -> Option<Candidate> {
    if tcx.def_kind(id) != (DefKind::Impl { of_trait: false }) || !local(tcx, id) || tcx.def_span(id).from_expansion() {
        return None;
    }
    let ty::Adt(adt, args) = *tcx.type_of(id).instantiate_identity().skip_norm_wip().kind() else { return None };
    let def = adt.did();
    if !def.is_local()
        || !adt.is_struct()
        || tcx.parent(def) != tcx.parent(id)
        || tcx.def_span(def).from_expansion()
        || tcx.inherent_impls(def) != [id]
        || args.len() != 1
        || tcx.generics_of(id).parent.is_some()
    {
        return None;
    }
    let parameter = match (args[0].as_type()?.kind(), tcx.generics_of(id).own_params.as_slice()) {
        (ty::Param(t), [p]) if t.index == 0 && p.index == 0 && !p.kind.is_synthetic() => Some(p.def_id),
        (ty::Adt(ty, _), []) if ty.did() == void => None,
        _ => return None,
    };
    Some(Candidate { parameter, outside: 0, valid: true })
}

struct References<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    owner: DefId,
    ck: &'tcx TypeckResults<'tcx>,
    targets: &'a mut HashMap<DefId, Candidate>,
    void: DefId,
    report: bool,
}

impl<'tcx> Visitor<'tcx> for References<'_, 'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        let tcx = self.tcx;
        let reference = match e.kind {
            ExprKind::Path(_) => match *self.ck.expr_ty(e).kind() {
                ty::FnDef(id, args) => Some((id, args.skip_binder())),
                _ => None,
            },
            _ => self.ck.type_dependent_def_id(e.hir_id).map(|id| (id, self.ck.node_args(e.hir_id))),
        };
        if let Some((id, args)) = reference {
            if self.report {
                println!("call\t{:?}\t{:?}", tcx.def_path_hash(self.owner), tcx.def_path_hash(id));
            }
            if id.is_local()
                && let Some((imp, _)) = tcx.assoc_parent(id)
                && let Some(target) = self.targets.get_mut(&imp)
            {
                let inside = tcx.is_descendant_of(self.owner, imp);
                // A call from inside a method may use the very same
                // parameter again. A fresh parameter with the same
                // index, or a concrete second type, is not equivalent.
                if let Some(param) = target.parameter {
                    target.valid &= match args.first().and_then(|a| a.as_type()).map(|t| t.kind()) {
                        Some(ty::Adt(def, _)) => def.did() == self.void,
                        Some(ty::Param(t)) if inside && t.index == 0 => {
                            let root = tcx.typeck_root_def_id_local(self.owner.expect_local());
                            tcx.generics_of(root).param_def_id_to_index(tcx, param) == Some(0)
                        }
                        _ => false,
                    };
                }
                target.valid &= !e.span.from_expansion();
                target.outside += usize::from(!inside);
            }
        }
        intravisit::walk_expr(self, e)
    }
}

fn find(tcx: TyCtxt<'_>, report: bool) -> HashMap<DefId, Candidate> {
    let Some(void) = tcx.lang_items().c_void() else { return HashMap::new() };
    let mut targets: HashMap<_, _> = tcx
        .hir_free_items()
        .filter_map(|item| {
            let id = item.owner_id.to_def_id();
            candidate(tcx, id, void).map(|target| (id, target))
        })
        .collect();
    if !targets.is_empty() {
        for owner in tcx.hir_body_owners() {
            References { tcx, owner: owner.to_def_id(), ck: tcx.typeck(owner), targets: &mut targets, void, report }
                .visit_body(tcx.hir_body_owned_by(owner));
        }
    }
    targets.retain(|_, target| target.valid && target.outside > 0);
    targets
}

pub fn discover(tcx: TyCtxt<'_>) {
    if find(tcx, false).values().any(|item| item.parameter.is_some()) {
        println!("local_impl_candidate");
    }
}

struct Paths<'tcx>(TyCtxt<'tcx>, DefId, DefId);
impl<'tcx> Visitor<'tcx> for Paths<'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::All;
    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.0
    }
    fn visit_path(&mut self, p: &hir::Path<'tcx>, _: hir::HirId) {
        if let Res::Def(_, id) = p.res
            && id == self.2
        {
            println!(
                "path\t{:?}\t{}\t{}",
                self.0.def_path_hash(self.1),
                location(self.0, p.span),
                location(self.0, p.span.shrink_to_hi())
            );
        }
        intravisit::walk_path(self, p)
    }
}

// Instantiate only bodies that inherit the implementation's parameters.
// Anonymous argument-position impl Trait parameters use source spellings
// as their diagnostic names. Give them stable method-local ordinals in
// both versions, retaining their identity and distinct positions.
fn project<'tcx>(
    tcx: TyCtxt<'tcx>,
    id: DefId,
    targets: &HashMap<DefId, Candidate>,
    void: ty::Ty<'tcx>,
) -> Option<ty::GenericArgsRef<'tcx>> {
    if !tcx.def_kind(id).has_generics() {
        return None;
    }
    let mut at = id;
    let target = loop {
        if let Some(selected) = targets.get(&at) {
            break selected;
        }
        at = tcx.generics_of(at).parent?;
    };
    Some(ty::GenericArgs::for_item(tcx, id, |p, _| {
        if Some(p.def_id) == target.parameter {
            void.into()
        } else if p.kind.is_synthetic() {
            let ordinal = p.index - u32::from(target.parameter.is_some());
            let name = rustc_span::Symbol::intern(&format!("impl#{ordinal}"));
            ty::Ty::new_param(tcx, p.index, name).into()
        } else {
            tcx.mk_param_from_def(p)
        }
    }))
}

// Include MIR for every body in the crate, its promotions and its
// separate const-evaluation entry. A change in a caller also matters.
fn render<'tcx>(tcx: TyCtxt<'tcx>, targets: &HashMap<DefId, Candidate>, void: ty::Ty<'tcx>) -> Vec<u8> {
    let writer = MirWriter::new(tcx);
    let mut out = Vec::new();
    for &owner in tcx.mir_keys(()) {
        let id = owner.to_def_id();
        writeln!(out, "body {:?}", tcx.def_path_hash(id)).unwrap();
        let projection = project(tcx, id, targets, void);
        let mut write = |body: &mir::Body<'tcx>| {
            if let Some(args) = projection {
                let body = ty::EarlyBinder::bind(tcx, body.clone()).instantiate(tcx, args).skip_norm_wip();
                writer.write_mir_fn(&body, &mut out).unwrap()
            } else {
                writer.write_mir_fn(body, &mut out).unwrap()
            }
        };
        if tcx.is_const_fn(owner) {
            if !matches!(tcx.constness(owner), hir::Constness::Const { always: true }) {
                write(tcx.optimized_mir(owner));
            }
            write(tcx.mir_for_ctfe(owner));
        } else if let Some((value, t)) = tcx.trivial_const(owner) {
            writeln!(out, "const {t} = {};", mir::Const::Val(value, t)).unwrap();
            continue;
        } else {
            write(tcx.instance_mir(ty::InstanceKind::Item(id)));
        }
        for body in tcx.promoted_mir(owner) {
            write(body)
        }
    }
    out
}

impl Callbacks for Inspect {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let targets = find(tcx, true);
        if targets.is_empty() {
            println!("no-local-impl");
            return Compilation::Stop;
        }
        let void = tcx.lang_items().c_void().unwrap();
        for item in tcx.hir_free_items() {
            let id = item.owner_id.to_def_id();
            if let Some(t) = targets.get(&id) {
                let mode = if t.parameter.is_some() { "generic" } else { "concrete" };
                println!(
                    "impl\t{:?}\t{mode}\t{}\t{}",
                    tcx.def_path_hash(id),
                    location(tcx, tcx.def_span(id)),
                    t.outside
                );
                Paths(tcx, id, t.parameter.unwrap_or(void)).visit_item(tcx.hir_item(item));
            }
        }
        println!("instances-complete");
        let bytes = ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!(render(
            tcx,
            &targets,
            tcx.type_of(void).instantiate_identity().skip_norm_wip()
        )));
        QualifiedMir::emit(tcx, &bytes, false)
    }
}
