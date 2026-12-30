//! `bald_parallel_write::image::ImageMut`, and `append_bytes` beside it, by their exact paths.
//!
//! An `ImageMut` is a `[u8]` that several writers can share. Its own functions are safe, and those of a
//! slice in all but the message of a wrong index, so here it is that slice. What shares one is refused.
use crate::exprs::{Cx, inner};
use crate::tr::{R, Tr, no};
use rustc_ast::Mutability;
use rustc_hir::def_id::DefId;
use rustc_middle::thir::{ExprId, ExprKind, PatKind, StmtKind, Thir};
use rustc_middle::ty::fast_reject::SimplifiedType;
use rustc_middle::ty::{self, Ty, TyCtxt};

const IMAGE: &str = "bald_parallel_write::image::ImageMut";

impl<'tcx> Tr<'tcx> {
    pub fn is_image(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Adt(def, _) if def.did().is_local() && self.path(def.did()) == IMAGE)
    }

    /// The function of an `ImageMut` with this name.
    fn image_function(&self, def: DefId) -> Option<&str> {
        let tcx = self.tcx;
        let of = tcx.inherent_impl_of_assoc(def)?;
        let is = def.is_local() && self.is_image(tcx.type_of(of).instantiate_identity().skip_norm_wip());
        is.then(|| tcx.item_name(def)).map(|name| match name.as_str() {
            "new" => "new",
            "len" => "len",
            "is_empty" => "is_empty",
            "get" => "get",
            "get_mut" => "get_mut",
            _ => "",
        })
    }

    /// Whether it only gives a value, or a part of what it is lent.
    pub fn image_gives(&self, def: DefId) -> bool {
        self.image_function(def).is_some_and(|name| !name.is_empty())
    }

    /// Calls the functions of slices and lists in place of these. A variable with one is a `&mut [u8]`.
    pub fn without_images(&self, thir: &mut Thir<'tcx>) -> R<()> {
        let tcx = self.tcx;
        let lent = Ty::new_mut_ref(tcx, tcx.lifetimes.re_erased, Ty::new_slice(tcx, tcx.types.u8));
        for s in thir.stmts.indices() {
            let StmtKind::Let { pattern, initializer: Some(init), .. } = &mut thir.stmts[s].kind else { continue };
            let PatKind::Binding { ty, mode, subpattern: None, .. } = &mut pattern.kind else { continue };
            if !self.is_image(*ty) {
                continue;
            }
            (*ty, mode.1, pattern.ty) = (lent, Mutability::Not, lent);
            let made = (thir.exprs.indices()).find(|&e| {
                let e = &thir.exprs[e];
                e.span == thir.exprs[*init].span && matches!(e.kind, ExprKind::Call { .. })
            });
            let made = made.filter(|&e| {
                let ExprKind::Call { ty, .. } = &thir.exprs[e].kind else { return false };
                matches!(*ty.kind(), ty::FnDef(def, _) if self.image_function(def) == Some("new"))
            });
            let Some(made) = made else { return no(thir.exprs[*init].span, "an `ImageMut` that is not made here") };
            let ExprKind::Call { args, .. } = &thir.exprs[made].kind else { unreachable!() };
            *init = args[0];
        }
        for e in thir.exprs.indices() {
            let span = thir[e].span;
            if let ExprKind::VarRef { .. } | ExprKind::UpvarRef { .. } = &thir[e].kind
                && self.is_image(thir[e].ty)
            {
                let mut variable = thir[e].clone();
                variable.ty = lent;
                let arg = thir.exprs.push(variable);
                thir.exprs[e].kind = ExprKind::Deref { arg };
                continue;
            }
            if let ExprKind::Assign { lhs, .. } = thir[e].kind
                && self.is_image(thir[lhs].ty)
            {
                return no(span, "another image in the place of an `ImageMut`");
            }
            let ExprKind::Call { ty: of, fun, args, .. } = &thir[e].kind else { continue };
            let (fun, ty::FnDef(def, _)) = (*fun, *of.kind()) else { continue };
            let u8 = tcx.types.u8;
            let (to, given): (Ty<'tcx>, Vec<ExprId>) = match self.image_function(def) {
                Some("new") => {
                    let arg = args[0];
                    thir.exprs[e].kind = ExprKind::Deref { arg };
                    thir.exprs[e].ty = Ty::new_slice(tcx, u8);
                    continue;
                }
                Some("") => return no(span, "an image that several can write at once, which is raw memory"),
                Some(name) => {
                    let Some(to) = slice_function(tcx, name) else { continue };
                    let types: &[ty::GenericArg<'tcx>] = match name {
                        "get" | "get_mut" => &[u8.into(), thir[args[1]].ty.into()],
                        _ => &[u8.into()],
                    };
                    (Ty::new_fn_def(tcx, to, ty::Binder::dummy(tcx.mk_args(types))), args.to_vec())
                }
                None if def.is_local() && self.path(def) == "bald_parallel_write::append_bytes" => {
                    if !matches!(thir[inner(thir, args[0])].kind, ExprKind::VarRef { .. } | ExprKind::UpvarRef { .. }) {
                        continue;
                    }
                    let ty::Adt(list, types) = thir[args[1]].ty.peel_refs().kind() else { continue };
                    let functions = tcx.inherent_impls(list.did()).iter();
                    let mut functions = functions.flat_map(|&i| tcx.associated_items(i).in_definition_order());
                    let Some(to) = functions.find(|i| i.name().as_str() == "extend_from_slice") else { continue };
                    (Ty::new_fn_def(tcx, to.def_id, ty::Binder::dummy(*types)), args[1..].to_vec())
                }
                None => continue,
            };
            thir.exprs[fun].ty = to;
            if let ExprKind::Call { ty, args, .. } = &mut thir.exprs[e].kind {
                *ty = to;
                *args = given.into();
            }
        }
        Ok(())
    }
}

fn slice_function(tcx: TyCtxt<'_>, name: &str) -> Option<DefId> {
    let mut functions =
        tcx.incoherent_impls(SimplifiedType::Slice).iter().flat_map(|&i| tcx.associated_items(i).in_definition_order());
    functions.find(|i| i.name().as_str() == name).map(|i| i.def_id)
}

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether `fun` is the `[]` of an `ImageMut`.
    pub fn indexes_image(&self, fun: ExprId) -> bool {
        matches!(self.et(fun).kind(), ty::FnDef(_, args)
            if args.skip_binder().types().next().is_some_and(|t| self.tr.is_image(t)))
    }
}
