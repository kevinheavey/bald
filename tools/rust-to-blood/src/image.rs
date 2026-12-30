//! `bald_parallel_write::image::ImageMut`: an output file's bytes, indexed by offset.
//!
//! Bald's handle holds a pointer, as several writers can share one image. A handle that is made of a
//! `&mut [u8]` has the image alone, and does what the slice does. So the type is that slice here, and
//! its methods are the slice's. What shares an image is refused.
use crate::exprs::Cx;
use crate::tr::Tr;
use rustc_hir::def_id::DefId;
use rustc_middle::thir::{ExprId, ExprKind};
use rustc_middle::ty::fast_reject::SimplifiedType;
use rustc_middle::ty::{self, GenericArgsRef, Ty};

const IMAGE: &str = "bald_parallel_write::image::ImageMut";

impl<'tcx> Tr<'tcx> {
    pub fn is_image(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Adt(def, _)
            if self.tcx.item_name(def.did()).as_str() == "ImageMut" && self.path(def.did()) == IMAGE)
    }

    /// The method of an image that this is.
    fn image_method(&self, def: DefId) -> Option<String> {
        let parent = self.tcx.opt_parent(def)?;
        let own = matches!(self.tcx.def_kind(parent), rustc_hir::def::DefKind::Impl { of_trait: false })
            && self.is_image(self.tcx.type_of(parent).instantiate_identity().skip_norm_wip());
        own.then(|| self.tcx.item_name(def).to_string())
    }

    /// What a function of an image is for a slice.
    pub fn image_function(&self, def: DefId, args: GenericArgsRef<'tcx>) -> Option<Ty<'tcx>> {
        let tcx = self.tcx;
        let bytes = Ty::new_slice(tcx, tcx.types.u8);
        if let Some(method) = self.image_method(def) {
            let of = tcx.incoherent_impls(SimplifiedType::Slice).iter();
            let mut found = of.flat_map(|i| tcx.associated_items(*i).in_definition_order());
            let found = found.find(|i| i.is_fn() && i.name().as_str() == method)?.def_id;
            let list: Vec<ty::GenericArg<'tcx>> = match method.as_str() {
                "len" | "is_empty" => vec![bytes.builtin_index()?.into()],
                "get" | "get_mut" => {
                    let range = tcx.fn_sig(def).instantiate_identity().skip_binder().inputs()[1];
                    vec![bytes.builtin_index()?.into(), range.into()]
                }
                _ => return None,
            };
            return Some(Ty::new_fn_def(tcx, found, ty::Binder::dummy(tcx.mk_args(&list))));
        }
        args.types().any(|t| self.is_image(t)).then(|| {
            let list = args.iter().map(|a| match a.as_type() {
                Some(t) if self.is_image(t) => bytes.into(),
                _ => a,
            });
            Ty::new_fn_def(tcx, def, ty::Binder::dummy(tcx.mk_args(&list.collect::<Vec<_>>())))
        })
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The `&mut [u8]` that `ImageMut::new` takes.
    pub fn image_of(&self, e: ExprId) -> Option<ExprId> {
        let ExprKind::Call { fun, args, .. } = &self.thir[self.peel(e)].kind else { return None };
        let ty::FnDef(def, _) = *self.et(*fun).kind() else { return None };
        (self.tr.image_method(def)? == "new").then(|| args[0])
    }
}
