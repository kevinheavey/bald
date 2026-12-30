//! A `&dyn Trait` made from a struct with a `&dyn Fn` in it.
//!
//! Blood stores no function, so it is passed beside the struct, and beside the object too. An object
//! made from another type has a function beside it that is never called.
use crate::exprs::Cx;
use crate::tr::{R, Tr};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

/// The functions of an object: the part of it, the struct and the field.
#[derive(Clone)]
pub struct Beside<'tcx> {
    pub part: String,
    pub holder: Ty<'tcx>,
    pub field: String,
    /// The type of the field.
    pub of: Ty<'tcx>,
}

impl<'tcx> Tr<'tcx> {
    /// The functions that can be in what this `dyn Trait` refers to.
    pub fn object_functions(&self, t: Ty<'tcx>) -> Vec<Beside<'tcx>> {
        let ty::Dynamic(list, _) = t.kind() else { return Vec::new() };
        let Some(id) = list.principal_def_id().filter(|_| self.is_object(t)) else { return Vec::new() };
        if let Some(known) = self.object_functions.borrow().get(&id) {
            return known.clone();
        }
        let found: Vec<_> = self.function_holders().iter().filter(|b| self.implements(b.holder, id)).cloned().collect();
        self.object_functions.borrow_mut().insert(id, found.clone());
        found
    }

    fn implements(&self, t: Ty<'tcx>, id: DefId) -> bool {
        let tcx = self.tcx;
        let Some(method) = tcx.associated_items(id).in_definition_order().find(|i| i.is_fn()) else { return false };
        // Such a method with parameters of its own would need them here.
        tcx.generics_of(id).own_params.len() == 1
            && !tcx.generics_of(method.def_id).own_requires_monomorphization()
            && ty::Instance::try_resolve(tcx, self.env(), method.def_id, tcx.mk_args(&[t.into()]))
                .is_ok_and(|found| found.is_some())
    }

    /// The structs without type parameters that have a `&dyn Fn` as a field.
    fn function_holders(&self) -> &Vec<Beside<'tcx>> {
        self.function_holders.get_or_init(|| {
            let tcx = self.tcx;
            let structs = tcx.hir_crate_items(()).definitions().filter(|&d| tcx.def_kind(d) == DefKind::Struct);
            let mut found = Vec::new();
            for def in structs {
                if tcx.generics_of(def).requires_monomorphization(tcx) {
                    continue;
                }
                let holder = tcx.type_of(def).instantiate_identity().skip_norm_wip();
                let holder = tcx.erase_and_anonymize_regions(holder);
                let ty::Adt(adt, args) = holder.kind() else { continue };
                for f in &adt.non_enum_variant().fields {
                    let of = tcx.normalize_erasing_regions(self.env(), f.ty(tcx, args));
                    if self.is_function_ref(of) {
                        let field = crate::tr::field_name(f);
                        let part = format!(".{}.{field}", tcx.item_name(def.to_def_id()));
                        found.push(Beside { part, holder, field, of });
                    }
                }
            }
            found
        })
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// An object, in a variable that has the functions beside it. `from` is the type of `text`.
    pub fn object_beside(&mut self, object: String, text: &str, from: Ty<'tcx>, t: Ty<'tcx>, span: Span) -> R<String> {
        let list = self.tr.object_functions(t);
        if list.is_empty() {
            return Ok(object);
        }
        let shown = self.tr.ty(t, span)?;
        let name = self.temp("object", &shown, &object);
        let from = self.tr.tcx.erase_and_anonymize_regions(from);
        for beside in list {
            let clo = if beside.holder == from {
                let place = format!("{text}.{}", beside.field);
                let Some(clo) = self.function_at(&place) else {
                    return crate::tr::no(span, format!("a `{from}` whose function is not known here"));
                };
                clo
            } else {
                self.missing_function(self.tr.dyn_signature(self.tr.called_type(beside.of)).unwrap(), span)?
            };
            self.functions.insert(format!("{name}{}", beside.part), clo);
        }
        Ok(name)
    }

    /// Whether all functions in a value are passed beside an object made from it.
    pub fn goes_beside(&self, from: Ty<'tcx>, t: Ty<'tcx>) -> bool {
        let from = self.tr.tcx.erase_and_anonymize_regions(from);
        let has = self.tr.object_functions(t).iter().filter(|b| b.holder == from).count();
        has > 0 && has == self.tr.function_places(from).len() && self.tr.all_beside(from)
    }
}
