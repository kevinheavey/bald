//! Functions that a cell or list keeps, as in `Mutex<Option<Box<dyn FnOnce() -> T>>>`.
//!
//! Blood stores no function. Most of Bald's crates only pass on a struct with such a cell in it,
//! and make none of its functions. So the type of the function is one without a value there, and
//! what makes such a function is refused.
use crate::exprs::{Clo, Cx};
use crate::tr::{R, Tr};
use rustc_hir::def::DefKind;
use rustc_middle::thir::ExprId;
use rustc_middle::ty::fast_reject::DeepRejectCtxt;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use std::collections::HashSet;

impl<'tcx> Tr<'tcx> {
    /// Whether this is a `Box` of a function whose type a cell or list of a struct has.
    pub fn is_stored_function(&self, t: Ty<'tcx>) -> bool {
        let Some(of) = t.boxed_ty() else { return false };
        let ty::Dynamic(list, _) = of.kind() else { return false };
        let Some((inputs, output)) = self.dyn_signature(of) else { return false };
        self.stored_functions().iter().any(|&stored| {
            let ty::Dynamic(other, _) = stored.kind() else { return false };
            let Some((of_inputs, of_output)) = self.dyn_signature(stored) else { return false };
            let same = |a, b| DeepRejectCtxt::relate_rigid_infer(self.tcx).types_may_unify(a, b);
            list.principal_def_id() == other.principal_def_id()
                && inputs.len() == of_inputs.len()
                && inputs.iter().chain([&output]).zip(of_inputs.iter().chain([&of_output])).all(|(&a, &b)| same(a, b))
        })
    }

    /// The `dyn Fn` in the cells and lists of structs, as these write them.
    fn stored_functions(&self) -> &Vec<Ty<'tcx>> {
        self.stored.get_or_init(|| {
            let tcx = self.tcx;
            let (mut found, mut seen) = (Vec::new(), HashSet::new());
            for id in tcx.hir_crate_items(()).definitions() {
                if matches!(tcx.def_kind(id), DefKind::Struct | DefKind::Enum) {
                    self.stored_in(
                        tcx.type_of(id).instantiate_identity().skip_norm_wip(),
                        false,
                        &mut seen,
                        &mut found,
                    );
                }
            }
            found
        })
    }

    fn stored_in(&self, t: Ty<'tcx>, within: bool, seen: &mut HashSet<(Ty<'tcx>, bool)>, found: &mut Vec<Ty<'tcx>>) {
        if !seen.insert((t, within)) || seen.len() > 50_000 {
            return;
        }
        match t.kind() {
            ty::Ref(_, of, _) => self.stored_in(*of, within, seen, found),
            ty::Slice(of) | ty::Array(of, _) => self.stored_in(*of, true, seen, found),
            ty::Tuple(ts) => ts.iter().for_each(|t| self.stored_in(t, within, seen, found)),
            ty::Adt(..) if let Some(of) = t.boxed_ty() => {
                if within && self.dyn_signature(of).is_some() {
                    found.push(of);
                } else {
                    self.stored_in(of, within, seen, found);
                }
            }
            ty::Adt(def, args) if def.did().is_local() => {
                for field in def.all_fields() {
                    self.stored_in(field.ty(self.tcx, args).skip_norm_wip(), within, seen, found);
                }
            }
            ty::Adt(_, args) => {
                let within = within || !self.adt_is(t, "Option");
                args.types().for_each(|t| self.stored_in(t, within, seen, found));
            }
            _ => {}
        }
    }

    /// The type of such a function.
    pub fn stored_type(&mut self, t: Ty<'tcx>) -> String {
        let of = self.tcx.erase_and_anonymize_regions(t.boxed_ty().unwrap());
        // `Send` and `Sync` make no difference.
        let ty::Dynamic(list, _) = of.kind() else { unreachable!() };
        let (inputs, output) = self.dyn_signature(of).unwrap();
        let key = format!("stored {:?} {inputs:?} {output:?}", list.principal_def_id());
        if let Some(name) = self.known_helper(&key) {
            return name;
        }
        let name = format!("Stored_{}", self.short(output));
        let name = self.reserve_helper(key, name);
        let text = format!(
            "/// A stored function. Nothing here makes one, so there is no value of this type.\npub enum {name} {{\nUnmade\n}}\n"
        );
        self.type_text.insert(name.clone(), text);
        name
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The call of a stored function: getting it can panic, but never gives one.
    pub fn stored_call(&mut self, function: ExprId, span: Span) -> R<Option<(Clo<'tcx>, Vec<(String, Ty<'tcx>)>)>> {
        let t = self.et(function);
        if !self.tr.is_stored_function(t) {
            return Ok(None);
        }
        let value = self.val(function)?;
        let shown = self.tr.ty(t, span)?;
        self.temp("function", &shown, &value);
        let output = self.tr.dyn_signature(t.boxed_ty().unwrap()).unwrap().1;
        let name = format!("rs.panic<{}>", self.tr.ty(output, span)?);
        let message = Ty::new_static_str(self.tr.tcx);
        let clo = Clo::Param { name, inputs: vec![message], output };
        Ok(Some((clo, vec![("\"nothing makes this function\"".to_owned(), message)])))
    }
}
