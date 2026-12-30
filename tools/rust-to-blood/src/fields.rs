//! Structs with a `&mut` field.
//!
//! Blood has no `mut` reference values, so the field is left out of the struct,
//! and a function that takes the struct takes what the field refers to as a
//! `mut` parameter beside it. For that, the place has to be known wherever the
//! struct is used: `beside` has it for each variable, and `sources` for what the
//! expression at hand was made from. A value that could have come from two
//! places, or from an unknown one, is refused.

use std::collections::HashSet;

use rustc_abi::{FIRST_VARIANT, VariantIdx};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::thir::{self, ExprId};
use rustc_middle::ty::{self, Ty, TypeVisitableExt};
use rustc_span::Span;

use crate::exprs::{Cx, Var};
use crate::pats::is_mut_ref;
use crate::tr::{R, Tr, field_name, no};

/// The struct types that a value has or can have in it, each with the places that its `&mut`
/// fields refer to, in their order.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Places(Vec<(DefId, Vec<String>)>);

impl Places {
    fn of(&self, def: DefId) -> Option<&Vec<String>> {
        self.0.iter().find(|p| p.0 == def).map(|p| &p.1)
    }

    /// With those of another value, unless a struct has others there.
    fn with(mut self, other: &Places) -> Option<Self> {
        for (def, list) in &other.0 {
            match self.of(*def) {
                Some(known) if known != list => return None,
                Some(_) => {}
                None => self.0.push((*def, list.clone())),
            }
        }
        Some(self)
    }
}

/// A `&mut` field: its index, its name and what it refers to.
pub type Lent<'tcx> = (usize, String, Ty<'tcx>);

/// A struct with `&mut` fields inside a value: whether it can be changed there, and the fields.
pub type Within<'tcx> = (Ty<'tcx>, ty::Mutability, Vec<Lent<'tcx>>);

fn adt(t: Ty<'_>) -> DefId {
    t.ty_adt_def().unwrap().did()
}

impl<'tcx> Tr<'tcx> {
    /// Whether this is a struct of the crates that are translated.
    pub fn names_local(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Adt(def, _) if def.did().is_local() && def.is_struct())
    }

    /// The `&mut` fields of a struct, or of a reference to one.
    pub fn lent_fields(&self, t: Ty<'tcx>) -> Vec<Lent<'tcx>> {
        if let Some(of) = self.perhaps(t) {
            return vec![(0, "lent".into(), of)];
        }
        let ty::Adt(def, args) = t.peel_refs().kind() else { return Vec::new() };
        if !def.did().is_local() {
            return Vec::new();
        }
        let Some(variant) = self.lent_variant(*def) else { return Vec::new() };
        let fields = def.variant(variant).fields.iter().enumerate();
        fields
            .filter_map(|(i, f)| {
                let t = self.messages(self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args)));
                if def.is_struct()
                    && let Some(of) = self.perhaps(t)
                {
                    return Some((i, field_name(f), of));
                }
                let ty::Ref(_, of, ty::Mutability::Mut) = t.kind() else { return None };
                let plain =
                    !of.is_ref() && !self.is_iterator(*of) && !matches!(of.kind(), ty::Closure(..) | ty::Dynamic(..));
                plain.then(|| (i, field_name(f), *of))
            })
            .collect()
    }

    /// The only variant of a type that can have `&mut` fields. In an enum they have names, and
    /// other fields beside them.
    pub fn lent_variant(&self, def: ty::AdtDef<'tcx>) -> Option<VariantIdx> {
        if def.is_struct() {
            return Some(FIRST_VARIANT);
        }
        let lent = |f: &ty::FieldDef| is_mut_ref(self.tcx.type_of(f.did).instantiate_identity().skip_norm_wip());
        let mut with = def.variants().iter_enumerated().filter(|(_, v)| v.fields.iter().any(lent));
        let (Some((at, variant)), None) = (with.next(), with.next()) else { return None };
        (def.is_enum() && variant.ctor_kind().is_none() && !variant.fields.iter().all(lent)).then_some(at)
    }

    /// The structs with a `&mut` field that are deeper in a value, if their places can be passed beside it:
    /// whether the value lets them be changed, and the fields. No two of one type may be there at once, as in a
    /// list, since they refer to different places.
    pub fn lent_within(&self, t: Ty<'tcx>) -> Option<Vec<Within<'tcx>>> {
        if !self.lent_fields(t).is_empty() {
            return None;
        }
        self.within(t, ty::Mutability::Mut, &mut Vec::new()).filter(|found| !found.is_empty())
    }

    fn within(&self, t: Ty<'tcx>, how: ty::Mutability, open: &mut Vec<Ty<'tcx>>) -> Option<Vec<Within<'tcx>>> {
        if !self.carries(t) {
            return Some(Vec::new());
        }
        if open.contains(&t) || self.is_function_ref(t) || self.perhaps(t).is_some() {
            return None;
        }
        open.push(t);
        let found = self.within_parts(t, how, open);
        open.pop();
        found
    }

    fn within_parts(&self, t: Ty<'tcx>, how: ty::Mutability, open: &mut Vec<Ty<'tcx>>) -> Option<Vec<Within<'tcx>>> {
        let field = |f: &ty::FieldDef, args| self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
        let all = |parts: Vec<Ty<'tcx>>, open: &mut Vec<Ty<'tcx>>| {
            let mut found: Vec<Within<'tcx>> = Vec::new();
            for part in parts {
                for one in self.within(part, how, open)? {
                    if found.iter().any(|f| adt(f.0) == adt(one.0)) {
                        return None;
                    }
                    found.push(one);
                }
            }
            Some(found)
        };
        match t.kind() {
            ty::Ref(_, of, ty::Mutability::Not) => self.within(*of, ty::Mutability::Not, open),
            ty::Ref(_, of, _) => self.within(*of, how, open),
            ty::Tuple(ts) => all(ts.to_vec(), open),
            ty::Adt(def, args) if def.did().is_local() && def.is_struct() => {
                let kept: Vec<_> = self.kept_fields(*def).map(|f| field(f, args)).collect();
                let lent = self.lent_fields(t);
                if lent.is_empty() {
                    return all(kept, open);
                }
                let alone = !kept.iter().any(|&t| self.carries(t) || self.is_function_ref(t));
                alone.then(|| vec![(t, how, lent)])
            }
            ty::Adt(def, args) if def.did().is_local() && def.is_enum() => {
                let mut found: Vec<Within<'tcx>> = Vec::new();
                for variant in def.variants() {
                    for one in all(variant.fields.iter().map(|f| field(f, args)).collect(), open)? {
                        // Only one variant is there, but the places are known by the struct's name.
                        match found.iter().find(|f| adt(f.0) == adt(one.0)) {
                            Some(same) if (same.0, same.1) != (one.0, one.1) => return None,
                            Some(_) => {}
                            None => found.push(one),
                        }
                    }
                }
                Some(found)
            }
            ty::Adt(..) if self.adt_is(t, "Option") || t.is_box() => {
                self.within(crate::models::generic_first(t), how, open)
            }
            _ => None,
        }
    }

    /// Whether such a field is an `Option<&mut T>`: whether there is one stays in the struct.
    pub fn is_perhaps_field(&self, t: Ty<'tcx>, index: usize) -> bool {
        let ty::Adt(def, args) = t.peel_refs().kind() else { return false };
        def.did().is_local()
            && def.is_struct()
            && def.non_enum_variant().fields.iter().nth(index).is_some_and(|f| {
                self.perhaps(self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args))).is_some()
            })
    }

    /// Whether a value of this type has such a struct in it, or is a closure that returns one.
    pub fn carries(&self, t: Ty<'tcx>) -> bool {
        self.carries_(t, true, &mut HashSet::new())
    }

    /// The same without functions in fields.
    pub fn carries_lent(&self, t: Ty<'tcx>) -> bool {
        self.carries_(t, false, &mut HashSet::new())
    }

    fn carries_(&self, t: Ty<'tcx>, functions: bool, seen: &mut HashSet<Ty<'tcx>>) -> bool {
        let part =
            |t: Ty<'tcx>, seen: &mut _| functions && self.is_function_ref(t) || self.carries_(t, functions, seen);
        match t.kind() {
            ty::Ref(_, t, _) => self.carries_(*t, functions, seen),
            ty::Dynamic(..) => functions && !self.object_functions(t).is_empty(),
            ty::Slice(t) | ty::Array(t, _) => part(*t, seen),
            ty::Tuple(ts) => ts.iter().any(|t| part(t, seen)),
            ty::Closure(_, args) => self.carries_(args.as_closure().sig().output().skip_binder(), functions, seen),
            ty::Adt(def, args) if def.did().is_local() => {
                seen.insert(t)
                    && (!self.lent_fields(t).is_empty()
                        || self.kept_fields(*def).any(|f| {
                            let t = self.messages(self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args)));
                            functions && self.field_function(t).is_some() || part(t, seen)
                        }))
            }
            ty::Adt(_, args) => args.types().any(|t| part(t, seen)),
            _ => false,
        }
    }

    /// Whether a field is a `&'static str` that is stored as a text of its own. Blood takes the
    /// copy of a value with a view in it for a view of what it was copied from.
    pub fn owned_text(&self, def: ty::AdtDef<'tcx>, field: &ty::FieldDef) -> bool {
        let t = self.tcx.type_of(field.did).instantiate_identity().skip_norm_wip();
        def.did().is_local()
            && self.tcx.generics_of(def.did()).own_params.is_empty()
            && self.is_copy(self.tcx.type_of(def.did()).instantiate_identity().skip_norm_wip())
            && matches!(t.kind(), ty::Ref(r, of, ty::Mutability::Not) if r.is_static() && of.is_str())
    }

    /// Whether a field is a `&[T]` that is stored as a list of its own. Blood gives no struct with
    /// a slice in it to a function that it doesn't know, to be changed there.
    pub fn owned_list(&self, def: ty::AdtDef<'tcx>, field: &ty::FieldDef) -> bool {
        let t = self.tcx.type_of(field.did).instantiate_identity().skip_norm_wip();
        def.did().is_local()
            && def.is_struct()
            && !self.tcx.generics_of(def.did()).requires_monomorphization(self.tcx)
            && matches!(t.kind(), ty::Ref(_, of, ty::Mutability::Not)
                if of.builtin_index().is_some_and(|item| item.is_scalar()) && of.is_slice())
            && !self.is_copy(self.tcx.type_of(def.did()).instantiate_identity().skip_norm_wip())
            && self.lent_to_pointers().contains(&def.did())
    }

    /// The types in what the crate's function pointers are lent to change.
    pub fn lent_to_pointers(&self) -> &HashSet<DefId> {
        self.pointed.get_or_init(|| {
            let tcx = self.tcx;
            let plain = |t: ty::EarlyBinder<'tcx, _>| t.instantiate_identity().skip_norm_wip();
            let fields =
                |def: ty::AdtDef<'tcx>| def.all_fields().map(|f| plain(tcx.type_of(f.did))).collect::<Vec<_>>();
            let mut left: Vec<Ty<'tcx>> = Vec::new();
            for id in tcx.hir_crate_items(()).definitions() {
                if !matches!(tcx.def_kind(id), DefKind::Struct | DefKind::Enum) {
                    continue;
                }
                for pointer in fields(tcx.adt_def(id)).iter().flat_map(|t| t.walk()).filter_map(|part| part.as_type()) {
                    if pointer.is_fn_ptr() {
                        let inputs = pointer.fn_sig(tcx).skip_binder().inputs().iter();
                        left.extend(inputs.filter(|t| t.ref_mutability() == Some(ty::Mutability::Mut)));
                    }
                }
            }
            let mut found = HashSet::new();
            while let Some(t) = left.pop() {
                for def in t.walk().filter_map(|part| part.as_type()?.ty_adt_def()) {
                    if def.did().is_local() && found.insert(def.did()) {
                        left.extend(fields(def));
                    }
                }
            }
            found
        })
    }

    /// Whether such fields are the only references in a struct.
    pub fn only_owns_text(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Adt(def, args) if def.did().is_local() && def.is_struct()
        && def.all_fields().all(|f| {
            let t = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
            self.owned_text(*def, f) || !t.is_ref() && !self.holds_view(t)
        }))
    }

    /// Whether there is such a field in a value of this type.
    pub fn owns_text(&self, t: Ty<'tcx>) -> bool {
        match t.kind() {
            ty::Array(t, _) => self.owns_text(*t),
            ty::Tuple(ts) => ts.iter().any(|t| self.owns_text(t)),
            ty::Adt(def, args) if def.did().is_local() && self.is_copy(t) => def.all_fields().any(|f| {
                let t = self.messages(self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args)));
                self.owned_text(*def, f) || self.owns_text(t)
            }),
            ty::Adt(_, args) if self.is_copy(t) => args.types().any(|t| self.owns_text(t)),
            _ => false,
        }
    }

    /// Whether a function can call itself, so that it can't be written out where it is called.
    pub fn recurs(&self, def: DefId) -> bool {
        self.leads_to(def, def, false)
    }

    /// Whether what `from` runs can call `def`, also from closures if `inside`.
    pub fn leads_to(&self, from: DefId, def: DefId, inside: bool) -> bool {
        let (mut seen, mut next) = (HashSet::new(), vec![from]);
        while let Some(at) = next.pop() {
            let Some(id) = at.as_local() else { continue };
            if self.tcx.hir_maybe_body_owned_by(id).is_none() {
                // Any implementation of this method could be the one called.
                for of in self.tcx.opt_parent(at).into_iter().flat_map(|of| self.tcx.all_impls(of)) {
                    let found = self.tcx.impl_item_implementor_ids(of).get(&at).copied();
                    if found == Some(def) {
                        return true;
                    }
                    next.extend(found.filter(|d| d.is_local() && seen.insert(*d)));
                }
                continue;
            }
            let Ok((thir, _)) = self.tcx.thir_body(id) else { continue };
            for e in &thir.borrow().exprs {
                if inside
                    && let thir::ExprKind::Closure(of) = &e.kind
                    && seen.insert(of.closure_id.to_def_id())
                {
                    next.push(of.closure_id.to_def_id());
                }
                if let thir::ExprKind::ZstLiteral { .. } = e.kind
                    && let ty::FnDef(called, _) = e.ty.kind()
                {
                    if *called == def {
                        return true;
                    }
                    if called.is_local() && seen.insert(*called) {
                        next.push(*called);
                    }
                }
            }
        }
        false
    }

    /// Whether this is a closure or function that takes such a struct. With the closure written
    /// out too, the places are known in it.
    pub fn closure_takes_lent(&self, t: Ty<'tcx>) -> bool {
        self.closure_takes(t, &|t| self.carries(t))
    }

    /// Whether this is a closure or function that changes a value with a view in it. Blood lends such
    /// a value to a function that it knows, but not to one that is an argument.
    pub fn closure_changes_view(&self, t: Ty<'tcx>) -> bool {
        self.closure_takes(t, &|t| {
            t.ref_mutability() == Some(ty::Mutability::Mut) && t.peel_refs().is_adt() && self.holds_view(t.peel_refs())
        })
    }

    /// Whether this is a closure or function whose result has views in it. Blood takes them for views
    /// that end with the call, so the result of the function that runs it could not have them.
    pub fn closure_gives_view(&self, t: Ty<'tcx>) -> bool {
        let output = match t.peel_refs().kind() {
            ty::Closure(_, args) => args.as_closure().sig().output().skip_binder(),
            ty::FnDef(def, args) if self.tcx.is_mir_available(*def) => {
                self.signature(*def, args.no_bound_vars().unwrap()).output()
            }
            _ => return false,
        };
        self.refers(output)
    }

    fn closure_takes(&self, t: Ty<'tcx>, is: &dyn Fn(Ty<'tcx>) -> bool) -> bool {
        match t.peel_refs().kind() {
            ty::Closure(_, args) => {
                let inputs = args.as_closure().sig().inputs().skip_binder()[0];
                inputs.tuple_fields().iter().any(is)
            }
            ty::FnDef(def, args) if self.tcx.is_mir_available(*def) => {
                let sig = self.signature(*def, args.no_bound_vars().unwrap());
                sig.inputs().iter().any(|&t| is(t))
            }
            ty::Dynamic(..) => self.dyn_signature(self.called_type(t)).is_some_and(|f| f.0.iter().any(|&t| is(t))),
            _ => false,
        }
    }

    /// The Blood name of a function that is not called with arguments beside its own.
    pub fn lone_instance(&mut self, def: DefId, args: ty::GenericArgsRef<'tcx>, span: Span) -> R<String> {
        if self.signature(def, args).inputs().iter().any(|&t| self.carries(t)) {
            return no(span, "this use of a function that takes a struct with a `&mut` field");
        }
        self.beside_receiver(def, args, span)
    }

    /// The same for a function that is given what goes beside its first argument.
    pub fn beside_receiver(&mut self, def: DefId, args: ty::GenericArgsRef<'tcx>, span: Span) -> R<String> {
        let sig = self.signature(def, args);
        if sig.inputs().iter().skip(1).any(|&t| self.carries(t))
            || sig.inputs().iter().any(|&t| self.perhaps(t).is_some())
        {
            return no(span, "this use of a function that takes a struct with a `&mut` field");
        }
        // Such functions are written out where they are called, and here is no call.
        if self.copies_text(def) {
            return no(span, format!("this use of `{}`, whose result Blood ties to it", self.path(def)));
        }
        if self.moves_lent(def) {
            return no(span, format!("this use of `{}`, which moves a view in what it is lent", self.path(def)));
        }
        Ok(self.instance(def, args))
    }

    /// The parts of a tuple parameter with a `&mut` in it: Blood has a parameter for each.
    pub fn apart(&self, t: Ty<'tcx>) -> Option<&'tcx [Ty<'tcx>]> {
        let ty::Tuple(parts) = *t.kind() else { return None };
        let lent = |t: &Ty<'tcx>| t.ref_mutability() == Some(ty::Mutability::Mut);
        let plain = |t: &Ty<'tcx>| {
            let of = if lent(t) { t.peel_refs() } else { *t };
            !self.is_callable(*t)
                && !self.is_iterator(*t)
                && !self.carries(*t)
                && self.perhaps(*t).is_none()
                && self.function_places(*t).is_empty()
                && !self.lends(of)
                && !matches!(t.peel_refs().kind(), ty::Dynamic(..))
        };
        (parts.iter().any(|t| lent(&t)) && parts.iter().all(|t| plain(&t))).then(|| parts.as_slice())
    }

    /// The type of the parameter beside a `t`, for a field that refers to `of`.
    pub fn beside_type(&mut self, t: Ty<'tcx>, of: Ty<'tcx>, span: Span) -> R<(&'static str, String)> {
        self.beside_how(t.ref_mutability().unwrap_or(ty::Mutability::Mut), of, span)
    }

    fn beside_how(&mut self, how: ty::Mutability, of: Ty<'tcx>, span: Span) -> R<(&'static str, String)> {
        let lent = Ty::new_ref(self.tcx, self.tcx.lifetimes.re_erased, of, how);
        self.param_type(lent, span)
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The parameters for the parts of a tuple, their names, and what is to be bound to them.
    #[allow(clippy::type_complexity)]
    pub fn apart_params(
        &mut self,
        pat: Option<&thir::Pat<'tcx>>,
        parts: &[Ty<'tcx>],
        stores: bool,
        span: Span,
    ) -> R<(Vec<String>, Vec<String>, Vec<(thir::Pat<'tcx>, String, Ty<'tcx>)>)> {
        let Some(thir::Pat { kind: thir::PatKind::Leaf { subpatterns }, .. }) = pat else {
            return no(span, "a tuple with a `&mut` that is not taken apart");
        };
        let (mut params, mut names, mut starts) = (Vec::new(), Vec::new(), Vec::new());
        for (i, &t) in parts.iter().enumerate() {
            let sub = subpatterns.iter().find(|p| p.field.as_usize() == i).map(|p| &p.pattern);
            let hint = sub.and_then(|p| p.simple_ident()).map_or("part".to_owned(), |s| s.to_string());
            let shown = self.fresh(&hint);
            let (mode, text) = self.param(t, span)?;
            let mode = if mode.is_empty() && stores && self.tr.holds_view(t) { "move " } else { mode };
            if self.tr.dropped(t) != crate::host::Dropped::Never {
                return no(span, "a tuple with a `&mut` and a value whose drop shows");
            }
            if mode.is_empty() {
                self.fixed.insert(shown.clone());
            }
            if text == "view str" {
                self.see_view(&format!("{shown}: str"));
            }
            params.push(format!("{mode}{shown}: {text}"));
            self.params.push((shown.clone(), t));
            self.given.push((shown.clone(), t));
            if t.is_ref() || self.tr.holds_view(t) {
                names.push(shown.clone());
            }
            match sub.map(|p| &p.kind) {
                None => {}
                Some(thir::PatKind::Binding { mode, var, subpattern: None, .. }) if mode.1.is_not() => {
                    self.vars.insert(var.0, Var::Text(shown));
                }
                Some(_) => starts.push((sub.unwrap().clone(), shown, t)),
            }
        }
        Ok((params, names, starts))
    }

    /// The arguments for the parts of a tuple, as one text.
    fn apart_arg(&mut self, e: ExprId, parts: &[Ty<'tcx>]) -> R<String> {
        let span = self.span(e);
        let thir::ExprKind::Tuple { fields } = &self.thir.clone()[self.peel(e)].kind else {
            return no(span, "a tuple with a `&mut` from a variable");
        };
        let mut texts = self.operands(fields, |cx, i, e| cx.arg(e, parts[i]))?;
        for (text, &t) in texts.iter_mut().zip(parts) {
            if t.ref_mutability() == Some(ty::Mutability::Mut) || text.starts_with("move ") {
                continue;
            }
            // The arguments after this one may change what it is read from.
            if t.is_ref() && !self.tr.by_value(t.peel_refs()) {
                *text = self.settled_place(text)?;
            } else if !crate::exprs::is_literal(text) && !self.fixed.contains(text) {
                let shown = self.tr.ty(t, span)?;
                let name = self.temp("part", &shown, text);
                *text = if self.tr.is_copy(t) { name } else { format!("move {name}") };
            }
        }
        Ok(texts.join(", "))
    }

    /// Whether this is a field that `owned_text` is about.
    pub fn is_owned_text(&self, e: ExprId) -> bool {
        let thir::ExprKind::Field { lhs, name, .. } = &self.thir[self.peel(e)].kind else { return false };
        let ty::Adt(def, _) = self.et(*lhs).kind() else { return false };
        def.is_struct() && self.tr.owned_text(*def, &def.non_enum_variant().fields[*name])
    }

    pub fn is_owned_list(&self, e: ExprId) -> bool {
        let thir::ExprKind::Field { lhs, name, .. } = &self.thir[self.peel(e)].kind else { return false };
        let ty::Adt(def, _) = self.et(*lhs).kind() else { return false };
        def.is_struct() && self.tr.owned_list(*def, &def.non_enum_variant().fields[*name])
    }

    /// Whether this calls a function that returns a `&'static str` and is lent something that it or
    /// the code after it changes. Blood takes the text for a view of that.
    pub fn gives_static_text(&self, e: ExprId) -> bool {
        match &self.thir[self.peel(e)].kind {
            thir::ExprKind::Match { scrutinee, match_source: rustc_hir::MatchSource::TryDesugar(_), .. } => {
                let thir::ExprKind::Call { args, .. } = &self.thir[self.peel(*scrutinee)].kind else { return false };
                args.first().is_some_and(|&a| self.gives_static_text(a))
            }
            thir::ExprKind::Call { fun, args, .. } => {
                let ty::FnDef(def, _) = self.et(*fun).kind() else { return false };
                if self.tr.tcx.def_path_str(*def).starts_with("std::option::Option::<T>::unwrap") {
                    return self.gives_static_text(args[0]);
                }
                let sig = self.tr.tcx.fn_sig(*def).instantiate_identity().skip_norm_wip().skip_binder();
                let text = |t: Ty<'tcx>| matches!(t.kind(), ty::Ref(r, of, _) if r.is_static() && of.is_str());
                def.is_local()
                    && sig.output().walk().any(|a| a.as_type().is_some_and(text))
                    && (sig.inputs().iter().any(|t| t.ref_mutability() == Some(ty::Mutability::Mut))
                        || args.iter().any(|&a| self.et(a).is_ref() && self.changed_after(a, e)))
            }
            _ => false,
        }
    }

    /// What to bind to a text that `gives_static_text` is about: a view of a copy if it is in an `Option`.
    pub fn kept_text(&mut self, value: &str, t: Ty<'tcx>) -> Option<String> {
        if t.is_ref() {
            return t.peel_refs().is_str().then(|| value.to_owned());
        }
        if !self.tr.adt_is(t, "Option") || !crate::models::generic_first(t).peel_refs().is_str() {
            return None;
        }
        let found = self.temp("found", "Option<view str>", value);
        let there = self.temp("there", "bool", &format!("{found} is .Some(_)"));
        let text = self.temp("text", "str", &format!("rs.own_text({found} ?? \"\")"));
        Some(format!("if {there} {{ .Some({text}) }} else {{ .None }}"))
    }

    /// The parameters beside one that is called `shown` and has the type `t`.
    pub fn beside_params(&mut self, shown: &str, t: Ty<'tcx>, span: Span) -> R<Vec<String>> {
        let lent = self.tr.lent_fields(t);
        let mut params = self.function_params(shown, t, span)?;
        if let Some(within) = self.tr.lent_within(t) {
            let mut places = Vec::new();
            for (of, how, lent) in within {
                let mut list = Vec::new();
                for (_, name, of) in lent {
                    let name = self.fresh(&name);
                    let (mode, text) = self.tr.beside_how(how, of, span)?;
                    params.push(format!("{mode}{name}: {text}"));
                    list.push(name);
                }
                places.push((adt(of), list));
            }
            self.beside.insert(shown.to_owned(), Some(Places(places)));
            return Ok(params);
        }
        let ty::Adt(def, _) = t.peel_refs().kind() else { return Ok(params) };
        let mut list = Vec::new();
        for (_, field, of) in lent {
            let name = self.fresh(&field);
            // The functions beside what the field refers to.
            self.same_function(&format!("{shown}.{field}"), &name);
            let (mode, text) = self.tr.beside_type(t, of, span)?;
            params.push(format!("{mode}{name}: {text}"));
            list.push(name);
        }
        if !list.is_empty() {
            self.beside.insert(shown.to_owned(), Some(Places(vec![(def.did(), list)])));
        }
        Ok(params)
    }

    /// An argument; a struct that is made for the call is put into a variable, to know what its fields refer to.
    pub fn struct_arg(&mut self, e: ExprId, t: Ty<'tcx>) -> R<String> {
        if let Some(parts) = self.tr.apart(t) {
            return self.apart_arg(e, parts);
        }
        if self.tr.lent_fields(t).is_empty() && self.tr.lent_within(t).is_none() {
            return self.arg(e, t);
        }
        self.with_sources(|cx| {
            let text = cx.arg(e, t)?;
            // `Kind.Variant` looks like a place.
            let kind = cx.tr.ty(t.peel_refs(), cx.span(e)).ok();
            let made = kind.is_some_and(|k| text.strip_prefix(&k).is_some_and(|v| v.starts_with('.')));
            let named = cx.is_path(&text) && !made;
            if cx.source().is_none() || named || cx.places_of(&text).is_some() {
                return Ok(text);
            }
            if text.starts_with("mut ") || text.starts_with("move ") {
                return Ok(text);
            }
            let shown = cx.tr.ty(t.peel_refs(), cx.span(e))?;
            let name = cx.temp("made", &shown, &text);
            let source = cx.source();
            cx.beside.insert(name.clone(), source);
            Ok(if t.is_ref() || cx.tr.is_copy(t) { name } else { format!("move {name}") })
        })
    }

    /// The arguments with those for the `&mut` fields put beside their structs.
    pub fn beside_args(&mut self, texts: Vec<String>, inputs: &[Ty<'tcx>], span: Span) -> R<Vec<String>> {
        let mut out = Vec::new();
        for (text, &t) in texts.into_iter().zip(inputs) {
            let lent = self.tr.lent_fields(t);
            let place = text.trim_start_matches("mut ").trim_start_matches("move ").to_owned();
            out.push(text);
            out.extend(self.function_args(&place, t, span)?);
            for (inner, how, lent) in self.tr.lent_within(t).unwrap_or_default() {
                for (at, (_, _, of)) in lent.into_iter().enumerate() {
                    let lent = self.lent_to_(&place, adt(inner), at, span)?;
                    let (mode, _) = self.tr.beside_how(how, of, span)?;
                    out.push(format!("{mode}{lent}"));
                }
            }
            if lent.is_empty() {
                continue;
            }
            for (at, (_, _, of)) in lent.into_iter().enumerate() {
                let lent = self.lent_to(&place, t, at, span)?;
                let (mode, _) = self.tr.beside_type(t, of, span)?;
                out.push(format!("{mode}{lent}"));
            }
        }
        Ok(out)
    }

    /// What the `at`th `&mut` field of the struct at `place` refers to.
    fn lent_to(&self, place: &str, t: Ty<'tcx>, at: usize, span: Span) -> R<String> {
        self.lent_to_(place, adt(t.peel_refs()), at, span)
    }

    fn lent_to_(&self, place: &str, def: DefId, at: usize, span: Span) -> R<String> {
        match &self.places_of(place) {
            Some(Some(places)) if let Some(list) = places.of(def) => Ok(list[at].clone()),
            _ => no(span, "a struct whose `&mut` field refers to a place that is not known here"),
        }
    }

    /// Where the reference in the `Option<&mut T>` that is called `name` leads.
    pub fn lent_perhaps(&self, name: &str) -> Option<String> {
        if let Some((base, field)) = name.rsplit_once('.') {
            // A field of a struct.
            let places = self.beside.get(base)?.as_ref()?;
            let [(def, list)] = &places.0[..] else { return None };
            let t = self.tr.tcx.type_of(*def).instantiate_identity().skip_norm_wip();
            let at = self.tr.lent_fields(t).iter().position(|f| f.1 == field)?;
            return list.get(at).cloned();
        }
        self.beside.get(name)?.as_ref().map(|places| places.0[0].1[0].clone())
    }

    pub fn lend_perhaps(&mut self, name: &str, t: Ty<'tcx>, place: String) {
        let ty::Adt(def, _) = t.kind() else { return };
        self.beside.insert(name.to_owned(), Some(Places(vec![(def.did(), vec![place])])));
    }

    fn places_of(&self, place: &str) -> Option<Option<Places>> {
        let mut ends: Vec<usize> = place.match_indices(['.', '[']).map(|m| m.0).collect();
        ends.push(place.len());
        ends.into_iter().rev().find_map(|end| self.beside.get(&place[..end]).cloned())
    }

    /// The place that `value.field` stands for, if it is a `&mut` field.
    pub fn lent_field(&mut self, value: &str, t: Ty<'tcx>, index: usize, span: Span) -> R<Option<String>> {
        let Some(at) = self.tr.lent_fields(t).iter().position(|f| f.0 == index) else { return Ok(None) };
        if self.tr.is_perhaps_field(t, index) {
            return no(span, "an `Option<&mut T>` field in this position");
        }
        self.lent_to(value, t, at, span).map(Some)
    }

    /// Whether this is a pattern for an enum with `&mut` fields that changes nothing else of it.
    pub fn reads_lent_variant(&self, pat: &thir::Pat<'tcx>, t: Ty<'tcx>) -> bool {
        let (pat, t) = crate::pats::deref(pat, t);
        let thir::PatKind::Variant { adt_def, variant_index, subpatterns, .. } = &pat.kind else { return false };
        if !adt_def.did().is_local() || !adt_def.is_enum() || self.tr.lent_variant(*adt_def) != Some(*variant_index) {
            return false;
        }
        let lent = self.tr.lent_fields(t);
        subpatterns.iter().filter(|sub| lent.iter().all(|l| l.0 != sub.field.as_usize())).all(|sub| {
            let mut read = true;
            sub.pattern.walk_always(|p| {
                if let thir::PatKind::Binding { var, ty, .. } = &p.kind {
                    read &= !is_mut_ref(self.mono(*ty)) || self.only_read(var.0);
                }
            });
            read
        })
    }

    /// The name in a pattern for the `&mut` field of the enum at `place` stands for what that refers to.
    pub fn bind_lent_part(&mut self, pat: &thir::Pat<'tcx>, place: &str, t: Ty<'tcx>, index: usize) -> R<bool> {
        let span = pat.span.source_callsite();
        let Some(at) = self.tr.lent_fields(t).iter().position(|f| f.0 == index) else { return Ok(false) };
        match &pat.kind {
            thir::PatKind::Wild => {}
            thir::PatKind::Binding { var, subpattern: None, .. } => {
                let lent = self.lent_to(place, t, at, span)?;
                self.vars.insert(var.0, Var::Text(lent));
            }
            _ => return no(span, "a pattern for what a `&mut` in an enum refers to"),
        }
        Ok(true)
    }

    /// Places for a variant that has none of the `&mut` fields. Nothing reads them.
    pub fn no_places(&mut self, t: Ty<'tcx>, span: Span) -> R<()> {
        let mut list = Vec::new();
        for (_, name, of) in self.tr.lent_fields(t) {
            let (shown, empty) = (self.tr.ty(of, span)?, self.empty_value(of, span)?);
            let key = format!("no {name} of {t}");
            if !self.tables.contains_key(&key) {
                let name = self.fresh(&format!("no_{name}"));
                self.tops.push(format!("let {name}: {shown} = {empty}"));
                self.tables.insert(key.clone(), name);
            }
            list.push(self.tables[&key].clone());
        }
        self.made_with(t, list);
        Ok(())
    }

    fn empty_value(&mut self, t: Ty<'tcx>, span: Span) -> R<String> {
        match t.kind() {
            ty::Adt(def, _) if def.did().is_local() && def.is_enum() => self.empty_variant(t, span),
            _ => self.zero(t, span),
        }
    }

    /// Note what the value at hand refers to, now that it is in a variable.
    pub fn sourced(&mut self, name: &str, t: Ty<'tcx>) {
        if self.tr.carries(t) && self.places_of(name).is_none() {
            let source = self.source();
            self.beside.insert(name.to_owned(), source);
        }
    }

    /// Bind a part of a pattern for the struct at `base` that is for a `&mut` field.
    pub fn bind_lent_field(&mut self, pat: &thir::Pat<'tcx>, base: &str, t: Ty<'tcx>, index: usize) -> R<bool> {
        let span = pat.span.source_callsite();
        let lent = self.tr.lent_fields(t);
        let Some(at) = lent.iter().position(|f| f.0 == index).filter(|_| self.tr.names_local(t)) else {
            return Ok(false);
        };
        if matches!(pat.kind, thir::PatKind::Wild) {
            return Ok(true);
        }
        let place = self.lent_to(base, t, at, span)?;
        let of = self.mono(pat.ty);
        if !self.tr.is_perhaps_field(t, index) {
            self.bind(pat, &place, of)?;
            return Ok(true);
        }
        let thir::PatKind::Binding { name, mode, var, subpattern: None, .. } = &pat.kind else {
            return no(span, "this pattern for an `Option<&mut T>` field");
        };
        if mode.0 != rustc_ast::ByRef::No {
            return no(span, "a reference to an `Option<&mut T>` field");
        }
        let there = self.temp(name.as_str(), "bool", &format!("{base}.{}", lent[at].1));
        self.fixed.insert(there.clone());
        self.lend_perhaps(&there, of, place);
        self.vars.insert(var.0, Var::Text(there));
        Ok(true)
    }

    /// Note that a struct was made whose `&mut` fields refer to `list`.
    pub fn made_with(&mut self, t: Ty<'tcx>, list: Vec<String>) {
        let ty::Adt(def, _) = t.kind() else { return };
        self.sources.push(Some(Places(vec![(def.did(), list)])));
    }

    /// Note that a variable or a part of it is read.
    pub fn read_lender(&mut self, text: &str, t: Ty<'tcx>) {
        if let Some(known) = self.places_of(text) {
            self.sources.push(known);
        } else if self.tr.carries(t) && self.tr.function_places(t).is_empty() {
            self.sources.push(None);
        }
    }

    /// Run `f`, whose variables take their places only from what it reads and makes.
    pub fn with_sources<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let mut outer = std::mem::take(&mut self.sources);
        let done = f(self);
        outer.append(&mut self.sources);
        self.sources = outer;
        done
    }

    /// The only places that the value at hand can have come with.
    fn source(&self) -> Option<Places> {
        let first = self.sources.first()?.clone()?;
        self.sources.iter().try_fold(first, |all, s| all.with(s.as_ref()?))
    }

    /// Note the places of the variables that a pattern has bound.
    pub fn note_places(&mut self, pat: &thir::Pat<'tcx>) {
        if self.sources.is_empty() {
            return;
        }
        let mut bound = Vec::new();
        pat.walk_always(|p| {
            if let thir::PatKind::Binding { var, ty, .. } = &p.kind {
                bound.push((var.0, *ty));
            }
        });
        for (var, t) in bound {
            // The pattern may be a generic callee's, whose types are not known here.
            if let Some(Var::Text(text)) = self.vars.get(&var)
                && self.places_of(text).is_none()
                && (t.has_param() || self.tr.carries(self.mono(t)))
            {
                let text = text.trim_start_matches("move ").to_owned();
                let source = self.source();
                self.beside.insert(text, source);
            }
        }
    }

    /// The variables inside a block that is complete end with it, and so do the places that need them.
    pub fn end_block(&mut self, line: &str) {
        if self.sources.is_empty() && self.beside.is_empty() || !line.contains('\n') {
            return;
        }
        // The part of a line that can have new names in it.
        let names = |line: &str| {
            let rest = line.trim_start();
            let made =
                rest.strip_prefix("let ").and_then(|l| Some(l.split_once(" = ")?.0.split(": ").next()?.to_owned()));
            let turn = || Some(rest.strip_prefix("for ")?.split_once(" in ")?.0.to_owned());
            made.or_else(turn).or_else(|| Some(rest.split_once(" => ")?.0.to_owned()))
        };
        let first = line.starts_with("for ").then(|| names(line)).flatten();
        let ended: Vec<String> = line.lines().skip(1).filter_map(names).chain(first).collect();
        let word = |c: char| !c.is_alphanumeric() && c != '_';
        let ended: HashSet<&str> =
            ended.iter().flat_map(|l| l.split(word)).filter(|w| w.starts_with(|c: char| c.is_alphabetic())).collect();
        self.forget_places(|place| place.split(word).any(|w| ended.contains(w)));
    }

    fn forget_places(&mut self, gone: impl Fn(&str) -> bool) {
        let any = |known: &Option<Places>| known.iter().flat_map(|p| &p.0).flat_map(|p| &p.1).any(|at| gone(at));
        self.sources.iter_mut().chain(self.beside.values_mut()).filter(|s| any(s)).for_each(|s| *s = None);
    }

    /// What went back with `line` was lent in a variable, which a `&mut` field can't refer to from here on.
    pub fn end_places(&mut self, line: &str) {
        let Some(name) = line.split_once(" = .Some(").and_then(|(_, back)| back.strip_suffix(')')) else { return };
        let name = name.trim_start_matches("move ").to_owned();
        self.forget_places(|at| at.split(['.', '[']).next() == Some(&name));
    }

    /// Note that `new` takes the value of the variable `old`.
    pub fn same_places(&mut self, old: &str, new: &str) {
        if let Some(known) = self.beside.get(old).cloned() {
            self.beside.insert(new.to_owned(), known);
        }
    }

    /// Refuse to put a struct from elsewhere where one with other places was.
    pub fn check_places(&mut self, place: &str, t: Ty<'tcx>, span: Span) -> R<()> {
        if !self.tr.carries(t) {
            return Ok(());
        }
        match (self.places_of(place), self.source()) {
            (Some(Some(old)), Some(new)) if old == new => Ok(()),
            _ => no(span, "assigning a struct with a `&mut` field"),
        }
    }

    /// Refuse a `std` call that could put one such struct in the place of another.
    pub fn check_exchange(&mut self, args: &[ExprId], span: Span) -> R<()> {
        let types: Vec<_> = args.iter().map(|&a| self.et(a)).filter(|&t| self.tr.carries(t)).collect();
        if types.len() > 1 && types.iter().any(|t| t.ref_mutability() == Some(ty::Mutability::Mut)) {
            return no(span, "a call that can exchange structs with a `&mut` field");
        }
        Ok(())
    }
}
