//! What refused functions call, translated on its own.
//!
//! A generic function is translated for a caller. If that caller is refused for a reason of its
//! own, nothing is known about what it calls. The bodies of refused functions still tell with
//! which types they call it, so those instances get a package of their own, beside the one of the
//! crate. No test runs them. `check.py` counts one only if Blood accepts it and all that it calls.
use crate::exprs::thir_of;
use crate::tr::Tr;
use rustc_hir::def::DefKind;
use rustc_middle::thir::visit::{Visitor, walk_expr};
use rustc_middle::thir::{Expr, ExprKind, Thir};
use rustc_middle::ty::{self, GenericArgsRef, Ty, TypeVisitableExt};
use rustc_span::def_id::{DefId, LocalDefId};
use std::collections::HashSet;

type Instance<'tcx> = (DefId, GenericArgsRef<'tcx>);

/// The functions that a body names, and its closures.
struct Named<'a, 'tcx> {
    thir: &'a Thir<'tcx>,
    functions: Vec<Instance<'tcx>>,
    closures: Vec<LocalDefId>,
}

impl<'a, 'tcx> Visitor<'a, 'tcx> for Named<'a, 'tcx> {
    fn thir(&self) -> &'a Thir<'tcx> {
        self.thir
    }

    fn visit_expr(&mut self, e: &'a Expr<'tcx>) {
        if let ty::FnDef(def, args) = *e.ty.kind()
            && let Some(args) = args.no_bound_vars()
        {
            self.functions.push((def, args));
        }
        if let ExprKind::Closure(closure) = &e.kind {
            self.closures.push(closure.closure_id);
        }
        walk_expr(self, e);
    }
}

impl<'tcx> Tr<'tcx> {
    /// The crate's own functions that are written out where they are called, but have no type
    /// parameters. What they call is as well known as with a caller.
    pub fn written_out(&self) -> Vec<Instance<'tcx>> {
        let erased = |id| ty::GenericArgs::for_item(self.tcx, id, |_, _| self.tcx.lifetimes.re_erased.into());
        self.left_out.iter().map(|&id| (id, erased(id))).collect()
    }

    /// The functions that were refused, or call one that was.
    pub fn refused_instances(&self) -> Vec<Instance<'tcx>> {
        let kept: HashSet<&str> = self.fns.iter().map(|f| f.name.as_str()).collect();
        let mut found: Vec<_> = self.instances.iter().filter(|(_, name)| !kept.contains(name.as_str())).collect();
        found.sort_by_key(|(_, name)| *name);
        found.into_iter().map(|(&of, _)| of).collect()
    }

    /// Ask for the generic functions that these call. `seen` has those whose bodies were read.
    pub fn follow_calls(&mut self, from: Vec<Instance<'tcx>>, seen: &mut HashSet<Instance<'tcx>>) {
        let mut left = from;
        while let Some((def, args)) = left.pop() {
            if !seen.insert((def, args)) {
                continue;
            }
            for (def, args) in self.named_in(def, args) {
                let shown = self.messages(args);
                if self.stands_alone(def, shown) {
                    // Without type parameters, its own crate translates it.
                    if self.tcx.generics_of(def).requires_monomorphization(self.tcx) {
                        self.instance(def, shown);
                    }
                } else {
                    // It would be written out in the caller, and its calls with it.
                    left.push((def, args));
                }
            }
        }
    }

    /// The functions of Bald's crates that one names, with the types that it uses them with.
    fn named_in(&mut self, def: DefId, args: GenericArgsRef<'tcx>) -> Vec<Instance<'tcx>> {
        let mut bodies: Vec<LocalDefId> = def.as_local().into_iter().collect();
        let mut found = Vec::new();
        while let Some(body) = bodies.pop() {
            let Ok((thir, value)) = thir_of(self, body) else { continue };
            let mut named = Named { thir: &thir, functions: Vec::new(), closures: Vec::new() };
            named.visit_expr(&thir[value]);
            bodies.extend(named.closures);
            for (def, given) in named.functions {
                let Some(given) = self.with_types(given, args) else { continue };
                if self.tcx.is_constructor(def) {
                    continue;
                }
                let Ok(Some(to)) = ty::Instance::try_resolve(self.tcx, self.env(), def, given) else { continue };
                let ty::InstanceKind::Item(def) = to.def else { continue };
                let written = |def| matches!(self.tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn);
                let derived = |def| {
                    let parent = self.tcx.opt_parent(def);
                    parent.is_some_and(|p| self.tcx.is_automatically_derived(p))
                };
                if def.is_local() && written(def) && self.tcx.is_mir_available(def) && !derived(def) {
                    found.push((def, self.tcx.erase_and_anonymize_regions(to.args)));
                }
            }
        }
        found
    }

    /// The types that a function is given, inside one with these types, if they are all known.
    fn with_types(&self, given: GenericArgsRef<'tcx>, args: GenericArgsRef<'tcx>) -> Option<GenericArgsRef<'tcx>> {
        let given = ty::EarlyBinder::bind(self.tcx, given).instantiate(self.tcx, args);
        let given = self.tcx.try_normalize_erasing_regions(self.env(), given).ok()?;
        (!given.has_param() && !given.has_infer() && !given.has_aliases()).then_some(given)
    }

    /// Whether Blood has a function for this one, and no caller must write it out.
    fn stands_alone(&mut self, def: DefId, args: GenericArgsRef<'tcx>) -> bool {
        let closure = |t: Ty<'tcx>| matches!(t.kind(), ty::Closure(..) | ty::FnDef(..));
        let sig = self.signature(def, args);
        !args.types().any(|t| t.walk().any(|a| a.as_type().is_some_and(closure)))
            && !self.expands(&sig)
            && !self.lends(sig.output())
            && !self.carries(sig.output())
            && !self.lends_once(def)
            && !self.copies_text(def)
            && !self.moves_lent(def)
    }

    /// By Blood function: the places of the dependencies' functions in it, and what it calls.
    pub fn instance_lines(&self) -> Vec<String> {
        (self.fns.iter())
            .map(|f| {
                let bodies = self.bodies.get(&f.name).into_iter().flatten();
                let places: std::collections::BTreeSet<_> = bodies.filter_map(|&id| self.merged_place(id)).collect();
                let join = |all: Vec<&str>| all.join(",");
                let places = join(places.iter().map(String::as_str).collect());
                format!("{}\t{places}\t{}", f.name, join(f.calls.iter().map(String::as_str).collect()))
            })
            .collect()
    }
}
