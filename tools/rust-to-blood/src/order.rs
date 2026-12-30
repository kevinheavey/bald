//! Hash tables, whose order is not Rust's, where a program can't see the order.
//!
//! The closures on the way must be pure, and the items must go into a number, a
//! collection with an order of its own, or a list that is sorted, cleared or made
//! into a heap before anything else reads it. Values that compare as equal must
//! be the same. If a closure panics for several items, which comes first can differ.
use crate::exprs::{Clo, Cx, Target, thir_of};
use crate::iters::{Pipe, Src, Stage};
use crate::models::generic_first;
use crate::paths::Named;
use crate::tr::{R, Tr, no};
use rustc_hir::HirId;
use rustc_hir::def_id::DefId;
use rustc_middle::thir::visit::{self, Visitor};
use rustc_middle::thir::{self, BlockId, Expr, ExprId, ExprKind, PatKind, Thir};
use rustc_middle::ty::{self, GenericArgsRef, Ty};
use rustc_span::Span;
use std::collections::HashSet;

const SEEN: &str = "iterating over a hash table where its order could be seen";

impl<'tcx> Tr<'tcx> {
    /// Whether values that compare as equal are the same in every way.
    pub fn exact(&self, t: Ty<'tcx>) -> bool {
        // Paths are equal by their parts.
        let path = |t| matches!(self.named(t), Some(Named::Path | Named::PathBuf));
        self.has_order(t) && !t.walk().any(|a| a.as_type().is_some_and(path))
    }
}

impl<'tcx> Tr<'tcx> {
    /// The same for the key of a hash table, which needs no order.
    pub fn alike(&self, t: Ty<'tcx>) -> bool {
        match t.kind() {
            ty::Bool | ty::Char | ty::Str | ty::Uint(_) | ty::Int(_) => true,
            ty::Ref(_, t, ty::Mutability::Not) | ty::Slice(t) | ty::Array(t, _) => self.alike(*t),
            ty::Tuple(ts) => ts.iter().all(|t| self.alike(t)),
            ty::Adt(def, args) if def.did().is_local() => {
                let found = self.trait_impl(t, self.tcx.lang_items().eq_trait(), Some(t));
                found.is_some_and(|d| self.tcx.is_automatically_derived(d))
                    && def.all_fields().all(|f| {
                        let field = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                        // One that holds itself is not looked into.
                        !field.walk().any(|a| a.as_type() == Some(t)) && self.alike(field)
                    })
            }
            ty::Adt(_, args) => match self.path(t.ty_adt_def().unwrap().did()).as_str() {
                "std::string::String" | "std::ffi::OsString" | "std::ffi::OsStr" | "bstr::BString" | "bstr::BStr" => {
                    true
                }
                "std::mem::Discriminant" => true,
                "std::option::Option" | "std::vec::Vec" | "std::boxed::Box" | "std::num::NonZero" => {
                    self.alike(args.type_at(0))
                }
                _ => false,
            },
            _ => false,
        }
    }
}

/// Looks for what a function does besides giving a value.
pub struct Acts<'t, 'tcx> {
    tr: &'t mut Tr<'tcx>,
    seen: HashSet<(DefId, GenericArgsRef<'tcx>)>,
    /// What the closure in question captures.
    outside: Vec<HirId>,
    /// The bodies on the way here.
    bodies: Vec<DefId>,
}

impl<'t, 'tcx> Acts<'t, 'tcx> {
    pub fn new(tr: &'t mut Tr<'tcx>, outside: Vec<HirId>, bodies: Vec<DefId>) -> Self {
        Acts { tr, seen: HashSet::new(), outside, bodies }
    }

    /// Whether calling a closure or function of this type acts.
    fn callable(&mut self, t: Ty<'tcx>) -> bool {
        match t.peel_refs().kind() {
            ty::Closure(def, args) => {
                let inside = self.bodies.contains(&self.tr.tcx.parent(*def));
                let mut outside = self.outside.clone();
                if !inside && let Some(names) = self.tr.tcx.upvars_mentioned(*def) {
                    outside.extend(names.keys().copied());
                }
                let before = std::mem::replace(&mut self.outside, outside);
                let acts = self.body(*def, args);
                self.outside = before;
                acts
            }
            ty::FnDef(def, args) => args.no_bound_vars().is_none_or(|args| self.function(*def, args)),
            _ => true,
        }
    }

    fn function(&mut self, def: DefId, args: GenericArgsRef<'tcx>) -> bool {
        let tcx = self.tr.tcx;
        let mut types = Vec::new();
        for t in args.types() {
            let mut parts = t.walk();
            while let Some(part) = parts.next() {
                let Some(t) = part.as_type() else { continue };
                if matches!(t.kind(), ty::Closure(..) | ty::FnDef(..)) {
                    // What it captures counts only if it is used.
                    parts.skip_current_subtree();
                }
                types.push(t);
            }
        }
        for t in types {
            let acts = match t.kind() {
                ty::Closure(..) | ty::FnDef(..) => self.callable(t),
                ty::Adt(adt, _) if adt.did().is_local() => self.written_impls(adt.did()),
                ty::Dynamic(..) | ty::FnPtr(..) | ty::RawPtr(..) | ty::Param(_) => true,
                _ => false,
            };
            if acts {
                return true;
            }
        }
        let Ok(Some(found)) = ty::Instance::try_resolve(tcx, self.tr.env(), def, args) else { return true };
        let id = found.def_id();
        if self.tr.image_gives(id) {
            return false;
        }
        if id.is_local() {
            return match tcx.def_kind(id) {
                rustc_hir::def::DefKind::Ctor(..) => false,
                _ => self.body(id, found.args),
            };
        }
        // These have no way to the outside other than through their arguments, of which cells need no `mut`.
        let path = self.tr.path(id);
        let makes = tcx.item_name(id).as_str() == "new" && !tcx.crate_name(id.krate).as_str().starts_with("rayon");
        if makes
            && ["std::sync::", "core::sync::atomic::", "core::cell::", "std::cell::"]
                .iter()
                .any(|p| path.starts_with(p))
        {
            // A new lock or cell is nobody else's.
            return false;
        }
        if ["::cell::", "::atomic::"].iter().any(|part| path.contains(part)) {
            return true;
        }
        match tcx.crate_name(id.krate).as_str() {
            "core" | "alloc" | "hashbrown" | "bstr" | "memchr" => false,
            "std" if path.trim_start_matches('<').starts_with("std::path::") => {
                // These ask the file system.
                let last = path.rsplit("::").next().unwrap();
                ["metadata", "canonicalize", "exists", "is_", "read_", "absolute"].iter().any(|n| last.contains(n))
            }
            "std" => {
                let path = path.trim_start_matches('<');
                !["std::collections::", "std::ffi::"].iter().any(|start| path.starts_with(start))
            }
            _ => true,
        }
    }

    /// The functions of traits that were written by hand for a type, which a library may call.
    fn written_impls(&mut self, adt: DefId) -> bool {
        let tcx = self.tr.tcx;
        let mut functions = Vec::new();
        for (_, impls) in tcx.all_local_trait_impls(()) {
            for &found in impls {
                let of = tcx.type_of(found).instantiate_identity().skip_norm_wip();
                let is = matches!(of.peel_refs().kind(), ty::Adt(def, _) if def.did() == adt);
                if is && !tcx.is_automatically_derived(found.to_def_id()) {
                    functions.extend(
                        tcx.associated_items(found).in_definition_order().filter(|i| i.is_fn()).map(|i| i.def_id),
                    );
                }
            }
        }
        functions.into_iter().any(|f| {
            let generics = tcx.generics_of(f);
            generics.requires_monomorphization(tcx) || {
                let args = ty::GenericArgs::for_item(tcx, f, |_, _| tcx.lifetimes.re_erased.into());
                self.body(f, args)
            }
        })
    }

    fn body(&mut self, def: DefId, args: GenericArgsRef<'tcx>) -> bool {
        if !self.seen.insert((def, args)) {
            return false;
        }
        let Some(local) = def.as_local() else { return true };
        // Looking at a function does not translate it.
        let known = self.tr.translated.contains(&local);
        let found = thir_of(self.tr, local);
        if !known {
            self.tr.translated.remove(&local);
        }
        let Ok((thir, body)) = found else { return true };
        self.bodies.push(def);
        let mut walk = Walk::new(&thir, self, args);
        walk.visit_expr(&thir[body]);
        let found = walk.found;
        self.bodies.pop();
        found
    }
}

pub struct Walk<'w, 't, 'tcx> {
    thir: &'w Thir<'tcx>,
    acts: &'w mut Acts<'t, 'tcx>,
    args: GenericArgsRef<'tcx>,
    /// What may act, as something else saw to it.
    allowed: HashSet<*const Expr<'tcx>>,
    pub found: bool,
}

/// The variable that a place is in.
pub fn root(thir: &Thir<'_>, e: ExprId) -> Option<HirId> {
    match &thir[e].kind {
        ExprKind::VarRef { id } => Some(id.0),
        ExprKind::UpvarRef { var_hir_id, .. } => Some(var_hir_id.0),
        ExprKind::Scope { value, .. } => root(thir, *value),
        ExprKind::Field { lhs, .. } | ExprKind::Index { lhs, .. } => root(thir, *lhs),
        ExprKind::Deref { arg } | ExprKind::Borrow { arg, .. } => root(thir, *arg),
        ExprKind::PlaceTypeAscription { source, .. } | ExprKind::ValueTypeAscription { source, .. } => {
            root(thir, *source)
        }
        // `*v.deref_mut()`
        ExprKind::Call { args, .. } if args.len() == 1 => root(thir, args[0]),
        _ => None,
    }
}

impl<'w, 't, 'tcx> Walk<'w, 't, 'tcx> {
    pub fn new(thir: &'w Thir<'tcx>, acts: &'w mut Acts<'t, 'tcx>, args: GenericArgsRef<'tcx>) -> Self {
        Walk { thir, acts, args, allowed: HashSet::new(), found: false }
    }

    pub fn allow(&mut self, these: impl Iterator<Item = &'w Expr<'tcx>>) {
        self.allowed.extend(these.map(std::ptr::from_ref));
    }

    fn mono(&self, t: Ty<'tcx>) -> Ty<'tcx> {
        let tr = &self.acts.tr;
        tr.tcx.instantiate_and_normalize_erasing_regions(self.args, tr.env(), ty::EarlyBinder::bind(tr.tcx, t))
    }

    fn outside(&self, e: ExprId) -> bool {
        root(self.thir, e).is_some_and(|id| self.acts.outside.contains(&id))
    }
}

impl<'w, 'tcx> Visitor<'w, 'tcx> for Walk<'w, '_, 'tcx> {
    fn thir(&self) -> &'w Thir<'tcx> {
        self.thir
    }

    fn visit_expr(&mut self, e: &'w Expr<'tcx>) {
        if self.found {
            return;
        }
        if self.allowed.contains(&std::ptr::from_ref(e)) {
            return visit::walk_expr(self, e);
        }
        if let ExprKind::Deref { arg } = &e.kind
            && matches!(self.thir[*arg].kind, ExprKind::VarRef { .. } | ExprKind::UpvarRef { .. })
            && self.outside(*arg)
        {
            // Reading through a `&mut`: what changes or lends the place is found around this.
            return;
        }
        let t = self.mono(e.ty);
        self.found = match &e.kind {
            ExprKind::Assign { lhs, .. } | ExprKind::AssignOp { lhs, .. } => self.outside(*lhs),
            ExprKind::Borrow { borrow_kind: rustc_middle::mir::BorrowKind::Mut { .. }, arg } => self.outside(*arg),
            ExprKind::VarRef { id } if self.acts.outside.contains(&id.0) => holds_mut(t),
            ExprKind::UpvarRef { var_hir_id, .. } if self.acts.outside.contains(&var_hir_id.0) => holds_mut(t),
            ExprKind::Call { ty, .. } => {
                let of = self.mono(*ty);
                !matches!(of.kind(), ty::FnDef(..)) || self.acts.callable(of)
            }
            ExprKind::Closure(made) => {
                self.acts.callable(t)
                    || made.upvars.iter().any(|&e| {
                        self.visit_expr(&self.thir[e]);
                        self.found
                    })
            }
            ExprKind::StaticRef { .. }
            | ExprKind::ThreadLocalRef(_)
            | ExprKind::InlineAsm(_)
            | ExprKind::RawBorrow { .. }
            | ExprKind::Yield { .. } => true,
            _ => {
                matches!(t.kind(), ty::Adt(def, _) if def.did().is_local() && self.acts.tr.tcx.adt_destructor(def.did()).is_some())
            }
        } || self.found;
        visit::walk_expr(self, e);
    }

    fn visit_block(&mut self, block: &'w thir::Block) {
        self.found |= matches!(block.safety_mode, thir::BlockSafety::ExplicitUnsafe(_));
        visit::walk_block(self, block);
    }

    fn visit_pat(&mut self, pat: &'w thir::Pat<'tcx>) {
        // This could lend a captured variable.
        let lends = matches!(&pat.kind, PatKind::Binding { mode, .. } if matches!(mode.0, rustc_hir::ByRef::Yes(_, m) if m.is_mut()));
        self.found |= lends && !self.acts.outside.is_empty();
        visit::walk_pat(self, pat);
    }
}

pub fn holds_mut(t: Ty<'_>) -> bool {
    t.walk().filter_map(|a| a.as_type()).any(|t| t.ref_mutability() == Some(ty::Mutability::Mut))
}

/// Whether what an iterator starts from has the order of a hash table.
fn unordered(src: &Src<'_>) -> bool {
    match src {
        Src::Table(_) => true,
        Src::Chain(a, b) => unordered(&a.src) || unordered(&b.src),
        Src::Flat(inner, _) => unordered(&inner.src),
        _ => false,
    }
}

/// Uses of a list that could tell the order of its items.
struct Uses<'w, 'b, 'tcx> {
    thir: &'w Thir<'tcx>,
    cx: &'w mut Cx<'b, 'tcx>,
    list: HirId,
    exact: bool,
    seen: bool,
}

impl<'w, 'tcx> Visitor<'w, 'tcx> for Uses<'w, '_, 'tcx> {
    fn thir(&self) -> &'w Thir<'tcx> {
        self.thir
    }

    fn visit_expr(&mut self, e: &'w Expr<'tcx>) {
        match &e.kind {
            ExprKind::VarRef { id } if id.0 == self.list => self.seen = true,
            ExprKind::UpvarRef { var_hir_id, .. } if var_hir_id.0 == self.list => self.seen = true,
            ExprKind::Closure(made) => made.upvars.iter().for_each(|&e| self.visit_expr(&self.thir[e])),
            ExprKind::Call { fun, args, .. }
                if args.first().is_some_and(|&a| names(self.thir, a) == Some(self.list))
                    && self.cx.hides(*fun, args, e.ty, self.exact) =>
            {
                args[1..].iter().for_each(|&e| self.visit_expr(&self.thir[e]));
            }
            ExprKind::Match { scrutinee, .. }
                if let ExprKind::Call { args, .. } = &self.thir[self.cx.peel(*scrutinee)].kind
                    && args.first().is_some_and(|&a| names(self.thir, a) == Some(self.list))
                    && let Some((_, pat, body, scopes)) = self.cx.loop_parts(e) =>
            {
                self.seen |= !self.cx.loop_hides(&pat, body, &scopes, None);
                self.visit_expr(&self.thir[body]);
            }
            _ => visit::walk_expr(self, e),
        }
    }
}

/// The variable that an argument is or borrows whole.
fn names(thir: &Thir<'_>, e: ExprId) -> Option<HirId> {
    match &thir[e].kind {
        ExprKind::VarRef { id } => Some(id.0),
        ExprKind::Scope { value, .. } => names(thir, *value),
        ExprKind::Deref { arg } | ExprKind::Borrow { arg, .. } => names(thir, *arg),
        // `sort` is a method of slices.
        ExprKind::Call { args, fun, .. } if args.len() == 1 => {
            let slices = matches!(thir[*fun].ty.kind(), ty::FnDef(def, _) if is_deref(*def));
            if slices { names(thir, args[0]) } else { None }
        }
        _ => None,
    }
}

fn is_deref(def: DefId) -> bool {
    ty::tls::with(|tcx| matches!(tcx.item_name(def).as_str(), "deref" | "deref_mut") && !def.is_local())
}

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether a call on a list tells nothing of the order of its items.
    fn hides(&mut self, fun: ExprId, args: &[ExprId], t: Ty<'tcx>, exact: bool) -> bool {
        let ty::FnDef(def, _) = *self.et(fun).kind() else { return false };
        match self.std_name(def).as_str() {
            "Vec::len" | "Vec::is_empty" | "Vec::clear" => true,
            "slice::sort" | "slice::sort_unstable" => exact,
            "Vec::retain" | "Vec::retain_mut" => {
                let test = self.et(args[1]);
                !self.acts(test)
            }
            "From::from" => exact && self.tr.collection(self.mono(t)) == Some("BinaryHeap"),
            _ => false,
        }
    }

    /// Whether calling this could do anything besides giving a value.
    pub fn acts(&mut self, t: Ty<'tcx>) -> bool {
        Acts::new(self.tr, Vec::new(), Vec::new()).callable(t)
    }

    pub fn closure_acts(&mut self, clo: &Clo<'tcx>) -> bool {
        let tcx = self.tr.tcx;
        let t = match clo {
            Clo::Inline { def, args, .. } => {
                // The arguments may be only those of the function around it.
                tcx.instantiate_and_normalize_erasing_regions(args, self.tr.env(), tcx.type_of(*def))
            }
            Clo::Item { def, args } => Ty::new_fn_def(tcx, *def, ty::Binder::dummy(*args)),
            Clo::Param { .. } | Clo::Runs { .. } => return true,
        };
        self.acts(t)
    }

    /// Whether the order of a list can't be seen after statement `at` of a block.
    fn hidden_after(&mut self, block: BlockId, at: usize, list: HirId, item: Ty<'tcx>) -> bool {
        let thir = self.thir.clone();
        let exact = self.tr.exact(item);
        let block = &thir[block];
        for &stmt in &block.stmts[at + 1..] {
            if let thir::StmtKind::Expr { expr, .. } = &thir[stmt].kind
                && let ExprKind::Call { fun, args, .. } = &thir[self.peel(*expr)].kind
                && args.first().is_some_and(|&a| names(&thir, a) == Some(list))
                && let ty::FnDef(def, _) = *self.et(*fun).kind()
            {
                match self.std_name(def).as_str() {
                    "Vec::clear" => return true,
                    "slice::sort" | "slice::sort_unstable" if exact => return true,
                    _ => {}
                }
            }
            let mut uses = Uses { thir: &thir, cx: self, list, exact, seen: false };
            uses.visit_stmt(&thir[stmt]);
            if uses.seen {
                return false;
            }
        }
        let Some(last) = block.expr else { return true };
        let mut uses = Uses { thir: &thir, cx: self, list, exact, seen: false };
        uses.visit_expr(&thir[last]);
        !uses.seen
    }

    /// Whether `is` finds the call that a `let` gives a list, whose order can't be seen from there.
    pub fn let_hides(&mut self, item: Ty<'tcx>, is: impl Fn(&Self, ExprId) -> bool) -> bool {
        let thir = self.thir.clone();
        for (id, block) in thir.blocks.iter_enumerated() {
            for (at, &stmt) in block.stmts.iter().enumerate() {
                if let thir::StmtKind::Let { pattern, initializer: Some(value), else_block: None, .. } =
                    &thir[stmt].kind
                    && let PatKind::Binding { var, subpattern: None, .. } = &pattern.kind
                    && is(self, self.peel(*value))
                {
                    return self.hidden_after(id, at, var.0, item);
                }
            }
        }
        false
    }

    /// Whether a list that this statement extends is declared in the same block and hides its order after it.
    fn extend_hides(&mut self, list: ExprId, item: Ty<'tcx>) -> bool {
        let thir = self.thir.clone();
        let Some(var) = names(&thir, list) else { return false };
        for (id, block) in thir.blocks.iter_enumerated() {
            let made = block.stmts.iter().position(|&s| {
                matches!(&thir[s].kind, thir::StmtKind::Let { pattern, .. }
                    if matches!(&pattern.kind, PatKind::Binding { var: v, subpattern: None, .. } if v.0 == var))
            });
            let grown = block.stmts.iter().position(|&s| {
                let thir::StmtKind::Expr { expr, .. } = &thir[s].kind else { return false };
                matches!(&thir[self.peel(*expr)].kind, ExprKind::Call { args, .. } if args.first() == Some(&list))
            });
            if let (Some(made), Some(grown)) = (made, grown) {
                return made < grown && self.hidden_after(id, grown, var, item);
            }
        }
        false
    }

    /// The items of a hash table, in Blood's order, if `end` hides it.
    fn opened(&mut self, mut pipe: Pipe<'tcx>, hides: bool, span: Span) -> R<Pipe<'tcx>> {
        if !unordered(&pipe.src) {
            return Ok(pipe);
        }
        if !hides {
            return no(span, SEEN);
        }
        for stage in &pipe.stages {
            match stage {
                Stage::Cloned | Stage::Lent | Stage::Present(_) => {}
                Stage::Map(clo, _) | Stage::Filter(clo) | Stage::FilterMap(clo, _) => {
                    if self.closure_acts(clo) {
                        return no(span, format!("{SEEN}, by a closure that may act"));
                    }
                }
                _ => return no(span, SEEN),
            }
        }
        pipe.src = match pipe.src {
            Src::Table(inside) => *inside,
            Src::Chain(a, b) => {
                Src::Chain(Box::new(self.opened(*a, true, span)?), Box::new(self.opened(*b, true, span)?))
            }
            Src::Flat(inner, clo) => {
                if clo.as_ref().is_some_and(|clo| self.closure_acts(clo)) {
                    return no(span, format!("{SEEN}, by a closure that may act"));
                }
                Src::Flat(Box::new(self.opened(*inner, true, span)?), clo)
            }
            other => other,
        };
        Ok(pipe)
    }

    /// The items for a loop.
    pub fn looped(
        &mut self,
        pipe: Pipe<'tcx>,
        from: ExprId,
        pat: &rustc_middle::thir::Pat<'tcx>,
        body: ExprId,
        scopes: &[Target],
        span: Span,
    ) -> R<Pipe<'tcx>> {
        if !unordered(&pipe.src) {
            return Ok(pipe);
        }
        // The keys of one table differ.
        let call = self.lookup_call(from).map(|(name, _)| name);
        let of = self.et(from).peel_refs();
        let pairs = match call.as_deref() {
            Some("HashMap::iter" | "HashMap::iter_mut") => Some(true),
            Some("HashMap::keys" | "HashMap::into_keys" | "HashSet::iter") => Some(false),
            _ if self.tr.adt_is(of, "HashMap") => Some(true),
            _ if self.tr.adt_is(of, "HashSet") => Some(false),
            _ => None,
        };
        let keys = pairs.filter(|_| pipe.stages.is_empty());
        let hides = self.marks(body) || self.loop_hides(pat, body, scopes, keys);
        self.opened(pipe, hides, span)
    }

    /// An iterator that a method of `Iterator` ends.
    pub fn ended(&mut self, pipe: Pipe<'tcx>, method: &str, e: ExprId, span: Span) -> R<Pipe<'tcx>> {
        if !unordered(&pipe.src) {
            return Ok(pipe);
        }
        let t = self.et(e);
        let asked = match &self.thir[self.peel(e)].kind {
            ExprKind::Call { args, .. } => args.last().copied(),
            _ => None,
        };
        let hides = match method {
            "count" => true,
            "all" | "any" => asked.is_some_and(|clo| self.asks_only(clo)),
            "fold" => asked.is_some_and(|clo| self.fold_hides(clo)),
            "sum" | "product" => matches!(t.kind(), ty::Int(_) | ty::Uint(_)),
            "min" | "max" => self.tr.exact(pipe.item),
            "collect" if self.tr.adt_is(t, "Vec") => {
                let item = generic_first(t);
                let whole = self.peel(e);
                self.let_hides(item, |_, value| value == whole)
            }
            "collect" => self.keeps_no_order(&pipe, t),
            _ => false,
        };
        self.opened(pipe, hides, span)
    }

    /// Whether the body of a loop only writes the same into items of a list.
    fn marks(&mut self, body: ExprId) -> bool {
        let thir = self.thir.clone();
        let mut e = self.peel(body);
        while let ExprKind::Block { block } = &thir[e].kind {
            e = match (&thir[*block].stmts[..], thir[*block].expr) {
                ([], Some(e)) => self.peel(e),
                ([s], None) => match &thir[*s].kind {
                    thir::StmtKind::Expr { expr, .. } => self.peel(*expr),
                    _ => return false,
                },
                _ => return false,
            };
        }
        let ExprKind::Assign { lhs, rhs } = thir[e].kind else { return false };
        if !matches!(thir[self.peel(rhs)].kind, ExprKind::Literal { .. }) {
            return false;
        }
        let mut place = self.peel(lhs);
        if let ExprKind::Deref { arg } = thir[place].kind {
            place = self.peel(arg);
        }
        let (list, index) = match &thir[place].kind {
            ExprKind::Index { lhs, index } => (*lhs, *index),
            ExprKind::Call { fun, args, .. } => match *self.et(*fun).kind() {
                ty::FnDef(def, _)
                    if self.tr.path(def) == "std::ops::IndexMut::index_mut"
                        && self.tr.adt_is(self.et(args[0]).peel_refs(), "Vec") =>
                {
                    (args[0], args[1])
                }
                _ => return false,
            },
            _ => return false,
        };
        let Some(list) = names(&thir, list) else { return false };
        self.plain(index, list)
    }

    /// Whether this only finds a value, and not in `list`.
    fn plain(&mut self, e: ExprId, list: HirId) -> bool {
        let thir = self.thir.clone();
        match &thir[self.peel(e)].kind {
            ExprKind::VarRef { id } => id.0 != list,
            ExprKind::Literal { .. } => true,
            ExprKind::Field { lhs: of, .. }
            | ExprKind::Deref { arg: of }
            | ExprKind::Cast { source: of }
            | ExprKind::Borrow { borrow_kind: rustc_middle::mir::BorrowKind::Shared, arg: of } => self.plain(*of, list),
            ExprKind::Call { fun, args, .. } => {
                let of = self.et(*fun);
                matches!(of.kind(), ty::FnDef(..)) && !self.acts(of) && args.iter().all(|&a| self.plain(a, list))
            }
            _ => false,
        }
    }

    /// An iterator that extends a collection.
    pub fn added(&mut self, pipe: Pipe<'tcx>, into: ExprId, span: Span) -> R<Pipe<'tcx>> {
        if !unordered(&pipe.src) {
            return Ok(pipe);
        }
        let t = self.et(into).peel_refs();
        let hides = if self.tr.adt_is(t, "Vec") {
            self.extend_hides(into, generic_first(t))
        } else {
            self.keeps_no_order(&pipe, t)
        };
        self.opened(pipe, hides, span)
    }

    /// Whether a collection is the same in whatever order these items come.
    fn keeps_no_order(&mut self, pipe: &Pipe<'tcx>, t: Ty<'tcx>) -> bool {
        let (Some(kind), ty::Adt(_, args)) = (self.tr.collection(t), t.kind()) else { return false };
        match kind {
            // The keys of a table differ, and of equal ones the last would win.
            "BTreeMap" | "HashMap" => {
                let whole = matches!(&pipe.src, Src::Table(inside) if matches!(**inside, Src::Zip(..)));
                let key = args.type_at(0);
                whole
                    && self.keeps_keys(pipe)
                    && if kind == "HashMap" { self.tr.alike(key) } else { self.tr.exact(key) }
            }
            "HashSet" => self.tr.alike(args.type_at(0)),
            _ => self.tr.exact(args.type_at(0)),
        }
    }

    /// The items of a hash table, for one of the uses above.
    pub fn table_pipe(&mut self, table: ExprId, part: &str, item: Ty<'tcx>, span: Span) -> R<Pipe<'tcx>> {
        let t = self.et(table).peel_refs();
        let (Some(kind), ty::Adt(_, args)) = (self.tr.collection(t), t.kind()) else { return no(span, SEEN) };
        if !item.is_ref() && !matches!(item.kind(), ty::Tuple(ts) if ts.iter().all(|t| t.is_ref())) {
            return no(span, format!("taking the items out of `{t}`"));
        }
        if part != "values" && self.tr.table_key(args.type_at(0), span)?.is_some() {
            return no(span, format!("reading the keys of `{t}`"));
        }
        let place = self.steady(table)?;
        let list = |cx: &mut Self, at: usize, call: &str| -> R<Src<'tcx>> {
            let shown = cx.tr.ty(args.type_at(at), span)?;
            let base = cx.temp("items", &format!("[{shown}]"), &format!("{call}({place})"));
            Ok(Src::Slice { base, lo: String::new(), hi: String::new(), back: false })
        };
        let src = match (kind, part) {
            ("HashSet", _) if self.tr.text_key(args.type_at(0)).is_some() => list(self, 0, "std.Map.keys_view")?,
            ("HashSet", _) => list(self, 0, "std.Set.items_view")?,
            (_, "keys") => list(self, 0, "std.Map.keys_view")?,
            (_, "values") => list(self, 1, "std.Map.values_view")?,
            _ => {
                let ty::Tuple(ts) = item.kind() else { return no(span, SEEN) };
                let pipe = |src, item| Box::new(Pipe { src, stages: Vec::new(), item, from: item, live: false });
                let keys = list(self, 0, "std.Map.keys_view")?;
                let values = list(self, 1, "std.Map.values_view")?;
                Src::Zip(pipe(keys, ts[0]), pipe(values, ts[1]))
            }
        };
        Ok(Pipe { src: Src::Table(Box::new(src)), stages: Vec::new(), item, from: item, live: false })
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether a variable is assigned after this expression, or a `Copy` one is changed in another way.
    pub fn assigned_after(&self, var: HirId, e: ExprId, copy: bool) -> bool {
        self.thir.exprs.iter_enumerated().any(|(id, found)| {
            let place = match found.kind {
                ExprKind::Assign { lhs, .. } => lhs,
                ExprKind::AssignOp { lhs, .. } if copy => lhs,
                ExprKind::Borrow { borrow_kind: rustc_middle::mir::BorrowKind::Mut { .. }, arg } if copy => arg,
                _ => return false,
            };
            id.as_usize() > e.as_usize() && root(&self.thir, place) == Some(var)
        })
    }
}
