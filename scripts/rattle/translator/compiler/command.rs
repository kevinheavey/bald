//! Resolve the actual std process types before changing an import or
//! type. Only borrowed mutation and local, nonescaping command builders
//! are eligible. In particular an opaque handle has a different layout.
use super::{
    DefKind, ExprKind, Res, TyCtxt, TypeckResults, Visitor, box_slice, hir, intravisit, location, process, ty,
};
use hir::{HirId, def_id::DefId};
use rustc_span::Span;
use std::collections::{HashMap, HashSet};

#[path = "command_child.rs"]
mod child;
#[path = "command_hook.rs"]
mod hook;
#[path = "command_reap.rs"]
mod reap;
#[path = "command_retry.rs"]
mod retry;
#[path = "command_store.rs"]
mod store;
#[path = "command_text.rs"]
mod text;
#[path = "command_status.rs"]
mod wait;

// Only a selected method of the host's actual Unix extension trait
// is eligible. A local trait with the same name or an untracked import
// does not authorize an extension method on the opaque handle.
fn unix_extension(tcx: TyCtxt<'_>, command: DefId, name: &str) -> Option<DefId> {
    let mut module = command.krate.as_def_id();
    for name in ["os", "unix", "process"] {
        module = super::external_module(tcx, module, name)?;
    }
    tcx.module_children(module).iter().find_map(|item| match item.res {
        Res::Def(DefKind::Trait, id)
            if id.krate == command.krate && item.vis.is_public() && item.ident.name.as_str() == name =>
        {
            Some(id)
        }
        _ => None,
    })
}

struct Types<'tcx> {
    extension: Option<DefId>,
    status_extension: Option<DefId>,
    extension_use: Option<Span>,
    tcx: TyCtxt<'tcx>,
    command: DefId,
    child: DefId,
    stdio: DefId,
    descriptors: Vec<(DefId, &'static str)>,
    output: DefId,
    status: DefId,
    paths: HashMap<HirId, (Span, DefId)>,
}

impl<'tcx> Visitor<'tcx> for Types<'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::All;
    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }
    fn visit_path(&mut self, path: &hir::Path<'tcx>, id: HirId) {
        for ext in [self.extension, self.status_extension].into_iter().flatten() {
            let mentions = match path.res {
                Res::Def(DefKind::Trait, def) => def == ext,
                Res::Def(DefKind::AssocFn, def) => self.tcx.trait_of_assoc(def) == Some(ext),
                _ => false,
            };
            if mentions
                && !matches!(self.tcx.hir_node(id),hir::Node::Item(item) if matches!(item.kind,hir::ItemKind::Use(_)))
                && !matches!(self.tcx.hir_node(id), hir::Node::NestedUseTree(_))
            {
                self.extension_use = Some(path.span);
            }
        }
        intravisit::walk_path(self, path);
    }
    fn visit_ty(&mut self, t: &'tcx hir::Ty<'tcx, hir::AmbigArg>) {
        if let hir::TyKind::Path(hir::QPath::Resolved(_, p)) = t.kind
            && let Res::Def(DefKind::Struct, id) = p.res
            && [self.command, self.stdio, self.output, self.status, self.child].contains(&id)
        {
            self.paths.insert(t.hir_id, (t.span, id));
        }
        intravisit::walk_ty(self, t);
    }
}

fn adt(t: ty::Ty<'_>) -> Option<DefId> {
    if let ty::Adt(a, _) = *t.kind() { Some(a.did()) } else { None }
}

impl Types<'_> {
    fn take(&mut self, key: HirId, kind: DefId) -> Option<Span> {
        if self.paths.get(&key)?.1 == kind { self.paths.remove(&key).map(|(span, _)| span) } else { None }
    }
}

// For a helper returning io::Result<Output> the bound command parameter
// lets callers check the exact callee. A success may come only from the
// host's output() or its standard Result::or_else fallback.
struct Returns<'tcx> {
    tcx: TyCtxt<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
    ok: bool,
}

impl<'tcx> Returns<'tcx> {
    fn failure(&self, expr: &hir::Expr<'tcx>) -> Option<()> {
        let ExprKind::Call(f, [_]) = expr.peel_blocks().kind else {
            return None;
        };
        let ExprKind::Path(ref path) = f.kind else {
            return None;
        };
        let Res::Def(kind, target) = self.ck.qpath_res(path, f.hir_id) else {
            return None;
        };
        match kind {
            DefKind::Ctor(..) if self.tcx.lang_items().result_err_variant() == self.tcx.opt_parent(target) => Some(()),
            DefKind::AssocFn
                if self.tcx.lang_items().from_residual_fn() == Some(target) && expr.span.from_expansion() =>
            {
                Some(())
            }
            _ => None,
        }
    }
}
impl<'tcx> Visitor<'tcx> for Returns<'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        match e.kind {
            ExprKind::Ret(Some(v)) => self.ok &= self.failure(v).is_some(),
            ExprKind::Break(_, Some(_)) | ExprKind::Become(_) => self.ok = false,
            _ => {}
        }
        intravisit::walk_expr(self, e)
    }
}

struct Commands<'tcx> {
    io_error: DefId,
    imports: Vec<hir::def_id::LocalDefId>,
    status_imports: Vec<hir::def_id::LocalDefId>,
    return_sites: HashMap<HirId, Span>,
    types: Types<'tcx>,
    status: DefId,
    output: DefId,
    text_readers: HashSet<DefId>,
    waits: wait::Flow,
    store: store::Storage,
    reaped: reap::Reaped,
    children: HashMap<HirId, (Span, usize)>,
    retries: retry::Retries,
    outputs: HashMap<HirId, (Span, usize)>,
    texts: HashMap<HirId, (Span, usize, DefId)>,
    strings: Vec<(DefId, &'static str)>,
    bindings: HashMap<HirId, (Span, usize)>,
    allowed: HashSet<HirId>,
}

impl<'tcx> Commands<'tcx> {
    // Match the leaves in source order. Keeping a slot for every other
    // item prevents a same-named sibling (including an alias) from
    // inheriting another leaf's resolution.
    fn leaves(&mut self, tree: &hir::UseTree<'tcx>, id: hir::def_id::LocalDefId, out: &mut Vec<&'static str>) {
        if let hir::UseKind::Nested { items } = tree.kind {
            for &(ref item, _, child) in items {
                self.leaves(item, child, out);
            }
            return;
        }
        let role = match tree.prefix.res.type_ns {
            Some(Res::Def(DefKind::Struct, d)) if d == self.types.command => "Command",
            Some(Res::Def(DefKind::Struct, d)) if d == self.types.stdio => "Stdio",
            Some(Res::Def(DefKind::Struct, d)) if d == self.output => "Output",
            Some(Res::Def(DefKind::Struct, d)) if d == self.status => "ExitStatus",
            Some(Res::Def(DefKind::Struct, d)) if d == self.types.child && self.store.active() => "Child",
            Some(Res::Def(DefKind::Trait, d)) if Some(d) == self.types.extension => {
                self.imports.push(id);
                "CommandExt"
            }
            Some(Res::Def(DefKind::Trait, d)) if Some(d) == self.types.status_extension => {
                self.status_imports.push(id);
                "ExitStatusExt"
            }
            _ => "-",
        };
        out.push(role);
    }

    fn group(&mut self, item: &hir::Item<'tcx>, tree: &hir::UseTree<'tcx>) -> bool {
        if !matches!(tree.kind, hir::UseKind::Nested { .. }) {
            return false;
        }
        let mut leaves = Vec::new();
        self.leaves(tree, item.owner_id.def_id, &mut leaves);
        if leaves.iter().all(|&r| r == "-") {
            return false;
        }
        // The old, fixed-width prefix replacement still covers an entire
        // group taken from the standard process module.
        if leaves.iter().all(|&r| !matches!(r, "-" | "CommandExt" | "ExitStatusExt"))
            && tree.prefix.segments.last().is_some_and(|s| s.ident.name.as_str() == "process")
        {
            return false;
        }
        let tcx = self.types.tcx;
        if tcx.visibility(item.owner_id).is_public() || item.span.from_expansion() {
            self.refuse("expected a private source process import", item.span);
        } else {
            println!(
                "command_group\t{}\t{}\t{}",
                location(tcx, item.span),
                location(tcx, item.span.shrink_to_hi()),
                leaves.join(",")
            );
        }
        true
    }

    fn path(&self, kind: &str, span: Span) {
        let tcx = self.types.tcx;
        println!("command_path\t{kind}\t{}\t{}", location(tcx, span), location(tcx, span.shrink_to_hi()));
    }

    fn refuse(&self, reason: &str, span: Span) {
        println!("command_refuse\t{reason}\t{}", location(self.types.tcx, span));
    }

    fn text(&self, t: ty::Ty<'tcx>) -> Option<&'static str> {
        // Do not substitute AsOsStr for user-defined AsRef implementations.
        let base = match *t.kind() {
            ty::Ref(_, inner, hir::Mutability::Not) if inner.is_str() => return Some("&str"),
            ty::Ref(_, inner, hir::Mutability::Not) => inner,
            _ => t,
        };
        let def = adt(base)?;
        self.strings.iter().find_map(|(d, name)| (*d == def).then_some(*name))
    }

    fn argument_list(&self, input: ty::Ty<'tcx>) -> Option<String> {
        let (form, element) = match *input.kind() {
            ty::Array(t, _) => ("array", t),
            ty::Ref(_, inner, hir::Mutability::Not) => match *inner.kind() {
                ty::Slice(t) => ("slice", t),
                ty::Array(t, _) => ("array_ref", t),
                _ => return None,
            },
            _ => ("vec", super::join::vector(self.types.tcx, input)?),
        };
        Some(format!("{form}({})", self.text(element)?))
    }

    // The native list borrows a Command. Only a direct args(get_args())
    // consumes it. A generic iterator consumer, saved iterator or a trait
    // method on another type would expose a different representation.
    fn forwarded(&self, ck: &TypeckResults<'tcx>, input: &hir::Expr<'tcx>) -> Option<()> {
        let tcx = self.types.tcx;
        let ExprKind::MethodCall(_, _, [], _) = input.kind else {
            return None;
        };
        let hir::Node::Expr(parent) = tcx.parent_hir_node(input.hir_id) else {
            return None;
        };
        let ExprKind::MethodCall(_, _, [arg], _) = parent.kind else {
            return None;
        };
        let from = ck.type_dependent_def_id(input.hir_id)?;
        let to = ck.type_dependent_def_id(parent.hir_id)?;
        (input.hir_id == arg.hir_id
            && !input.span.from_expansion()
            && !parent.span.from_expansion()
            && ck.expr_adjustments(input).is_empty()
            && self.inherent(from, self.types.command)
            && self.inherent(to, self.types.command)
            && tcx.item_name(from).as_str() == "get_args"
            && tcx.item_name(to).as_str() == "args")
            .then_some(())
    }

    fn read_borrow(&self, ck: &TypeckResults<'tcx>, input: &hir::Expr<'tcx>) -> bool {
        // A closure may read a borrowed parameter. A captured builder by
        // value, or any other operation inside a closure, is still rejected.
        let tcx = self.types.tcx;
        let hir::Node::Expr(parent) = tcx.parent_hir_node(input.hir_id) else {
            return false;
        };
        matches!(*ck.expr_ty(input).kind(), ty::Ref(_, t, _) if adt(t) == Some(self.types.command))
            && matches!(parent.kind, ExprKind::MethodCall(_,recv,[],_) if recv.hir_id == input.hir_id)
            && ck.type_dependent_def_id(parent.hir_id).is_some_and(|id| {
                self.inherent(id, self.types.command)
                    && matches!(tcx.item_name(id).as_str(), "get_args" | "get_program")
            })
    }

    // Both ends of this conversion are standard types. Coercions or a
    // user-defined Into<Stdio> would require a different ownership audit.
    fn descriptor(&self, ck: &TypeckResults<'tcx>, expr: &hir::Expr<'tcx>) -> Option<&'static str> {
        if !ck.expr_adjustments(expr).is_empty() {
            return None;
        }
        let def = adt(ck.expr_ty(expr))?;
        self.types.descriptors.iter().find_map(|(ty, name)| (*ty == def).then_some(*name))
    }

    fn stream(&mut self, ck: &TypeckResults<'tcx>, value: &hir::Expr<'tcx>) -> Option<()> {
        let tcx = self.types.tcx;
        let ExprKind::Call(f, args) = value.kind else {
            return None;
        };
        let ExprKind::Path(ref path @ hir::QPath::TypeRelative(t, segment)) = f.kind else {
            return None;
        };
        let Res::Def(DefKind::AssocFn, id) = ck.qpath_res(path, f.hir_id) else {
            return None;
        };
        let hir::Node::Expr(parent) = tcx.parent_hir_node(value.hir_id) else {
            return None;
        };
        let ExprKind::MethodCall(_, _, [arg], _) = parent.kind else {
            return None;
        };
        let method = ck.type_dependent_def_id(parent.hir_id)?;
        if value.span.from_expansion()
            || parent.span.from_expansion()
            || arg.hir_id != value.hir_id
            || !ck.expr_adjustments(value).is_empty()
            || !self.inherent(method, self.types.command)
            || !matches!(tcx.item_name(method).as_str(), "stdin" | "stdout" | "stderr")
        {
            return None;
        }
        let name = tcx.item_name(id);
        let kind = match (name.as_str(), args) {
            ("inherit" | "null" | "piped", []) if self.inherent(id, self.types.stdio) => "Stdio",
            ("from", [owner]) if tcx.is_diagnostic_item(rustc_span::sym::From, tcx.trait_of_assoc(id)?) => {
                self.descriptor(ck, owner)?
            }
            _ => return None,
        };
        let span = self.types.take(t.hir_id, self.types.stdio)?;
        self.path("stream", span);
        println!("command_method\t{}\t{name}\t{kind}", location(tcx, segment.ident.span));
        Some(())
    }

    // A capture is a fresh immutable local extracted by Result::unwrap
    // or Option's question mark. Its consumers are checked separately
    // after all bindings are known, including those in nested closures.

    fn io_output(&self, ty: ty::Ty<'tcx>) -> bool {
        let ty::Adt(result, args) = *ty.kind() else {
            return false;
        };
        self.types.tcx.is_diagnostic_item(rustc_span::sym::Result, result.did())
            && adt(args.type_at(0)) == Some(self.output)
            && adt(args.type_at(1)) == Some(self.io_error)
    }

    fn returned(&mut self, owner: hir::def_id::LocalDefId, body: &'tcx hir::Body<'tcx>) -> Option<()> {
        let tcx = self.types.tcx;
        let ck = tcx.typeck(owner);
        let mut returns = Returns { tcx, ck, ok: true };
        returns.visit_body(body);
        if !returns.ok {
            return None;
        }
        let expr = body.value.peel_blocks();
        let ExprKind::MethodCall(_, recv, args, _) = expr.kind else {
            return None;
        };
        let def = ck.type_dependent_def_id(expr.hir_id)?;
        if !self.io_output(ck.expr_ty(expr)) || expr.span.from_expansion() {
            return None;
        }
        let result = match (tcx.item_name(def).as_str(), args) {
            ("output", []) if self.inherent(def, self.types.command) => expr,
            ("or_else", [closure])
                if self.io_output(ck.expr_ty(recv)) && self.inherent(def, adt(ck.expr_ty(recv))?) =>
            {
                let ExprKind::Closure(c) = closure.kind else {
                    return None;
                };
                let ExprKind::MethodCall(_, _, [], _) = recv.kind else {
                    return None;
                };
                let direct = ck.type_dependent_def_id(recv.hir_id)?;
                if !self.inherent(direct, self.types.command) || tcx.item_name(direct).as_str() != "output" {
                    return None;
                }
                self.returned(c.def_id, tcx.hir_body(c.body))?;
                recv
            }
            _ => return None,
        };
        self.return_sites.insert(result.hir_id, result.span).is_none().then_some(())
    }

    fn declare_output(
        &mut self,
        owner: hir::def_id::LocalDefId,
        decl: &hir::FnDecl<'tcx>,
        body: &'tcx hir::Body<'tcx>,
    ) -> Option<()> {
        let hir::FnRetTy::Return(ret) = decl.output else {
            return None;
        };
        let hir::TyKind::Path(hir::QPath::Resolved(None, path)) = ret.kind else {
            return None;
        };
        let [hir::GenericArg::Type(inner), ..] = path.segments.last()?.args().args else {
            return None;
        };
        let span = self.types.take(inner.hir_id, self.output)?;
        if span.from_expansion()
            || (self.types.tcx.def_kind(owner) == DefKind::AssocFn
                && self.types.tcx.trait_of_assoc(owner.to_def_id()).is_some())
        {
            return None;
        }
        self.returned(owner, body)?;
        self.path("result", span);
        Some(())
    }

    fn receive(&mut self, ck: &TypeckResults<'tcx>, call: &'tcx hir::Expr<'tcx>) -> Option<&'static str> {
        if let Some(view) = self.capture(ck, call) {
            return Some(view);
        }
        // Extracting the native std::io::Error discards the whole output.
        let tcx = self.types.tcx;
        let hir::Node::Expr(parent) = tcx.parent_hir_node(call.hir_id) else {
            return None;
        };
        let ExprKind::MethodCall(_, recv, [], _) = parent.kind else {
            return None;
        };
        let id = ck.type_dependent_def_id(parent.hir_id)?;
        if parent.span.from_expansion() || recv.hir_id != call.hir_id || !self.inherent(id, adt(ck.expr_ty(call))?) {
            return None;
        }
        match tcx.item_name(id).as_str() {
            "err" => Some("err"),
            "is_ok" => Some("is_ok"),
            "is_err" => Some("is_err"),
            _ => None,
        }
    }

    fn capture(&mut self, ck: &TypeckResults<'tcx>, call: &'tcx hir::Expr<'tcx>) -> Option<&'static str> {
        let tcx = self.types.tcx;
        let hir::Node::Expr(test) = tcx.parent_hir_node(call.hir_id) else {
            return None;
        };
        let ExprKind::MethodCall(_, recv, [], _) = test.kind else {
            return None;
        };
        let id = ck.type_dependent_def_id(test.hir_id)?;
        if test.span.from_expansion() || recv.hir_id != call.hir_id || !self.inherent(id, adt(ck.expr_ty(call))?) {
            return None;
        }
        let (value, kind) = match tcx.item_name(id).as_str() {
            "unwrap" => (test, "unwrap"),
            "ok" => {
                let hir::Node::Expr(branch) = tcx.parent_hir_node(test.hir_id) else {
                    return None;
                };
                let ExprKind::Call(_, [argument]) = branch.kind else {
                    return None;
                };
                let hir::Node::Expr(expr) = tcx.parent_hir_node(branch.hir_id) else {
                    return None;
                };
                if adt(ck.expr_ty(test)) != tcx.lang_items().option_type()
                    || argument.hir_id != test.hir_id
                    || !matches!(expr.kind,ExprKind::Match(scrutinee,_,hir::MatchSource::TryDesugar(_)) if scrutinee.hir_id==branch.hir_id)
                {
                    return None;
                }
                (expr, "ok_try")
            }
            _ => return None,
        };
        self.record_output(ck, value)?;
        Some(kind)
    }

    fn record_output(&mut self, ck: &TypeckResults<'tcx>, value: &hir::Expr<'tcx>) -> Option<()> {
        let tcx = self.types.tcx;
        let hir::Node::LetStmt(decl) = tcx.parent_hir_node(value.hir_id) else {
            return None;
        };
        let hir::PatKind::Binding(hir::BindingMode::NONE, local, _, None) = decl.pat.kind else {
            return None;
        };
        if adt(ck.expr_ty(value)) != Some(self.output)
            || !ck.expr_adjustments(value).is_empty()
            || decl.init?.hir_id != value.hir_id
            || decl.ty.is_some()
            || decl.span.from_expansion()
            || self.outputs.insert(local, (decl.pat.span, 0)).is_some()
        {
            return None;
        }
        Some(())
    }

    fn observe(&mut self, ck: &TypeckResults<'tcx>, value: &'tcx hir::Expr<'tcx>, local: HirId) -> Option<()> {
        let tcx = self.types.tcx;
        if tcx.hir_enclosing_body_owner(local) != tcx.hir_enclosing_body_owner(value.hir_id)
            || adt(ck.expr_ty(value)) != Some(self.output)
            || !ck.expr_adjustments(value).is_empty()
        {
            return None;
        }
        let hir::Node::Expr(field) = tcx.parent_hir_node(value.hir_id) else {
            return None;
        };
        let ExprKind::Field(receiver, key) = field.kind else {
            return None;
        };
        if receiver.hir_id != value.hir_id || key.span.from_expansion() {
            return None;
        }
        let hir::Node::Expr(use_site) = tcx.parent_hir_node(field.hir_id) else {
            return None;
        };
        match (key.name.as_str(), use_site.kind) {
            ("status", ExprKind::MethodCall(_, recv, [], _)) => {
                let method = ck.type_dependent_def_id(use_site.hir_id)?;
                if recv.hir_id != field.hir_id
                    || adt(ck.expr_ty(field)) != Some(self.status)
                    || !self.inherent(method, self.status)
                    || tcx.item_name(method).as_str() != "success"
                {
                    return None;
                }
            }
            ("stdout" | "stderr", ExprKind::Call(..)) => self.decode(ck, field, use_site)?,
            ("stdout" | "stderr", ExprKind::AddrOf(hir::BorrowKind::Ref, hir::Mutability::Not, source)) => {
                // The only observable result is a shared slice of bytes.
                // A &Vec, its allocation identity or a mutable access must
                // never become a borrow of an opaque buffer.
                if source.hir_id != field.hir_id
                    || !matches!(ck.expr_ty_adjusted(use_site).kind(),
                    ty::Ref(_,t,hir::Mutability::Not) if matches!(t.kind(),ty::Slice(t) if *t==tcx.types.u8))
                {
                    return None;
                }
                let hir::Node::Expr(call) = tcx.parent_hir_node(use_site.hir_id) else {
                    return None;
                };
                let ExprKind::Call(f, [arg]) = call.kind else {
                    return None;
                };
                let ExprKind::Path(ref path) = f.kind else {
                    return None;
                };
                let Res::Def(DefKind::Fn | DefKind::AssocFn, fun) = ck.qpath_res(path, f.hir_id) else {
                    return None;
                };
                if arg.hir_id != use_site.hir_id || !self.text_readers.contains(&fun) {
                    return None;
                }
            }
            _ => return None,
        }
        println!("command_view\t{}\t{}", location(tcx, key.span), key.name);
        Some(())
    }

    fn inherent(&self, id: DefId, def: DefId) -> bool {
        let tcx = self.types.tcx;
        tcx.trait_of_assoc(id).is_none()
            && tcx.impl_of_assoc(id).is_some_and(|imp| tcx.inherent_impls(def).contains(&imp))
    }

    fn result_test(&self, ck: &TypeckResults<'tcx>, e: &hir::Expr<'tcx>) -> Option<&'static str> {
        let tcx = self.types.tcx;
        let hir::Node::Expr(test) = tcx.parent_hir_node(e.hir_id) else {
            return None;
        };
        let ExprKind::MethodCall(_, receiver, args, _) = test.kind else {
            return None;
        };
        let id = ck.type_dependent_def_id(test.hir_id)?;
        if test.span.from_expansion() || receiver.hir_id != e.hir_id || !self.inherent(id, adt(ck.expr_ty(e))?) {
            return None;
        }
        match (tcx.item_name(id).as_str(), args) {
            ("is_ok", []) => return Some("is_ok"),
            ("is_err", []) => return Some("is_err"),
            ("is_ok_and", [arg]) => {
                let ExprKind::Closure(c) = arg.kind else {
                    return None;
                };
                let body = tcx.hir_body(c.body);
                let [param] = body.params else { return None };
                let hir::PatKind::Binding(hir::BindingMode::NONE, local, _, None) = param.pat.kind else {
                    return None;
                };
                let call = body.value;
                let ExprKind::MethodCall(_, value, [], _) = call.kind else {
                    return None;
                };
                let ck = tcx.typeck(c.def_id);
                let success = ck.type_dependent_def_id(call.hir_id)?;
                if !arg.span.from_expansion()
                    && !call.span.from_expansion()
                    && box_slice::binding(ck, value) == Some(local)
                    && adt(ck.expr_ty(value)) == Some(self.status)
                    && self.inherent(success, self.status)
                    && tcx.item_name(success).as_str() == "success"
                {
                    return Some("is_ok_and_success");
                }
            }
            _ => {}
        }
        None
    }

    // A mutable borrow can cross a translated function boundary only
    // when the callee has separately checked this exact parameter.
    fn pass(
        &mut self,
        ck: &TypeckResults<'tcx>,
        e: &'tcx hir::Expr<'tcx>,
        borrow: &'tcx hir::Expr<'tcx>,
    ) -> Option<()> {
        let tcx = self.types.tcx;
        let implicit = e.hir_id == borrow.hir_id;
        let supported = if implicit {
            matches!(*ck.expr_ty(e).kind(),ty::Ref(_,value,hir::Mutability::Mut) if adt(value)==Some(self.types.command))
        } else {
            matches!(borrow.kind, ExprKind::AddrOf(hir::BorrowKind::Ref, hir::Mutability::Mut, inner) if inner.hir_id == e.hir_id)
                && adt(ck.expr_ty(e)) == Some(self.types.command)
                && ck.expr_adjustments(e).is_empty()
        };
        if !supported || borrow.span.from_expansion() || !super::slice_receiver::reborrow(ck, borrow) {
            return None;
        }
        let hir::Node::Expr(call) = tcx.parent_hir_node(borrow.hir_id) else {
            return None;
        };
        if !implicit && self.configured_borrow(borrow) {
            return self.allowed.insert(borrow.hir_id).then_some(());
        }
        let (target, index) = self.borrow_target(ck, call, borrow)?;
        let signature = tcx.fn_sig(target).instantiate_identity().skip_norm_wip().skip_binder();
        if !matches!(*signature.inputs().get(index)?.kind(),
                ty::Ref(_, value, hir::Mutability::Mut) if adt(value) == Some(self.types.command))
            || (!implicit && !self.allowed.insert(borrow.hir_id))
        {
            return None;
        }
        let how = if self.io_output(signature.output()) { self.receive(ck, call)? } else { "plain" };
        self.borrow_fact(borrow, implicit, target, index, how);
        Some(())
    }

    // Both kinds of handle need a checked, direct Rust callee. A trait
    // declaration alone can't tell us what the selected impl does.
    fn borrow_target(
        &self,
        ck: &TypeckResults<'tcx>,
        call: &hir::Expr<'tcx>,
        borrow: &hir::Expr<'tcx>,
    ) -> Option<(DefId, usize)> {
        let tcx = self.types.tcx;
        let (target, args, offset) = match call.kind {
            ExprKind::Call(f, args) => {
                let ExprKind::Path(ref path) = f.kind else {
                    return None;
                };
                let Res::Def(DefKind::Fn | DefKind::AssocFn, def) = ck.qpath_res(path, f.hir_id) else {
                    return None;
                };
                (def, args, 0)
            }
            ExprKind::MethodCall(_, _, args, _) => (ck.type_dependent_def_id(call.hir_id)?, args, 1),
            _ => return None,
        };
        if call.span.from_expansion()
            || (tcx.def_kind(target) == DefKind::AssocFn
                && (tcx.trait_of_assoc(target).is_some()
                    || !matches!(tcx.def_kind(tcx.impl_of_assoc(target)?), DefKind::Impl { of_trait: false })))
        {
            return None;
        }
        let index = args.iter().position(|arg| arg.hir_id == borrow.hir_id)? + offset;
        let signature = tcx.fn_sig(target).instantiate_identity().skip_norm_wip().skip_binder();
        (signature.abi() == rustc_abi::ExternAbi::Rust).then_some((target, index))
    }

    fn borrow_fact(&self, borrow: &hir::Expr<'tcx>, implicit: bool, target: DefId, index: usize, how: &str) {
        let tcx = self.types.tcx;
        println!(
            "command_pass\t{}\t{}\t{implicit}\t{}\t{}\t{index}\t{how}",
            location(tcx, borrow.span),
            location(tcx, borrow.span.shrink_to_hi()),
            tcx.crate_name(target.krate),
            tcx.def_path(target).to_string_no_crate_verbose()
        );
    }

    fn unix_method(
        &self,
        ck: &TypeckResults<'tcx>,
        id: DefId,
        receiver: &hir::Expr<'tcx>,
        call: &hir::Expr<'tcx>,
    ) -> Option<()> {
        let tcx = self.types.tcx;
        let ext = self.types.extension?;
        if tcx.trait_of_assoc(id) != Some(ext)
            || !self.imports.iter().any(|import| ck.used_trait_imports.contains(import))
            || adt(ck.node_args(call.hir_id).first()?.as_type()?) != Some(self.types.command)
            || !matches!(*ck.expr_ty_adjusted(receiver).kind(),ty::Ref(_,base,hir::Mutability::Mut) if adt(base)==Some(self.types.command))
        {
            return None;
        }
        Some(())
    }

    fn error_value(&self, ck: &TypeckResults<'tcx>, err: &'tcx hir::Expr<'tcx>) -> Option<&'tcx hir::Expr<'tcx>> {
        let tcx = self.types.tcx;
        let ExprKind::Call(f, [v]) = err.kind else { return None };
        let ExprKind::Path(ref path) = f.kind else { return None };
        let Res::Def(DefKind::Ctor(..), def) = ck.qpath_res(path, f.hir_id) else { return None };
        (tcx.lang_items().result_err_variant()? == tcx.opt_parent(def)?
            && !err.span.from_expansion()
            && !f.span.from_expansion()
            && !v.span.from_expansion()
            && ck.expr_adjustments(v).is_empty())
        .then_some(v)
    }

    // A successful exec replaces the process. On failure accept the
    // original io::Error, either immediately or moved out of the final
    // let binding. Requiring a literal final Err and only unadjusted
    // locals in its fields rules out a second use, capture or conversion.
    fn exec_failure(&self, ck: &TypeckResults<'tcx>, call: &'tcx hir::Expr<'tcx>) -> Option<&'static str> {
        if adt(ck.expr_ty(call)) != Some(self.io_error) || !ck.expr_adjustments(call).is_empty() {
            return None;
        }
        let tcx = self.types.tcx;
        let decl = match tcx.parent_hir_node(call.hir_id) {
            hir::Node::Expr(parent) => return (self.error_value(ck, parent)?.hir_id == call.hir_id).then_some("Err"),
            hir::Node::LetStmt(decl) => decl,
            _ => return None,
        };
        let hir::PatKind::Binding(hir::BindingMode::NONE, local, _, None) = decl.pat.kind else {
            return None;
        };
        let owner = tcx.hir_enclosing_body_owner(call.hir_id);
        if !matches!(tcx.def_kind(owner), DefKind::Fn | DefKind::AssocFn) {
            return None;
        }
        let body = tcx.hir_body_owned_by(owner).value;
        let ExprKind::Block(block, None) = body.kind else { return None };
        let hir::StmtKind::Let(last) = block.stmts.last()?.kind else { return None };
        if last.hir_id != decl.hir_id
            || decl.init?.hir_id != call.hir_id
            || decl.els.is_some()
            || decl.ty.is_some()
            || decl.span.from_expansion()
            || decl.pat.span.from_expansion()
            || body.span.from_expansion()
        {
            return None;
        }
        let value = self.error_value(ck, block.expr?)?;
        if box_slice::binding(ck, value) == Some(local) {
            return Some("Err(local)");
        }
        let ExprKind::Struct(ref path, fields, hir::StructTailExpr::None) = value.kind else {
            return None;
        };
        let Res::Def(DefKind::Variant | DefKind::Struct, def) = ck.qpath_res(path, value.hir_id) else {
            return None;
        };
        if !def.is_local() {
            return None;
        }
        let mut uses = 0;
        for field in fields {
            let v = field.expr;
            if field.span.from_expansion() || v.span.from_expansion() || !ck.expr_adjustments(v).is_empty() {
                return None;
            }
            if box_slice::binding(ck, v)? == local {
                uses += 1;
            }
        }
        (uses == 1).then_some("Err(record)")
    }

    fn chain(&mut self, ck: &TypeckResults<'tcx>, mut e: &'tcx hir::Expr<'tcx>) -> Option<()> {
        let tcx = self.types.tcx;
        let mut used = false;
        loop {
            if e.span.from_expansion() || !self.allowed.insert(e.hir_id) {
                return None;
            }
            let parent = tcx.parent_hir_node(e.hir_id);
            if used && matches!(parent, hir::Node::Stmt(s) if matches!(s.kind, hir::StmtKind::Semi(_))) {
                return Some(());
            }
            let hir::Node::Expr(call) = parent else {
                return None;
            };
            if !used && matches!(call.kind, ExprKind::AddrOf(..)) {
                return self.pass(ck, e, call);
            }
            if !used
                && (matches!(call.kind, ExprKind::Call(..))
                    || matches!(call.kind,ExprKind::MethodCall(_,recv,_,_) if recv.hir_id!=e.hir_id))
            {
                return self.pass(ck, e, e);
            }
            let ExprKind::MethodCall(segment, receiver, args, _) = call.kind else {
                return None;
            };
            let id = ck.type_dependent_def_id(call.hir_id)?;
            if receiver.hir_id != e.hir_id || call.span.from_expansion() || segment.ident.span.from_expansion() {
                return None;
            }
            let place = location(tcx, segment.ident.span);
            let name = tcx.item_name(id);
            let unix = !self.inherent(id, self.types.command);
            if unix {
                self.unix_method(ck, id, receiver, call)?;
                match (name.as_str(), args) {
                    ("pre_exec", [arg]) if !used => self.select_hook(ck, call, receiver, arg)?,
                    ("arg0", [v]) if matches!(*ck.expr_ty(call).kind(),ty::Ref(_,base,hir::Mutability::Mut) if adt(base)==Some(self.types.command)) =>
                    {
                        let ty = self.text(ck.expr_ty_adjusted(v))?;
                        println!("command_method\t{place}\targ0\t{ty}");
                    }
                    ("exec", []) => {
                        let dest = self.exec_failure(ck, call)?;
                        println!("command_method\t{place}\texec\t{dest}");
                        return Some(());
                    }
                    _ => return None,
                }
                used = true;
                e = call;
                continue;
            }
            match (name.as_str(), args) {
                ("env", [_, _]) | ("arg" | "env_remove" | "current_dir", [_]) => {
                    let types = args.iter().map(|v| self.text(ck.expr_ty_adjusted(v))).collect::<Option<Vec<_>>>()?;
                    println!("command_method\t{place}\t{name}\t{}", types.join(","));
                }
                ("args", [v]) => {
                    let ty = if let Some(t) = self.argument_list(ck.expr_ty_adjusted(v)) {
                        t
                    } else {
                        self.forwarded(ck, v)?;
                        "forwarded".to_owned()
                    };
                    println!("command_method\t{place}\targs\t{ty}");
                }
                ("stdin" | "stdout" | "stderr", [v]) if adt(ck.expr_ty(v)) == Some(self.types.stdio) => {
                    // Values::visit_expr verifies the constructor and its parent.
                    println!("command_method\t{place}\t{name}\tStdio");
                }
                ("stdin" | "stdout" | "stderr", [v]) => {
                    let kind = self.descriptor(ck, v)?;
                    println!("command_method\t{place}\t{name}\t{kind}");
                }
                ("get_args", []) => {
                    self.forwarded(ck, call)?;
                    println!("command_method\t{place}\tget_args\tborrowed");
                    return Some(());
                }
                ("get_program", []) => {
                    if self.text(ck.expr_ty(call))? != "OsStr" {
                        return None;
                    }
                    println!("command_method\t{place}\tget_program\tOsStr");
                    return Some(());
                }
                ("output", []) => {
                    let how = if self.return_sites.remove(&call.hir_id).is_some() {
                        "return"
                    } else {
                        self.receive(ck, call)?
                    };
                    println!("command_method\t{place}\toutput\t{how}");
                    return Some(());
                }
                ("status", []) => {
                    let predicate = self.result_test(ck, call).or_else(|| self.try_status(ck, call))?;
                    println!("command_method\t{place}\tstatus\t{predicate}");
                    return Some(());
                }
                ("spawn", []) => {
                    let how = self.spawn(ck, call)?;
                    println!("command_method\t{place}\tspawn\t{how}");
                    return Some(());
                }
                _ => return None,
            }
            used = true;
            e = call;
        }
    }

    fn constructor(&mut self, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
        let ExprKind::Call(f, [arg]) = e.kind else {
            return None;
        };
        let ExprKind::Path(ref path @ hir::QPath::TypeRelative(t, segment)) = f.kind else {
            return None;
        };
        let Res::Def(DefKind::AssocFn, id) = ck.qpath_res(path, f.hir_id) else {
            return None;
        };
        let tcx = self.types.tcx;
        if e.span.from_expansion() || tcx.item_name(id).as_str() != "new" || !self.inherent(id, self.types.command) {
            return None;
        }
        let value = self.text(ck.expr_ty_adjusted(arg))?;
        let span = self.types.take(t.hir_id, self.types.command)?;
        self.path("new", span);
        println!("command_method\t{}\tnew\t{value}", location(tcx, segment.ident.span));
        if let hir::Node::LetStmt(decl) = tcx.parent_hir_node(e.hir_id)
            && let hir::PatKind::Binding(hir::BindingMode::MUT, local, _, None) = decl.pat.kind
            && decl.ty.is_none()
            && !decl.span.from_expansion()
        {
            self.bindings.insert(local, (decl.pat.span, 0));
            self.allowed.insert(e.hir_id);
            return Some(());
        }
        self.chain(ck, e)
    }
}

struct Values<'a, 'tcx> {
    commands: &'a mut Commands<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
}

impl<'tcx> Visitor<'tcx> for Values<'_, 'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        // Visit chain roots first. Any other expression of Command type
        // must have been admitted as part of that exact chain.
        intravisit::walk_expr(self, e);
        let c = &mut self.commands;
        let Some(t) = self.ck.expr_ty_opt(e) else {
            return;
        };
        c.result_use(self.ck, e);
        if adt(t) == Some(c.status) && matches!(e.kind, ExprKind::Call(..)) {
            if c.raw_status(self.ck, e).is_none() {
                c.refuse("unsupported exit status constructor or source", e.span);
            }
            return;
        }
        if adt(t.peel_refs()) == Some(c.types.stdio) {
            if c.stream(self.ck, e).is_none() {
                c.refuse("stream must go directly to a standard I/O setter", e.span);
            }
            return;
        }
        if adt(t.peel_refs()) != Some(c.types.command) {
            return;
        }
        if let Some(local) = box_slice::binding(self.ck, e)
            && let Some((_, count)) = c.bindings.get_mut(&local)
        {
            *count += 1;
            // Closures share the enclosing item's HIR owner. Capturing an
            // opaque command can change a closure's observable layout even
            // when its only method call is an otherwise admissible one.
            let tcx = c.types.tcx;
            if (tcx.hir_enclosing_body_owner(local) != tcx.hir_enclosing_body_owner(e.hir_id)
                && !c.read_borrow(self.ck, e))
                || c.chain(self.ck, e).is_none()
            {
                c.refuse("command escapes or has an unsupported method", e.span);
            }
        } else if !c.allowed.contains(&e.hir_id) && c.constructor(self.ck, e).is_none() {
            c.refuse("unrecognized command value", e.span);
        }
    }
}

pub(super) fn inspect(tcx: TyCtxt<'_>) {
    wait::mappers(tcx);
    let Some(command) = process::process_type(tcx, "Command") else {
        return;
    };
    let Some(child) = process::process_type(tcx, "Child") else { return };
    let Some(status) = process::process_type(tcx, "ExitStatus") else {
        return;
    };
    let Some(stdio) = process::process_type(tcx, "Stdio") else {
        return;
    };
    let Some(output) = process::process_type(tcx, "Output") else {
        return;
    };
    let mut descriptors = Vec::new();
    for (path, name) in [(&["fs"][..], "File"), (&["os", "fd"][..], "OwnedFd")] {
        let Some(module) =
            path.iter().try_fold(command.krate.as_def_id(), |parent, part| super::external_module(tcx, parent, part))
        else {
            continue;
        };
        for child in tcx.module_children(module) {
            if child.vis.is_public()
                && child.ident.name.as_str() == name
                && let Res::Def(DefKind::Struct, id) = child.res
                && id.krate == command.krate
            {
                descriptors.push((id, name));
            }
        }
    }
    let mut types = Types {
        extension: unix_extension(tcx, command, "CommandExt"),
        status_extension: unix_extension(tcx, command, "ExitStatusExt"),
        extension_use: None,
        tcx,
        command,
        child,
        stdio,
        descriptors,
        output,
        status,
        paths: HashMap::new(),
    };
    tcx.hir_walk_toplevel_module(&mut types);
    if !types.paths.values().any(|(_, id)| *id == command || *id == status) {
        return;
    }
    let mut strings = vec![];
    for (module, names) in
        [("string", &["String"][..]), ("ffi", &["OsStr", "OsString"]), ("path", &["Path", "PathBuf"])]
    {
        let Some(m) = super::external_module(tcx, command.krate.as_def_id(), module) else {
            continue;
        };
        for item in tcx.module_children(m) {
            if item.vis.is_public()
                && let Some(&name) = names.iter().find(|n| **n == item.ident.name.as_str())
                && let Res::Def(DefKind::Struct, id) = item.res
            {
                strings.push((id, name));
            }
        }
    }
    let Some(io) = super::external_module(tcx, command.krate.as_def_id(), "io") else {
        return;
    };
    let Some(io_error) = tcx.module_children(io).iter().find_map(|item| {
        if item.vis.is_public()
            && item.ident.name.as_str() == "Error"
            && let Res::Def(DefKind::Struct, id) = item.res
        {
            Some(id)
        } else {
            None
        }
    }) else {
        return;
    };
    let mut text_readers = HashSet::new();
    if let Some(core) = tcx.lang_items().option_type().map(|d| d.krate.as_def_id())
        && let Some(module) = super::external_module(tcx, core, "str")
    {
        for item in tcx.module_children(module) {
            if item.vis.is_public()
                && item.ident.name.as_str() == "from_utf8"
                && let Res::Def(DefKind::Fn, id) = item.res
            {
                text_readers.insert(id);
            }
        }
    }
    for &(id, kind) in &strings {
        if kind == "String" {
            for &imp in tcx.inherent_impls(id) {
                for item in tcx.associated_items(imp).in_definition_order() {
                    if tcx.def_kind(item.def_id) == DefKind::AssocFn
                        && tcx.item_name(item.def_id).as_str() == "from_utf8_lossy"
                    {
                        text_readers.insert(item.def_id);
                    }
                }
            }
        }
    }
    let mut c = Commands {
        imports: Vec::new(),
        status_imports: Vec::new(),
        io_error,
        return_sites: HashMap::new(),
        types,
        status,
        output,
        text_readers,
        waits: wait::Flow::default(),
        store: store::Storage::default(),
        reaped: reap::Reaped::default(),
        children: HashMap::new(),
        retries: retry::Retries::default(),
        outputs: HashMap::new(),
        texts: HashMap::new(),
        strings,
        bindings: HashMap::new(),
        allowed: HashSet::new(),
    };
    c.declare_storage();
    for id in tcx.hir_free_items() {
        let item = tcx.hir_item(id);
        if let hir::ItemKind::Use(tree) = item.kind {
            if c.group(item, &tree) {
                continue;
            }
            if let Some(Res::Def(DefKind::Trait, ext)) = tree.prefix.res.type_ns
                && (Some(ext) == c.types.extension || Some(ext) == c.types.status_extension)
            {
                if !matches!(tree.kind, hir::UseKind::Single(_))
                    || tcx.visibility(id.owner_id).is_public()
                    || item.span.from_expansion()
                {
                    c.refuse("expected a private direct Unix command trait import", item.span);
                } else {
                    if Some(ext) == c.types.extension {
                        c.imports.push(id.owner_id.def_id);
                    } else {
                        c.status_imports.push(id.owner_id.def_id);
                    }
                    c.path("unix_import", tree.prefix.span);
                }
                continue;
            }
            let selected = |entry| matches!(entry, Some(Res::Def(DefKind::Struct, id)) if id==command||id==stdio||id==output||id==status || (c.store.active() && id==child));
            if !tree.resolutions().any(|r| selected(r.type_ns)) {
                continue;
            }
            if tcx.visibility(id.owner_id).is_public() {
                c.refuse("re-exported command, stream or output", item.span);
            } else if !tree.resolutions().all(|r| selected(r.type_ns)) {
                c.refuse("mixed process imports", item.span);
            } else {
                c.path("import", tree.prefix.span);
            }
        }
    }
    for owner in tcx.hir_body_owners() {
        if !matches!(tcx.def_kind(owner), DefKind::Fn | DefKind::AssocFn) {
            continue;
        }
        let Some(decl) = tcx.hir_node_by_def_id(owner).fn_decl() else {
            continue;
        };
        let body = tcx.hir_body_owned_by(owner);
        c.wait_signature(owner, decl, body);
        if let hir::FnRetTy::Return(ret) = decl.output
            && c.types.paths.get(&ret.hir_id).is_some_and(|p| p.1 == output)
            && decl
                .inputs
                .iter()
                .any(|input| c.types.paths.values().any(|&(s, id)| id == command && input.span.contains(s)))
            && c.factory(owner, decl, body).is_none()
        {
            c.refuse("unsupported command output producer", ret.span);
        }
        for (index, (input, param)) in decl.inputs.iter().zip(body.params).enumerate() {
            // process::inspect owns the separate shared-ID-parameter check.
            if let hir::TyKind::Ref(_, mt) = input.kind
                && mt.mutbl == hir::Mutability::Not
                && c.types.take(mt.ty.hir_id, child).is_some()
            {
                continue;
            }
            if let Some(span) = c.types.take(input.hir_id, status) {
                if c.status_parameter(owner, index, param, span).is_none() {
                    c.refuse("unsupported exit status parameter", span);
                }
                continue;
            }
            if let hir::TyKind::Ref(_, mt) = input.kind
                && mt.mutbl == hir::Mutability::Mut
                && let Some(span) = c.types.take(mt.ty.hir_id, command)
            {
                let signature = tcx.fn_sig(owner).instantiate_identity().skip_norm_wip().skip_binder();
                let returns = if c.io_output(signature.output()) {
                    if c.declare_output(owner, decl, body).is_none() {
                        c.refuse("unsupported returned command output", input.span)
                    }
                    "output"
                } else {
                    "plain"
                };
                println!(
                    "command_parameter\t{}\t{}\t{}\t{index}\t{returns}",
                    location(tcx, span),
                    location(tcx, span.shrink_to_hi()),
                    tcx.def_path(owner.to_def_id()).to_string_no_crate_verbose()
                );
                if let hir::PatKind::Binding(hir::BindingMode::NONE, local, _, None) = param.pat.kind
                    && !tcx.codegen_fn_attrs(owner).contains_extern_indicator()
                    && signature.abi() == rustc_abi::ExternAbi::Rust
                    && !input.span.from_expansion()
                {
                    c.bindings.insert(local, (span, 0));
                } else {
                    c.refuse("exported or indirect command parameter", input.span);
                }
            }
        }
    }
    c.retry_calls();
    for owner in tcx.hir_body_owners() {
        Values { commands: &mut c, ck: tcx.typeck(owner) }.visit_body(tcx.hir_body_owned_by(owner));
    }
    c.stored_patterns();
    c.inspect_children();
    c.check_storage();
    for id in c.reaped.raw.iter().chain(&c.reaped.waits) {
        c.refuse("unchecked source of a returned status", tcx.hir_span(*id));
    }
    c.check_remaining();
    for span in c.return_sites.values() {
        c.refuse("missing command result producer", *span)
    }
    if !c.outputs.is_empty() {
        struct Observations<'a, 'tcx> {
            cmd: &'a mut Commands<'tcx>,
            ck: &'tcx TypeckResults<'tcx>,
        }
        impl<'tcx> Visitor<'tcx> for Observations<'_, 'tcx> {
            fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
                if let Some(id) = box_slice::binding(self.ck, e)
                    && let Some((_, uses)) = self.cmd.outputs.get_mut(&id)
                {
                    *uses += 1;
                    if self.cmd.observe(self.ck, e, id).is_none() {
                        self.cmd.refuse("captured output escapes or has an unsupported use", e.span);
                    }
                }
                intravisit::walk_expr(self, e)
            }
        }
        for owner in tcx.hir_body_owners() {
            Observations { cmd: &mut c, ck: tcx.typeck(owner) }.visit_body(tcx.hir_body_owned_by(owner))
        }
        for (span, uses) in c.outputs.values() {
            if *uses == 0 {
                c.refuse("unused captured output", *span)
            }
        }
    }
    c.inspect_waits();
    if (!c.imports.is_empty() || !c.status_imports.is_empty())
        && let Some(span) = c.types.extension_use
    {
        c.refuse("Unix command trait used outside method syntax", span);
    }
    for (span, _) in c.types.paths.values() {
        c.refuse("unrecognized command type", *span);
    }
    for (span, count) in c.bindings.values() {
        if *count == 0 {
            c.refuse("unused command binding", *span);
        }
    }
}
