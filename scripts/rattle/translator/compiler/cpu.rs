//! Target annotations and the originating standard detection macro.
use super::{DefKind, TyCtxt, hir, location};
use rustc_attr_ir::{Attribute, AttributeKind};
use rustc_span::{Span, sym};

pub fn attributes(tcx: TyCtxt<'_>, owner: hir::def_id::LocalDefId) {
    if !matches!(tcx.def_kind(owner), DefKind::Fn | DefKind::AssocFn) {
        return;
    }
    for attr in tcx.hir_attrs(hir::HirId::make_owner(owner)) {
        let Attribute::Parsed(AttributeKind::TargetFeature { features, attr_span, was_forced }) = attr else {
            continue;
        };
        let span = Span::with_root_ctxt(attr_span.lo(), attr_span.hi());
        let name = tcx.def_path(owner.to_def_id()).to_string_no_crate_verbose();
        // fn_sig treats safe target-feature functions as unsafe. Removing
        // their attributes would silently weaken the public call contract.
        let regular = !*was_forced
            && tcx.hir_fn_sig_by_hir_id(hir::HirId::make_owner(owner)).is_some_and(|sig| {
                matches!(sig.header.safety, hir::HeaderSafety::Normal(hir::Safety::Unsafe))
                    && sig.header.abi == rustc_abi::ExternAbi::Rust
            });
        let enabled = features.iter().map(|(name, _)| name.as_str()).collect::<Vec<_>>().join(",");
        println!(
            "cpu_features\t{}\t{}\t{regular}\t{name}\t{enabled}",
            location(tcx, span),
            location(tcx, span.shrink_to_hi())
        );
    }
}

pub fn expansion(tcx: TyCtxt<'_>, owner: hir::def_id::LocalDefId, span: Span) {
    let data = span.ctxt().outer_expn_data();
    let Some(def) = data.macro_def_id else { return };
    if def.is_local() || tcx.opt_item_name(def).is_none_or(|item| item.as_str() != "is_x86_feature_detected") {
        return;
    }
    let Some(std) = tcx.get_diagnostic_item(sym::HashMap) else { return };
    let original = tcx.module_children(std.krate.as_def_id()).iter().any(|entry| {
        entry.ident.name.as_str() == "is_x86_feature_detected"
            && entry.vis.is_public()
            && entry.res.opt_def_id() == Some(def)
    });
    let call = data.call_site;
    if call.from_expansion() {
        let outer = call.ctxt().outer_expn_data();
        // Keep the actual defining tokens and the identity of the local
        // macro. The caller must also check the transcriber, not just the
        // spelling at the outermost invocation.
        if let Some(id) = outer.macro_def_id
            && id.is_local()
            && let Some(ident) = tcx.def_ident_span(id)
            && !ident.from_expansion()
            && !tcx.visibility(id).is_public()
        {
            let raw = Span::with_root_ctxt(call.lo(), call.hi());
            println!(
                "cpu_macro\t{}\t{}\t{original}\t{}\t{}\t{}",
                location(tcx, raw),
                location(tcx, raw.shrink_to_hi()),
                location(tcx, ident),
                tcx.def_path(owner.to_def_id()).to_string_no_crate_verbose(),
                tcx.def_path_str(def),
            );
        } else {
            println!("cpu_block\t{}", tcx.def_path(owner.to_def_id()).to_string_no_crate_verbose());
        }
        return;
    }
    // A closure supplied as an expression argument still has the source
    // context of the caller. Resolve the enclosing function's expansion
    // to distinguish a local declarative macro from an opaque one.
    let function = tcx.def_span(tcx.typeck_root_def_id_local(owner));
    if function.from_expansion() {
        let outer = function.ctxt().outer_expn_data();
        if !outer.call_site.from_expansion()
            && outer.call_site.contains(call)
            && let Some(id) = outer.macro_def_id
            && id.is_local()
            && !tcx.visibility(id).is_public()
            && let Some(ident) = tcx.def_ident_span(id)
            && !ident.from_expansion()
        {
            println!(
                "cpu_argument\t{}\t{}\t{original}\t{}\t{}\t{}",
                location(tcx, call),
                location(tcx, call.shrink_to_hi()),
                location(tcx, ident),
                tcx.def_path(owner.to_def_id()).to_string_no_crate_verbose(),
                tcx.def_path_str(def)
            );
            return;
        }
    }
    println!(
        "cpu_detect\t{}\t{}\t{original}\t{}",
        location(tcx, call),
        location(tcx, call.shrink_to_hi()),
        tcx.def_path_str(def)
    );
}

// An architecture-specific Rust body can remain native only if every
// caller invokes the actual definition directly and the body survives
// being compiled in its own crate. Never infer identity from a spelling.
use super::{Callbacks, Compilation, Compiler, ExprKind, TypeckResults, Visitor, intravisit, ty};
use hir::def_id::DefId;
use rustc_middle::mir::{self, pretty::MirWriter};
use std::io::Write;

pub struct Module(pub String);

struct Calls<'a, 'tcx> {
    callers: &'a mut std::collections::BTreeMap<String, DefId>,
    tcx: TyCtxt<'tcx>,
    owner: DefId,
    ck: &'tcx TypeckResults<'tcx>,
    target: DefId,
}

impl<'tcx> Visitor<'tcx> for Calls<'_, 'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        if let ExprKind::Path(ref path) = e.kind
            && self.ck.qpath_res(path, e.hir_id).opt_def_id() == Some(self.target)
        {
            self.callers.insert(self.tcx.def_path(self.owner).to_string_no_crate_verbose(), self.owner);
            let direct = self.owner != self.target
                && matches!(self.tcx.def_kind(self.owner), DefKind::Fn | DefKind::AssocFn)
                && !e.span.from_expansion()
                && matches!(self.tcx.parent_hir_node(e.hir_id), hir::Node::Expr(call)
                    if matches!(call.kind, ExprKind::Call(f, _) if f.hir_id == e.hir_id)
                        && !call.span.from_expansion());
            println!(
                "call\t{direct}\t{}\t{}",
                self.tcx.def_path(self.owner).to_string_no_crate_verbose(),
                location(self.tcx, e.span)
            );
        }
        intravisit::walk_expr(self, e);
    }
}

fn render(tcx: TyCtxt<'_>, target: DefId) -> Vec<u8> {
    let writer = MirWriter::new(tcx);
    let mut out = Vec::new();
    let prefix = format!("{}::", tcx.def_path(target).to_string_no_crate_verbose());
    for &owner in tcx.mir_keys(()) {
        let id = owner.to_def_id();
        let path = tcx.def_path(id).to_string_no_crate_verbose();
        if id != target && !path.starts_with(&prefix) {
            continue;
        }
        writeln!(out, "body {path}").unwrap();
        if let Some((value, t)) = tcx.trivial_const(owner) {
            writeln!(out, "const {t} = {};", mir::Const::Val(value, t)).unwrap();
            continue;
        }
        let body = tcx.instance_mir(ty::InstanceKind::Item(id));
        writer.write_mir_fn(body, &mut out).unwrap();
        for promoted in tcx.promoted_mir(owner) {
            writer.write_mir_fn(promoted, &mut out).unwrap();
        }
    }
    out
}

impl Callbacks for Module {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        if self.0.is_empty() {
            // A second instance of a dependency with storage or native
            // symbols could have different state from the translated one.
            for item in tcx.hir_free_items() {
                let id = item.owner_id.to_def_id();
                if matches!(tcx.def_kind(id), DefKind::Static { .. } | DefKind::ForeignMod | DefKind::GlobalAsm)
                    || (matches!(tcx.def_kind(id), DefKind::Fn) && tcx.codegen_fn_attrs(id).contains_extern_indicator())
                {
                    println!("state\t{}", location(tcx, tcx.def_span(id)));
                }
            }
            println!("dependency-complete");
            return Compilation::Stop;
        }
        let bodies = tcx
            .hir_free_items()
            .map(|i| i.owner_id.to_def_id())
            .filter(|&id| tcx.def_kind(id) == DefKind::Fn && tcx.def_path(id).to_string_no_crate_verbose() == self.0);
        let imports = tcx.hir_crate_items(()).foreign_items().map(|i| i.owner_id.to_def_id()).filter(|&id| {
            tcx.def_kind(id) == DefKind::Fn
                && format!(
                    "{}::{}",
                    tcx.def_path(tcx.parent(tcx.parent(id))).to_string_no_crate_verbose(),
                    tcx.item_name(id)
                ) == self.0
        });
        let mut found = bodies.chain(imports);
        let Some(target) = found.next() else { return Compilation::Stop };
        if found.next().is_some() || tcx.visibility(target).is_public() {
            return Compilation::Stop;
        }
        let sig = tcx.fn_sig(target).instantiate_identity().skip_norm_wip().skip_binder();
        let slice = |t: ty::Ty<'tcx>, mutable: bool| {
            matches!(*t.kind(), ty::Ref(_, element, m) if m.is_mut() == mutable
                && matches!(*element.kind(), ty::Slice(t) if t == tcx.types.u8))
        };
        if sig.abi() != rustc_abi::ExternAbi::Rust
            || !sig.output().is_unit()
            || !matches!(sig.inputs(), [a, b] if slice(*a,true) && slice(*b,false))
        {
            return Compilation::Stop;
        }
        println!("source\t{}", location(tcx, tcx.def_span(target)));
        let mut callers = std::collections::BTreeMap::new();
        for owner in tcx.hir_body_owners() {
            let body = tcx.hir_body_owned_by(owner);
            Calls { tcx, owner: owner.to_def_id(), ck: tcx.typeck(owner), target, callers: &mut callers }
                .visit_body(body);
        }
        let print = |id| {
            let bytes = ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!(render(tcx, id)));
            std::io::stdout().write_all(&bytes).unwrap();
        };
        println!("module-complete");
        if tcx.def_kind(tcx.parent(target)) != DefKind::ForeignMod {
            print(target);
        }
        println!("callers");
        for owner in callers.into_values() {
            print(owner);
        }
        Compilation::Stop
    }
}
