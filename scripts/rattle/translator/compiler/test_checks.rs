//! Record the exact expansion and the resolved type arguments separately.
//! No crate name or macro spelling establishes what a test checks.
use super::*;
use rustc_ast::visit as ast_visit;
use rustc_span::hygiene::{ExpnKind, MacroKind};

pub struct Inspect;

fn site(tcx: TyCtxt<'_>, span: Span) -> Option<String> {
    let data = span.ctxt().outer_expn_data();
    let ExpnKind::Macro(MacroKind::Bang, _) = data.kind else { return None };
    let call = data.call_site;
    let id = data.macro_def_id?;
    if call.from_expansion() || id.is_local() {
        return None;
    }
    Some(format!("{}\t{}\t{}", location(tcx, call), location(tcx, call.shrink_to_hi()), tcx.crate_name(id.krate)))
}

struct Expansions<'tcx>(TyCtxt<'tcx>);
impl<'a> ast_visit::Visitor<'a> for Expansions<'_> {
    fn visit_item(&mut self, item: &'a rustc_ast::Item) {
        if item.span.from_expansion() {
            let span = item.span.source_callsite();
            let coordinate = format!("{}\t{}", location(self.0, span), location(self.0, span.shrink_to_hi()));
            if let Some(site) = site(self.0, item.span)
                && matches!(item.kind, rustc_ast::ItemKind::Const(..))
            {
                println!("item\t{site}\t{:?}", rustc_ast_pretty::pprust::item_to_string(item));
            } else {
                println!("other\t{coordinate}");
            }
            return;
        }
        ast_visit::walk_item(self, item);
    }
}

struct Uses<'tcx> {
    tcx: TyCtxt<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
}

impl<'tcx> Visitor<'tcx> for Uses<'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        if let ExprKind::Path(hir::QPath::Resolved(None, path)) = e.kind
            && let Some(site) = site(self.tcx, e.span)
            && let ty::FnDef(id, args) = *self.ck.expr_ty(e).kind()
        {
            let args = args.skip_binder();
            let kind = if self.tcx.is_intrinsic(id, rustc_span::sym::transmute) {
                "size"
            } else if id.is_local() && self.tcx.def_span(id).source_callsite() == e.span.source_callsite() {
                "local"
            } else {
                "other"
            };
            let number = |t: ty::Ty<'tcx>| matches!(t.kind(), ty::Int(_) | ty::Uint(_) | ty::Float(_));
            if args.len() == 2
                && let Some(a) = args[0].as_type()
                && let Some(b) = args[1].as_type()
                && number(a)
                && number(b)
                && let Some(generic) = path.segments.last().and_then(|s| s.args)
                && let [hir::GenericArg::Type(left), hir::GenericArg::Type(right)] = generic.args
                && let hir::TyKind::Path(hir::QPath::Resolved(None, ty)) = right.kind
                && let Some(first) = ty.segments.first()
                && let Res::Def(DefKind::Mod, root) = first.res
                && !root.is_local()
                && root.index == hir::def_id::CRATE_DEF_INDEX
            {
                // A crate may re-export a primitive from core. Check its
                // first path segment as well as the final type, so a local
                // module with the same name cannot receive this rewrite.
                println!(
                    "typed\t{site}\t{kind}\t{a}\t{b}\t{}\t{}\t{}",
                    self.tcx.crate_name(root.krate),
                    location(self.tcx, left.span),
                    location(self.tcx, right.span)
                );
            } else {
                println!("other\t{site}");
            }
        }
        intravisit::walk_expr(self, e);
    }
}

impl Callbacks for Inspect {
    fn after_expansion<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let krate = tcx.resolver_for_lowering().1.borrow();
        let mut v = Expansions(tcx);
        for item in &krate.items {
            ast_visit::Visitor::visit_item(&mut v, item);
        }
        Compilation::Continue
    }
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        for owner in tcx.hir_body_owners() {
            let mut v = Uses { tcx, ck: tcx.typeck(owner) };
            v.visit_body(tcx.hir_body_owned_by(owner));
        }
        Compilation::Stop
    }
}
