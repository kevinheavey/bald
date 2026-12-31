//! Resolve uses of packed fields on the original representation. A field
//! name alone cannot identify a record, even in a single source file.
use super::*;
use rustc_span::hygiene::{ExpnKind, MacroKind};

pub struct Inspect;

// Identical storage does not imply the same register classification.
// Reject by-value exports, imports and resolved calls, including records
// nested in another C aggregate. A pointer does not pass its pointee.
fn abi_value<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>, depth: usize) {
    if depth > 64 {
        println!("unsupported\tforeign aggregate depth");
        return;
    }
    if let Some(adt) = packed(t) {
        println!("foreign\t{}", name(tcx, adt));
        // Even an untranslated private union can contain a translated
        // record. Its nested fields must still be checked.
        if adt.is_struct() {
            return;
        }
    }
    match t.kind() {
        ty::Adt(adt, args) => {
            for field in adt.all_fields() {
                abi_value(tcx, field.ty(tcx, args).skip_norm_wip(), depth + 1);
            }
        }
        ty::Array(inner, _) => abi_value(tcx, *inner, depth + 1),
        ty::Tuple(items) => {
            for item in items.iter() {
                abi_value(tcx, item, depth + 1);
            }
        }
        ty::FnPtr(..) => abi(tcx, t.fn_sig(tcx).skip_binder(), depth + 1),
        ty::Alias(..) | ty::Param(..) => println!("unsupported\tunresolved foreign aggregate"),
        _ => (),
    }
}

fn abi<'tcx>(tcx: TyCtxt<'tcx>, signature: ty::FnSig<'tcx>, depth: usize) {
    if signature.abi() != rustc_abi::ExternAbi::Rust {
        for t in signature.inputs().iter().copied().chain([signature.output()]) {
            abi_value(tcx, t, depth);
        }
    }
}

fn name(tcx: TyCtxt<'_>, adt: ty::AdtDef<'_>) -> String {
    let id = adt.did();
    format!("{}{}", tcx.crate_name(id.krate), tcx.def_path(id).to_string_no_crate_verbose())
}

pub(super) fn exported_union<'tcx>(tcx: TyCtxt<'tcx>, def: ty::AdtDef<'tcx>) -> bool {
    def.is_union() && def.repr().c() && tcx.effective_visibilities(()).is_exported(def.did().expect_local())
}

fn packed<'tcx>(t: ty::Ty<'tcx>) -> Option<ty::AdtDef<'tcx>> {
    if let ty::Adt(adt, _) = t.kind()
        && (adt.is_union() && adt.repr().c() || adt.is_struct() && adt.repr().pack.is_some())
    {
        return Some(*adt);
    }
    None
}

fn position(tcx: TyCtxt<'_>, s: Span) -> String {
    format!("{}\t{}", location(tcx, s.shrink_to_lo()), location(tcx, s.shrink_to_hi()))
}

fn canonical(t: ty::Ty<'_>) -> String {
    ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!(t.to_string()))
}

fn union_declaration<'tcx>(tcx: TyCtxt<'tcx>, adt: ty::AdtDef<'tcx>) -> Option<()> {
    let id = adt.did();
    if tcx.generics_of(id).count() != 0
        || tcx.def_kind(tcx.parent(id)) != DefKind::Mod
        || adt.repr().packed()
        || adt.repr().align.is_some()
    {
        return None;
    }
    let env = ty::TypingEnv::fully_monomorphized();
    let t = tcx.type_of(id).instantiate_identity().skip_norm_wip();
    let layout = tcx.layout_of(env.as_query_input(t)).ok()?;
    if !tcx.type_is_copy_modulo_regions(env, t) || layout.size.bytes() == 0 {
        return None;
    }
    let key = name(tcx, adt);
    let at = location(tcx, tcx.def_ident_span(id)?);
    println!("union\t{key}\t{at}\t{}\t{}", layout.size.bytes(), layout.align.abi.bytes());
    for (i, f) in adt.non_enum_variant().fields.iter().enumerate() {
        let field = tcx.type_of(f.did).instantiate_identity().skip_norm_wip();
        let dims = tcx.layout_of(env.as_query_input(field)).ok()?;
        if !f.vis.is_public() || !tcx.type_is_copy_modulo_regions(env, field) {
            return None;
        }
        match field.kind() {
            ty::Uint(..) | ty::Int(..) => (),
            ty::RawPtr(..) if dims.size.bytes() == 8 => (),
            ty::Array(element, _) if element.is_integral() => (),
            ty::Adt(d, args) if d.is_struct() && d.repr().c() && !d.repr().packed() && args.is_empty() => (),
            _ => return None,
        }
        println!(
            "field\t{key}\t{}\tmember\t{}\t{}\t{}\t{}",
            f.name,
            layout.fields.offset(i).bytes(),
            dims.size.bytes(),
            dims.align.abi.bytes(),
            canonical(field)
        );
    }
    Some(())
}

// A private packed field can carry a nominal integer through several
// wrappers. Require the whole path to be local, monomorphic and Copy.
// The syntax pass places the byte conversion next to the original
// constructors so private fields never need a wider visibility.
fn nominal<'tcx>(tcx: TyCtxt<'tcx>, mut t: ty::Ty<'tcx>) -> Option<String> {
    let env = ty::TypingEnv::fully_monomorphized();
    let mut names = vec![];
    let mut module = None;
    while let ty::Adt(def, args) = t.kind() {
        let id = def.did();
        let parent = tcx.parent(id);
        if !id.is_local()
            || !def.is_struct()
            || !def.repr().transparent()
            || !args.is_empty()
            || tcx.def_kind(parent) != DefKind::Mod
            || module.replace(parent).is_some_and(|m| m != parent)
            || def.non_enum_variant().fields.len() != 1
            || !tcx.type_is_copy_modulo_regions(env, t)
        {
            return None;
        }
        let field = def.non_enum_variant().fields.iter().next()?;
        if field.name.as_str() != "0" {
            return None;
        }
        let inner = field.ty(tcx, args).skip_norm_wip();
        let a = tcx.layout_of(env.as_query_input(t)).ok()?;
        let b = tcx.layout_of(env.as_query_input(inner)).ok()?;
        if (a.size, a.align.abi, a.fields.offset(0).bytes()) != (b.size, b.align.abi, 0) {
            return None;
        }
        let key = name(tcx, *def);
        println!("nominal\t{key}\t{}", location(tcx, tcx.def_ident_span(id)?));
        names.push(key);
        t = inner;
    }
    if !t.is_integral() || names.is_empty() {
        return None;
    }
    Some(format!("nominal:{t}:{}", names.join(",")))
}

fn declaration<'tcx>(tcx: TyCtxt<'tcx>, adt: ty::AdtDef<'tcx>) -> Option<()> {
    let id = adt.did();
    let key = name(tcx, adt);
    let pack = adt.repr().pack?.bytes();
    let internal = !tcx.effective_visibilities(()).is_exported(id.expect_local());
    if !adt.repr().c() {
        if pack != 1 || !internal {
            return None;
        }
        println!("rust-layout\t{key}");
    }
    if tcx.generics_of(id).count() != 0 || tcx.def_kind(tcx.parent(id)) != DefKind::Mod || !matches!(pack, 1 | 2 | 4) {
        return None;
    }
    let t = tcx.type_of(id).instantiate_identity().skip_norm_wip();
    let env = ty::TypingEnv::fully_monomorphized();
    let layout = tcx.layout_of(env.as_query_input(t)).ok()?;
    let align = layout.align.abi.bytes();
    if align > pack {
        return None;
    }
    let at = location(tcx, tcx.def_ident_span(id)?);
    println!("record\t{key}\t{at}\t{}\t{align}\t{pack}", layout.size.bytes());
    for (i, f) in adt.non_enum_variant().fields.iter().enumerate() {
        let field = tcx.type_of(f.did).instantiate_identity().skip_norm_wip();
        let field_layout = tcx.layout_of(env.as_query_input(field)).ok()?;
        let natural = field_layout.align.abi.bytes();
        let kind = match field.kind() {
            ty::Uint(..) | ty::Int(..) if natural > pack => field.to_string(),
            ty::Uint(..) | ty::Int(..) => "plain".to_owned(),
            ty::Array(element, _) if natural <= pack && element.is_integral() => "plain".to_owned(),
            ty::Adt(def, _) if internal && pack == 1 && natural > pack && def.repr().transparent() => {
                nominal(tcx, field)?
            }
            ty::Adt(def, args)
                if def.did().is_local()
                    && exported_union(tcx, *def)
                    && args.is_empty()
                    && tcx.parent(def.did()) == tcx.parent(id)
                    && pack == 1
                    && natural > pack =>
            {
                format!("payload:{}", name(tcx, *def))
            }
            // A naturally aligned C field stays exactly as declared.
            // Do not infer representation from the name of a type alias.
            ty::Adt(def, args)
                if def.is_struct()
                    && def.repr().c()
                    && args.is_empty()
                    && natural <= pack
                    && tcx.type_is_copy_modulo_regions(env, field) =>
            {
                "plain".to_owned()
            }
            _ => return None,
        };
        println!(
            "field\t{key}\t{}\t{kind}\t{}\t{}\t{natural}\t{}",
            f.name,
            layout.fields.offset(i).bytes(),
            field_layout.size.bytes(),
            canonical(field)
        );
    }
    Some(())
}

struct Uses<'tcx> {
    tcx: TyCtxt<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
}

impl<'tcx> Uses<'tcx> {
    // The generated accessor borrows the union itself. A projection from
    // a raw pointer may be valid for a smaller allocation than the whole
    // union, so limit this borrow to ordinary named places.
    fn member_place(&self, e: &'tcx hir::Expr<'tcx>) -> bool {
        if self.ck.expr_ty(e).peel_refs() != self.ck.expr_ty_adjusted(e) {
            return false;
        }
        match e.kind {
            ExprKind::Path(ref p) => matches!(self.ck.qpath_res(p, e.hir_id), Res::Local(_)),
            ExprKind::Field(base, _) => self.member_place(base),
            _ => false,
        }
    }

    // Only the final place may be read. The surrounding C structs can
    // contain uninitialized fields, even when this integer is valid.
    // Stay on direct, naturally aligned field paths with no implicit
    // conversion, indexing, or user-provided dereference.
    fn member_op(&self, e: &'tcx hir::Expr<'tcx>, base: &'tcx hir::Expr<'tcx>) -> &'static str {
        if !self.member_place(base) {
            return "projection";
        }
        let mut leaf = e;
        while let hir::Node::Expr(p) = self.tcx.parent_hir_node(leaf.hir_id)
            && let ExprKind::Field(prev, _) = p.kind
            && prev.hir_id == leaf.hir_id
        {
            if !self.ck.expr_adjustments(leaf).is_empty()
                || !matches!(self.ck.expr_ty(leaf).kind(),
                    ty::Adt(def, args) if (def.is_struct() || def.is_union())
                        && def.repr().c() && !def.repr().packed() && args.is_empty())
            {
                return "projection";
            }
            leaf = p;
        }
        if !self.member_value(leaf) {
            "projection"
        } else if leaf.hir_id == e.hir_id {
            "read"
        } else if self.ck.expr_ty(leaf).is_integral() {
            "part"
        } else {
            "projection"
        }
    }

    fn member_value(&self, e: &'tcx hir::Expr<'tcx>) -> bool {
        if !self.ck.expr_adjustments(e).is_empty() {
            return false;
        }
        match self.tcx.parent_hir_node(e.hir_id) {
            hir::Node::LetStmt(s) => {
                matches!(s.pat.kind, hir::PatKind::Binding(hir::BindingMode::NONE | hir::BindingMode::MUT, _, _, None))
            }
            hir::Node::Block(block) => block.expr.is_some_and(|v| v.hir_id == e.hir_id),
            hir::Node::Expr(p) => match p.kind {
                ExprKind::Call(_, args) | ExprKind::MethodCall(_, _, args, _) => {
                    args.iter().any(|v| v.hir_id == e.hir_id)
                }
                ExprKind::Assign(_, rhs, _) => rhs.hir_id == e.hir_id,
                ExprKind::Binary(..) => self.ck.type_dependent_def_id(p.hir_id).is_none(),
                ExprKind::Ret(_) | ExprKind::Cast(..) | ExprKind::Tup(..) | ExprKind::Array(..) => true,
                _ => false,
            },
            _ => false,
        }
    }

    // Primitive assignment evaluates the RHS before its place. A direct
    // local may be repeated. An array or slice index must run just once.
    fn update(
        &self,
        base: &'tcx hir::Expr<'tcx>,
        left: &'tcx hir::Expr<'tcx>,
        right: &'tcx hir::Expr<'tcx>,
    ) -> &'static str {
        let local = |e: &'tcx hir::Expr<'tcx>| {
            matches!(e.kind, ExprKind::Path(ref p) if matches!(self.ck.qpath_res(p,e.hir_id),Res::Local(_)))
                && self.ck.expr_ty(e).peel_refs() == self.ck.expr_ty_adjusted(e)
        };
        if !self.ck.expr_ty(left).is_integral()
            || !self.ck.expr_ty(right).is_integral()
            || !self.ck.expr_adjustments(left).is_empty()
            || !self.ck.expr_adjustments(right).is_empty()
        {
            return "update";
        }
        if local(base) {
            return "compound";
        }
        if let ExprKind::Index(array, index, _) = base.kind
            && local(array)
            && matches!(self.ck.expr_ty_adjusted(array).kind(), ty::Array(..) | ty::Slice(..))
            && self.ck.expr_ty(index) == self.tcx.types.usize
            && self.ck.type_dependent_def_id(base.hir_id).is_none()
            && self.ck.expr_adjustments(base).is_empty()
        {
            return "indexed";
        }
        "update"
    }

    fn emit(&self, adt: Option<ty::AdtDef<'tcx>>, field: rustc_span::Symbol, action: &str, span: Span) {
        if let Some(adt) = adt {
            println!("use\t{}\t{field}\t{action}\t{}", name(self.tcx, adt), position(self.tcx, span));
        } else if !span.from_expansion() {
            // The same tokens can refer to an ordinary field in a second
            // expansion or test build. Editing them would change both.
            println!("plain\t{action}\t{}", position(self.tcx, span));
        }
    }
}

impl<'tcx> Visitor<'tcx> for Uses<'tcx> {
    fn visit_pat(&mut self, p: &'tcx hir::Pat<'tcx>) {
        if let hir::PatKind::Struct(_, fields, _) = p.kind
            && let Some(record) = packed(self.ck.pat_ty(p))
        {
            for field in fields {
                self.emit(Some(record), field.ident.name, "pattern", field.span);
            }
        }
        intravisit::walk_pat(self, p);
    }

    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        match e.kind {
            ExprKind::Call(f, _) => {
                let ty = self.ck.expr_ty_adjusted(f);
                if matches!(ty.kind(), ty::FnPtr(..) | ty::FnDef(..)) {
                    abi(self.tcx, ty.fn_sig(self.tcx).skip_binder(), 0);
                }
            }
            ExprKind::Field(base, field) => {
                let rec = packed(self.ck.expr_ty_adjusted(base));
                let parent = self.tcx.parent_hir_node(e.hir_id);
                let (action, span) = if rec.is_some_and(|d| d.is_union()) {
                    (self.member_op(e, base), e.span)
                } else {
                    match parent {
                        hir::Node::Expr(p) => match p.kind {
                            ExprKind::Assign(left, right, _) if e.hir_id == left.hir_id => ("write", right.span),
                            ExprKind::AssignOp(_, left, right) if e.hir_id == left.hir_id => {
                                (self.update(base, left, right), p.span)
                            }
                            ExprKind::AddrOf(..) => ("address", e.span),
                            _ => ("read", e.span),
                        },
                        _ => ("read", e.span),
                    }
                };
                self.emit(rec, field.name, action, span);
            }
            ExprKind::Struct(_, fields, _) => {
                let rec = packed(self.ck.expr_ty(e));
                if !rec.is_some_and(|d| d.is_union()) && !e.span.from_expansion() {
                    println!("plain\tmake\t{}", position(self.tcx, e.span));
                }
                for field in fields {
                    if rec.is_some_and(|d| d.is_union()) {
                        self.emit(rec, field.ident.name, "make", e.span);
                    } else {
                        let action = if field.is_shorthand { "short" } else { "init" };
                        self.emit(rec, field.ident.name, action, field.expr.span);
                    }
                }
            }
            _ => (),
        }
        intravisit::walk_expr(self, e);
    }
}

impl Callbacks for Inspect {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        for item in tcx.hir_free_items() {
            let def = item.owner_id.to_def_id();
            if tcx.def_kind(def) == DefKind::Union {
                let adt = tcx.adt_def(def);
                if exported_union(tcx, adt) && union_declaration(tcx, adt).is_none() {
                    println!("unsupported\t{}", name(tcx, adt));
                }
            }
            if tcx.def_kind(def) == DefKind::Struct {
                let adt = tcx.adt_def(def);
                if adt.repr().pack.is_some() && declaration(tcx, adt).is_none() {
                    println!("unsupported\t{}", name(tcx, adt));
                }
            }
        }
        for item in tcx.hir_crate_items(()).foreign_items() {
            let id = item.owner_id.to_def_id();
            if tcx.def_kind(id) == DefKind::Fn {
                abi(tcx, tcx.fn_sig(id).instantiate_identity().skip_binder(), 0);
            }
        }
        for owner in tcx.hir_body_owners() {
            if matches!(tcx.def_kind(owner), DefKind::Fn | DefKind::AssocFn) {
                abi(tcx, tcx.fn_sig(owner).instantiate_identity().skip_binder(), 0);
            }
            if tcx.def_kind(owner) == DefKind::AssocFn {
                let parent = tcx.parent(owner.to_def_id());
                let expansion = tcx.def_span(parent).ctxt().outer_expn_data();
                // Only known built-in derives can be left to regenerate
                // field operations on the new representation.
                if tcx.is_automatically_derived(parent)
                    && let ExpnKind::Macro(MacroKind::Derive, derive) = expansion.kind
                    && matches!(derive.as_str(), "Clone" | "Debug" | "PartialEq" | "Eq" | "Default" | "Copy")
                    && expansion.macro_def_id.is_some_and(|d| tcx.crate_name(d.krate) == rustc_span::sym::core)
                {
                    continue;
                }
            }
            let mut visitor = Uses { tcx, ck: tcx.typeck(owner) };
            visitor.visit_body(tcx.hir_body_owned_by(owner));
        }
        println!("packed-complete");
        Compilation::Stop
    }
}
