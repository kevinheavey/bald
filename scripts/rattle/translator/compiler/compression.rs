//! Typed evidence for the private const arrays, output views and allocator
//! comparisons in a packed checksumming codec. No matching by package ID.
use super::{DefKind, ExprKind, Res, TyCtxt, TypeckResults, box_slice, hir, location, ty};
use ty::consts::ConstExt;

pub(super) fn inspect<'t>(tcx: TyCtxt<'t>, ck: &TypeckResults<'t>, e: &'t hir::Expr<'t>) -> Option<()> {
    let loc = |expr: &hir::Expr<'t>| location(tcx, expr.span);
    let end = |expr: &hir::Expr<'t>| location(tcx, expr.span.shrink_to_hi());
    match e.kind {
        ExprKind::AddrOf(rustc_ast::BorrowKind::Ref, m, deref) => {
            let ExprKind::Unary(hir::UnOp::Deref, outer) = deref.kind else { return None };
            let ExprKind::Cast(inner, _) = outer.kind else { return None };
            let ExprKind::Cast(arg, _) = inner.kind else { return None };
            let ty::Ref(_, source, from) = *ck.expr_ty(arg).kind() else { return None };
            let ty::Ref(_, dest, to) = *ck.expr_ty(e).kind() else { return None };
            let ty::Slice(byte) = *source.kind() else { return None };
            let ty::Slice(slot) = *dest.kind() else { return None };
            if byte != tcx.types.u8
                || slot != ty::Ty::new_maybe_uninit(tcx, byte)
                || from != m
                || to != m
                || !matches!(*ck.expr_ty(inner).kind(),ty::RawPtr(t,k) if t==source && k==m)
                || !matches!(*ck.expr_ty(outer).kind(),ty::RawPtr(t,k) if t==dest && k==m)
                || [e, deref, inner, outer, arg].iter().any(|x| x.span.from_expansion())
                || !ck.expr_adjustments(inner).is_empty()
                || !ck.expr_adjustments(outer).is_empty()
            {
                return None;
            }
            let binding = box_slice::binding(ck, arg)?;
            println!(
                "codec_bytes\t{}\t{}\t{}\t{}\t{}\t{}",
                loc(e),
                end(e),
                loc(arg),
                end(arg),
                location(tcx, tcx.hir_span(binding)),
                m.is_mut()
            );
        }
        ExprKind::Binary(op, left, right) if op.node == hir::BinOpKind::Eq => {
            let lhs = ck.expr_ty(left);
            if !matches!(lhs.kind(), ty::FnPtr(..))
                || ck.expr_ty(right) != lhs
                || lhs.fn_sig(tcx).skip_binder().abi() != (rustc_abi::ExternAbi::C { unwind: false })
                || ck.type_dependent_def_id(e.hir_id).is_some_and(|id| id.is_local())
                || e.span.from_expansion()
            {
                return None;
            }
            let ExprKind::Field(receiver, field) = left.kind else { return None };
            let ExprKind::Field(value, other) = right.kind else { return None };
            let ExprKind::Path(ref path) = value.kind else { return None };
            let Res::Def(DefKind::Static { mutability: hir::Mutability::Not, .. }, id) =
                ck.qpath_res(path, value.hir_id)
            else {
                return None;
            };
            if !id.is_local()
                || field.name != other.name
                || [left, right, receiver, value].iter().any(|x| x.span.from_expansion())
                || ck.expr_ty(receiver).peel_refs() != ck.expr_ty(value)
            {
                return None;
            }
            box_slice::binding(ck, receiver)?;
            println!(
                "codec_equal\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                loc(e),
                end(e),
                loc(left),
                end(left),
                loc(right),
                end(right),
                lhs
            );
        }
        ExprKind::Path(ref path) => {
            let Res::Def(kind, id) = ck.qpath_res(path, e.hir_id) else { return None };
            if !id.is_local() || !matches!(kind, DefKind::AssocConst { .. } | DefKind::Fn) {
                return None;
            }
            if kind == DefKind::Fn && tcx.is_foreign_item(id) {
                let owner = tcx.def_path(e.hir_id.owner.to_def_id()).to_string_no_crate_verbose();
                let signature = ck.expr_ty(e).fn_sig(tcx);
                println!("codec_foreign\t{owner}\t{}\t{signature}", tcx.item_name(id));
                return Some(());
            }
            let args = ck.node_args(e.hir_id);
            if args.len() != 1 {
                return None;
            }
            let n = args[0].as_const()?;
            if !tcx
                .type_of(tcx.generics_of(id).param_at(0, tcx).def_id)
                .instantiate_identity()
                .skip_norm_wip()
                .is_usize()
            {
                return None;
            }
            let key = match (kind, ck.expr_ty(e).kind()) {
                (DefKind::Fn, ty::FnDef(..)) => {
                    let sig = ck.expr_ty(e).fn_sig(tcx).skip_binder();
                    let [start, data] = sig.inputs() else { return None };
                    if *start != tcx.types.u32
                        || sig.output() != tcx.types.u32
                        || !matches!(*data.kind(),ty::Ref(_,s,hir::Mutability::Not) if matches!(s.kind(),ty::Slice(b) if *b==tcx.types.u8))
                    {
                        return None;
                    }
                    "codec_width"
                }
                (DefKind::AssocConst { .. }, ty::Adt(_, _)) => "codec_init",
                (DefKind::AssocConst { .. }, ty::Array(t, _)) if matches!(t.kind(),ty::Array(x,_) if *x==tcx.types.u32) => {
                    "codec_table"
                }
                _ => return None,
            };
            let env = ty::TypingEnv::post_analysis(tcx, e.hir_id.owner.def_id);
            let n = tcx
                .try_normalize_erasing_regions(env, ty::Unnormalized::new_wip(n))
                .ok()
                .and_then(|v| v.try_to_target_usize(tcx))
                .map(|v| v.to_string())
                .unwrap_or_else(|| "?".to_owned());
            println!("{key}\t{}\t{}\t{}\t{}\t{n}", location(tcx, tcx.def_span(id)), tcx.item_name(id), loc(e), end(e));
        }
        _ => return None,
    }
    Some(())
}

// The extra const normalizations belong only to codec candidates. Keep
// them out of ordinary discovery, in particular for open user generics.
// Only specialize a direct packed call with a local register input and
// a fully initialized, pointer-free 32-byte constant. In particular,
// never infer a vector's value from its spelling or a transmute idiom.
fn factor<'t>(tcx: TyCtxt<'t>, ck: &TypeckResults<'t>, e: &'t hir::Expr<'t>) -> Option<(hir::HirId, String)> {
    use rustc_middle::mir::{
        ConstValue,
        interpret::{GlobalAlloc, alloc_range},
    };

    let ExprKind::Call(function, [left, right]) = e.kind else { return None };
    let ExprKind::Path(ref path) = function.kind else { return None };
    let Res::Def(DefKind::Fn, id) = ck.qpath_res(path, function.hir_id) else { return None };
    let op = tcx.item_name(id);
    if !matches!(op.as_str(), "_mm256_sad_epu8" | "_mm256_maddubs_epi16" | "_mm256_madd_epi16")
        || id.krate != tcx.get_diagnostic_item(rustc_span::sym::From)?.krate
        || [function, left, right, e].iter().any(|x| x.span.from_expansion() || !ck.expr_adjustments(x).is_empty())
    {
        return None;
    }
    let hir::Node::LetStmt(decl) = tcx.parent_hir_node(e.hir_id) else { return None };
    let hir::PatKind::Binding(hir::BindingMode::NONE, output, _, None) = decl.pat.kind else { return None };
    let input = box_slice::binding(ck, left)?;
    let ExprKind::Path(ref operand) = right.kind else { return None };
    let Res::Def(DefKind::Const, key) = ck.qpath_res(operand, right.hir_id) else { return None };
    let t = ck.expr_ty(e);
    if decl.ty.is_some()
        || decl.els.is_some()
        || decl.init?.hir_id != e.hir_id
        || decl.span.from_expansion()
        || input.owner != e.hir_id.owner
        || !key.is_local()
        || tcx.generics_of(key).count() != 0
        || !t.is_simd()
        || ck.expr_ty(left) != t
        || ck.expr_ty(right) != t
        || tcx.def_path_str(t.ty_adt_def()?.did()) != "std::arch::x86_64::__m256i"
    {
        return None;
    }
    let layout = tcx.layout_of(ty::TypingEnv::fully_monomorphized().as_query_input(t)).ok()?;
    let ConstValue::Indirect { alloc_id, offset } = tcx.const_eval_poly(key).ok()? else { return None };
    let GlobalAlloc::Memory(mem) = tcx.global_alloc(alloc_id) else { return None };
    if layout.size.bytes() != 32 || offset.bytes().checked_add(32)? > mem.inner().len() as u64 {
        return None;
    }
    let bytes = mem.inner().get_bytes_strip_provenance(&tcx, alloc_range(offset, layout.size)).ok()?;
    let data = bytes.iter().map(|b| format!("{b:02x}")).collect::<String>();
    let start = location(tcx, e.span);
    let end = location(tcx, e.span.shrink_to_hi());
    let from = location(tcx, tcx.hir_span(input));
    let to = location(tcx, tcx.hir_span(output));
    Some((output, format!("codec_factor\t{op}\t{start}\t{end}\t{from}\t{to}\t{data}")))
}

#[derive(Default)]
struct Factors {
    reads: std::collections::HashMap<hir::HirId, usize>,
    facts: Vec<(hir::HirId, String)>,
}

struct Walk<'t, 'a> {
    factors: &'a mut Factors,
    tcx: TyCtxt<'t>,
    ck: &'t TypeckResults<'t>,
}

impl<'t> super::Visitor<'t> for Walk<'t, '_> {
    fn visit_expr(&mut self, e: &'t hir::Expr<'t>) {
        if let Some(id) = box_slice::binding(self.ck, e) {
            *self.factors.reads.entry(id).or_default() += 1;
        }
        if let Some(fact) = factor(self.tcx, self.ck, e) {
            self.factors.facts.push(fact);
        }
        inspect(self.tcx, self.ck, e);
        limited(self.tcx, self.ck, e);
        super::intravisit::walk_expr(self, e);
    }
}

pub(super) struct Check;
impl super::Callbacks for Check {
    fn after_analysis<'t>(&mut self, _: &super::Compiler, tcx: TyCtxt<'t>) -> super::Compilation {
        use super::Visitor;
        let mut factors = Factors::default();
        for owner in tcx.hir_body_owners() {
            Walk { tcx, ck: tcx.typeck(owner), factors: &mut factors }.visit_expr(tcx.hir_body_owned_by(owner).value);
        }
        for (id, row) in factors.facts {
            println!("{row}\t{}", factors.reads.get(&id).copied().unwrap_or(0));
        }
        println!("codec-complete");
        super::Compilation::Stop
    }
}

// An output-buffer delegate takes a borrowed byte source and passes a
// single buffer/capacity callback to the destination trait. Check this
// shape on the selected generic definition *and* on its public copy.
// slice_calls compares the whole instantiated MIR, including the closure.
pub(super) fn byte_sink(tcx: TyCtxt<'_>, id: hir::def_id::DefId) -> Option<rustc_span::Span> {
    if tcx.def_kind(id) != DefKind::Fn || !tcx.parent(id).is_crate_root() || !tcx.visibility(id).is_public() {
        return None;
    }
    let sig = tcx.fn_sig(id).instantiate_identity().skip_norm_wip().skip_binder();
    let [dst, src, rest @ ..] = sig.inputs() else { return None };
    let bytes = ty::Ty::new_slice(tcx, tcx.types.u8);
    let ty::Adt(result, args) = *sig.output().kind() else { return None };
    if !sig.safety().is_safe()
        || sig.abi() != rustc_abi::ExternAbi::Rust
        || !tcx.is_diagnostic_item(rustc_span::sym::Result, result.did())
        || args.type_at(0) != tcx.types.usize
        || args.type_at(1) != tcx.types.usize
        || !matches!(*dst.kind(), ty::Ref(_, _, hir::Mutability::Mut))
        || !matches!(*src.kind(), ty::Ref(_,t,hir::Mutability::Not) if t == bytes)
        || !(rest.is_empty() || rest == [tcx.types.i32])
    {
        return None;
    }
    let body = tcx.hir_maybe_body_owned_by(id.as_local()?)?;
    let hir::PatKind::Binding(hir::BindingMode::NONE, output, _, None) = body.params.first()?.pat.kind else {
        return None;
    };
    let ExprKind::Block(outer, None) = body.value.kind else { return None };
    let ExprKind::Block(inner, None) = outer.expr?.kind else { return None };
    let call = inner.expr?;
    let ck = tcx.typeck(id.as_local()?);
    let (method, recv, arg, span) = match (tcx.generics_of(id).count(), call.kind) {
        (1, ExprKind::MethodCall(seg, recv, [arg], _)) if seg.args.is_none() => {
            (ck.type_dependent_def_id(call.hir_id)?, recv, arg, seg.ident.span)
        }
        // Name the original trait explicitly in a copy: an inherent
        // operation such as [u8]::fill takes precedence over a method.
        (0, ExprKind::Call(f, [recv, arg])) => {
            let ty::FnDef(method, _) = *ck.expr_ty(f).kind() else { return None };
            (method, recv, arg, f.span)
        }
        _ => return None,
    };
    let ExprKind::Closure(cb) = arg.kind else { return None };
    if !matches!(inner.rules, hir::BlockCheckMode::UnsafeBlock(hir::UnsafeSource::UserProvided))
        || !outer.stmts.is_empty()
        || !inner.stmts.is_empty()
        || !tcx.trait_of_assoc(method)?.is_local()
        || !tcx.fn_sig(method).instantiate_identity().skip_norm_wip().skip_binder().safety().is_unsafe()
        || box_slice::binding(ck, recv)? != output
        || tcx.hir_body(cb.body).params.len() != 2
        || [call, recv, arg].iter().any(|e| e.span.from_expansion())
    {
        return None;
    }
    Some(span)
}

// A downstream copy must live beside the original public root function.
// Do not follow a same-named re-export, private definition or other crate.
pub(super) fn sink_original(tcx: TyCtxt<'_>, new: hir::def_id::DefId, original: &str) -> Option<hir::def_id::DefId> {
    let root = tcx.parent(new);
    if !root.is_crate_root() {
        return None;
    }
    let mut matches = tcx.module_children(root).iter().filter_map(|entry| {
        let Res::Def(DefKind::Fn, d) = entry.res else { return None };
        (entry.vis.is_public()
            && entry.ident.name.as_str() == original
            && tcx.parent(d) == root
            && tcx.item_name(d) == entry.ident.name)
            .then_some(d)
    });
    let old = matches.next()?;
    matches.next().is_none().then_some(old)
}

// Only consider calls on the actual standard Take adapter over a concrete
// streaming decoder. The decoder inherits Read::read_buf, which initializes
// every offered slice before decoding. The emitter checks the body version.
fn limited<'t>(tcx: TyCtxt<'t>, ck: &TypeckResults<'t>, e: &'t hir::Expr<'t>) -> Option<()> {
    use hir::Mutability::{Mut, Not};
    let ExprKind::MethodCall(method, receiver, [buffer], _) = e.kind else {
        return None;
    };
    let token = method.ident;
    if !matches!(token.name.as_str(), "read_to_end" | "__zstd_read") {
        return None;
    }
    let ExprKind::MethodCall(take, source, [limit], _) = receiver.kind else {
        return None;
    };
    let ty::Adt(adapter, wrapped) = *ck.expr_ty(receiver).kind() else {
        return None;
    };
    let ty::Adt(dec, params) = *ck.expr_ty(source).kind() else {
        return None;
    };
    let alloc = tcx.get_diagnostic_item(rustc_span::sym::Vec)?.krate;
    let method_id = ck.type_dependent_def_id(e.hir_id)?;
    let take_id = ck.type_dependent_def_id(receiver.hir_id)?;
    let read = tcx.trait_of_assoc(take_id)?;
    let owner = tcx.trait_of_assoc(method_id)?;
    let path = |id| tcx.def_path(id).to_string_no_crate_verbose();
    if method.args.is_some()
        || !tcx.parent(e.hir_id.owner.def_id.to_def_id()).is_crate_root()
        || take.args.is_some()
        || adapter.did().krate != tcx.lang_items().copy_trait()?.krate
        || path(adapter.did()) != "::io::util::Take"
        || wrapped.len() != 1
        || wrapped.type_at(0) != ck.expr_ty(source)
        || read.krate != alloc
        || path(read) != "::io::read::Read"
        || tcx.item_name(take_id).as_str() != "take"
        || ck.expr_ty_adjusted(limit) != tcx.types.u64
        || !ck.expr_adjustments(source).is_empty()
        || params.len() != 2
        || dec.did().is_local()
        || tcx.crate_name(dec.did().krate).as_str() != "ruzstd"
        || path(dec.did()) != "::decoding::streaming_decoder::StreamingDecoder"
    {
        return None;
    }
    let ty::Ref(_, endpoint, Mut) = *ck.expr_ty_adjusted(receiver).kind() else {
        return None;
    };
    let ty::Ref(_, dest, Mut) = *ck.expr_ty_adjusted(buffer).kind() else {
        return None;
    };
    let ty::Ref(_, reference, Mut) = *params[0].as_type()?.kind() else {
        return None;
    };
    let ty::Ref(_, bytes, Not) = *reference.kind() else {
        return None;
    };
    let ty::Adt(frame, others) = *params[1].as_type()?.kind() else {
        return None;
    };
    let ty::Adt(answer, result) = *ck.expr_ty(e).kind() else {
        return None;
    };
    if endpoint != ck.expr_ty(receiver)
        || super::join::vector(tcx, dest)? != tcx.types.u8
        || bytes != ty::Ty::new_slice(tcx, tcx.types.u8)
        || frame.did().krate != dec.did().krate
        || path(frame.did()) != "::decoding::frame_decoder::FrameDecoder"
        || !others.is_empty()
        || !tcx.is_diagnostic_item(rustc_span::sym::Result, answer.did())
        || result.type_at(0) != tcx.types.usize
    {
        return None;
    }
    let state = match token.name.as_str() {
        "read_to_end" if owner == read && tcx.item_name(method_id) == token.name => "original",
        "__zstd_read"
            if owner.is_local() && path(owner) == "::__ZstdAppend" && tcx.item_name(method_id) == token.name =>
        {
            "projected"
        }
        _ => return None,
    };
    if [e, receiver, limit, buffer].iter().any(|x| x.span.from_expansion()) || token.span.from_expansion() {
        println!("codec_append_expanded");
        return None;
    }
    println!(
        "codec_append\t{state}\t{}\t{}\t{}\t{}\t{}\t{}\t{:?}\t{}",
        location(tcx, token.span),
        location(tcx, token.span.shrink_to_hi()),
        location(tcx, source.span),
        location(tcx, buffer.span),
        location(tcx, e.span.shrink_to_hi()),
        location(tcx, tcx.def_span(dec.did())),
        tcx.def_path_hash(dec.did()),
        result.type_at(1),
    );
    Some(())
}
