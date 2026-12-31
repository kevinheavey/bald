//! Resolve Linux imports from the selected compiler. Never infer the macro
//! or the representation of a register from a caller's identifier.
use super::{DefKind, ExprKind, Res, TyCtxt, TypeckResults, external_module, hir, location, ty};
use hir::{InlineAsmOperand as Operand, Mutability};
use rustc_ast::InlineAsmOptions as Options;
use rustc_span::sym;

fn asm_macro(tcx: TyCtxt<'_>) -> Option<hir::def_id::DefId> {
    let root = tcx.lang_items().copy_trait()?.krate.as_def_id();
    let arch = external_module(tcx, root, "arch")?;
    tcx.module_children(arch).iter().find_map(|m| match m.res {
        Res::Def(DefKind::Macro(_), d) if m.vis.is_public() && m.ident.name == sym::asm && d.krate == root.krate => {
            Some(d)
        }
        _ => None,
    })
}

pub(super) fn imports(tcx: TyCtxt<'_>) {
    let Some(builtin) = asm_macro(tcx) else { return };
    for id in tcx.hir_free_items() {
        let item = tcx.hir_item(id);
        if let hir::ItemKind::Use(tree) = item.kind
            && tree.resolutions().any(|r| matches!(r.macro_ns, Some(Res::Def(_, d)) if d == builtin))
        {
            println!("linux_import\t{}\t{}", location(tcx, item.span), tcx.visibility(id.owner_id).is_public());
        }
    }
}

fn register(value: hir::InlineAsmRegOrRegClass, expected: &str) -> bool {
    // The target normalizes rax, eax and ax to one register. The source
    // validator also requires the full 64-bit spelling in every operand.
    let name = match expected {
        "rax" | "rdi" | "rsi" | "rdx" | "rcx" => &expected[1..],
        other => other,
    };
    matches!(value, hir::InlineAsmRegOrRegClass::Reg{ reg, .. } if reg.name() == name)
}

fn shape<'tcx>(results: &TypeckResults<'tcx>, asm: &hir::InlineAsm<'tcx>) -> Option<(&'static str, usize)> {
    let base = Options::NOSTACK | Options::PRESERVES_FLAGS;
    let mode = if asm.options == base {
        "rw"
    } else if asm.options == base | Options::READONLY {
        "ro"
    } else if asm.options == Options::NOSTACK | Options::NORETURN {
        "exit"
    } else {
        return None;
    };
    let text = asm.template_strs.iter().map(|(s, _, _)| s.as_str()).collect::<Vec<_>>();
    let args = asm.operands;
    let (number, output, inputs) = if mode == "exit" {
        if text != ["syscall", "ud2"] || args.len() != 2 {
            return None;
        }
        let Operand::In { reg, expr } = args[0].0 else { return None };
        if !register(reg, "rax") {
            return None;
        }
        (expr, None, &args[1..])
    } else {
        if text != ["syscall"] || !(3..=9).contains(&args.len()) {
            return None;
        }
        let Operand::SplitInOut { reg, late: true, in_expr, out_expr: Some(out) } = args[0].0 else { return None };
        if !register(reg, "rax") || !matches!(out.kind, ExprKind::Path(_)) {
            return None;
        }
        let end = args.len() - 2;
        for ((operand, _), wanted) in args[end..].iter().zip(["rcx", "r11"]) {
            let Operand::Out { reg, late: true, expr: None } = operand else { return None };
            if !register(*reg, wanted) {
                return None;
            }
        }
        (in_expr, Some(out), &args[1..end])
    };
    let pointer = results.expr_ty(number);
    if !matches!(pointer.kind(), ty::RawPtr(_, Mutability::Mut))
        || output.is_some_and(|e| results.expr_ty(e) != pointer)
    {
        return None;
    }
    for ((operand, _), wanted) in inputs.iter().zip(["rdi", "rsi", "rdx", "r10", "r8", "r9"]) {
        let Operand::In { reg, expr } = operand else { return None };
        if !register(*reg, wanted) || results.expr_ty(expr) != pointer {
            return None;
        }
    }
    Some((mode, inputs.len()))
}

// Empty assembly with one register tied to itself hides one copyable word
// from the optimizer. A real instruction, different output, explicit
// register or option would have a different contract.
fn barrier<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
    let (kind, x, modifier) = match e.kind {
        ExprKind::InlineAsm(asm) if asm.options.is_empty() => {
            let [(s, _, _)] = asm.template_strs else { return None };
            let [(Operand::InOut { reg: hir::InlineAsmRegOrRegClass::RegClass(reg), late: false, expr }, _)] =
                asm.operands
            else {
                return None;
            };
            if reg.name().as_str() != "reg" {
                return None;
            }
            let modifier = match s.as_str() {
                "/*{0}*/" => 64,
                "/*{0:e}*/" => 32,
                _ => return None,
            };
            ("asm", *expr, Some(modifier))
        }
        ExprKind::Assign(place, value, _) => {
            let ExprKind::Call(callee, [arg]) = value.kind else { return None };
            let ty::FnDef(id, _) = *ck.expr_ty(callee).kind() else { return None };
            if id.krate != tcx.get_diagnostic_item(sym::From)?.krate
                || tcx.def_path(id).to_string_no_crate_verbose() != "::hint::black_box"
                || super::box_slice::binding(ck, place)? != super::box_slice::binding(ck, arg)?
                || ck.expr_ty(place) != ck.expr_ty(arg)
                || !ck.expr_adjustments(arg).is_empty()
            {
                return None;
            }
            ("opaque", place, None)
        }
        _ => return None,
    };
    let local = super::box_slice::binding(ck, x)?;
    let ExprKind::Path(hir::QPath::Resolved(None, path)) = x.kind else { return None };
    let [segment] = path.segments else { return None };
    let ty = ck.expr_ty(x);
    if !matches!(ty.kind(), ty::Int(_) | ty::Uint(_) | ty::RawPtr(..))
        || !ck.expr_adjustments(x).is_empty()
        || e.span.from_expansion()
        || x.span.from_expansion()
        || local.owner != e.hir_id.owner
    {
        return None;
    }
    let env = ty::TypingEnv::post_analysis(tcx, local.owner.def_id);
    let bits = tcx.layout_of(env.as_query_input(ty)).ok()?.size.bits();
    if !matches!(bits, 32 | 64) || modifier.is_some_and(|width| width != bits) {
        return None;
    }
    println!(
        "barrier\t{kind}\t{}\t{}\t{}\t{}\t{bits}\t{ty:?}\t{}\t{:?}",
        location(tcx, e.span),
        location(tcx, e.span.shrink_to_hi()),
        location(tcx, tcx.hir_span(local)),
        segment.ident.name,
        tcx.def_path(e.hir_id.owner.to_def_id()).to_string_no_crate_verbose(),
        tcx.def_path_hash(e.hir_id.owner.to_def_id())
    );
    Some(())
}

pub(super) fn operation<'tcx>(tcx: TyCtxt<'tcx>, results: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) {
    barrier(tcx, results, e);
    if let ExprKind::InlineAsm(asm) = e.kind {
        let pos = location(tcx, e.span);
        let (mode, n) = shape(results, asm).unwrap_or(("unsupported", 0));
        println!("linux_asm\t{pos}\t{mode}\t{n}");
    }
}
