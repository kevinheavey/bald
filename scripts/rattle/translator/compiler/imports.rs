//! Identify the actual C declarations after expansion and cfg selection.
//! An archive's symbol table alone says nothing about the declared ABI.
use super::*;

fn integer(ty: ty::Ty<'_>) -> bool {
    matches!(ty.kind(), ty::Uint(n) if *n != ty::UintTy::U128)
        || matches!(ty.kind(), ty::Int(n) if *n != ty::IntTy::I128)
}

// Print a small JSON tree over a closed vocabulary. Only checked ASCII
// identifiers come from source. The standalone rustc observer has no serde.
fn name(value: impl ToString) -> Option<String> {
    let value = value.to_string();
    value.bytes().all(|v| v == b'_' || v.is_ascii_alphanumeric()).then_some(value)
}

fn abi<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>, depth: u8) -> Option<String> {
    if depth > 8 {
        return None;
    }
    let env = ty::TypingEnv::fully_monomorphized();
    let layout = tcx.layout_of(env.as_query_input(t)).ok()?;
    let bytes = layout.size.bytes();
    if t.is_bool() && bytes == 1 {
        return Some("\"bool\"".to_owned());
    }
    if integer(t) {
        let sign = if matches!(t.kind(), ty::Uint(_)) { 'u' } else { 'i' };
        return Some(format!("\"{sign}{}\"", bytes * 8));
    }
    if let ty::RawPtr(pointee, mutability) = *t.kind() {
        if bytes != 8 || pointee.is_unit() || matches!(pointee.kind(), ty::FnPtr(..)) {
            return None;
        }
        let kind = if mutability.is_mut() { "mut" } else { "const" };
        let target = if let ty::Adt(def, _) = pointee.kind()
            && tcx.lang_items().c_void() == Some(def.did())
        {
            "\"void\"".into()
        } else if let ty::Adt(def, args) = pointee.kind()
            && def.is_enum()
            && def.variants().is_empty()
            && args.is_empty()
            && tcx.layout_of(env.as_query_input(pointee)).ok()?.size.bytes() == 0
        {
            format!("[\"handle\",\"{}\"]", name(tcx.item_name(def.did()))?)
        } else if let ty::Adt(def, args) = pointee.kind()
            && def.is_struct()
            && def.repr().c()
            && args.is_empty()
            && tcx.layout_of(env.as_query_input(pointee)).ok()?.size.bytes() == 0
        {
            format!("[\"opaque\",\"{}\"]", name(tcx.item_name(def.did()))?)
        } else {
            abi(tcx, pointee, depth + 1)?
        };
        return Some(format!("[\"{kind}\",{target}]"));
    }
    if let ty::FnPtr(..) = t.kind()
        && bytes == 8
    {
        return function(tcx, t.fn_sig(tcx).skip_binder(), depth + 1);
    }
    let ty::Adt(def, args) = *t.kind() else { return None };
    if Some(def.did()) == tcx.lang_items().option_type()
        && bytes == 8
        && matches!(args.type_at(0).kind(), ty::FnPtr(..))
    {
        return abi(tcx, args.type_at(0), depth + 1);
    }
    if !args.is_empty() || def.repr().align.is_some() || def.repr().packed() || t.needs_drop(tcx, env) {
        return None;
    }
    if def.is_enum()
        && bytes == 4
        && def.repr().int == Some(rustc_abi::IntegerType::Fixed(rustc_abi::Integer::I32, false))
    {
        let mut cases = vec![];
        for (idx, value) in def.discriminants(tcx) {
            let variant = def.variant(idx);
            if !variant.fields.is_empty() {
                return None;
            }
            cases.push(format!("[\"{}\",{}]", name(variant.name)?, value.val));
        }
        return Some(format!("[\"enum\",\"u32\",[{}]]", cases.join(",")));
    }
    if !def.is_struct() || !def.repr().c() || bytes == 0 {
        return None;
    }
    let mut fields = vec![];
    for (index, field) in def.non_enum_variant().fields.iter().enumerate() {
        let part = abi(tcx, field.ty(tcx, args).skip_norm_wip(), depth + 1)?;
        fields.push(format!("[\"{}\",{},{part}]", name(field.name)?, layout.fields.offset(index).bytes()));
    }
    Some(format!("[\"record\",{bytes},{},[{}]]", layout.align.abi.bytes(), fields.join(",")))
}

fn function<'tcx>(tcx: TyCtxt<'tcx>, sig: ty::FnSig<'tcx>, depth: u8) -> Option<String> {
    if sig.c_variadic() || sig.abi() != (rustc_abi::ExternAbi::C { unwind: false }) {
        return None;
    }
    let inputs = sig.inputs().iter().map(|&arg| abi(tcx, arg, depth)).collect::<Option<Vec<_>>>()?;
    let ret = if sig.output().is_unit() { "\"void\"".into() } else { abi(tcx, sig.output(), depth)? };
    Some(format!("[\"fn\",[{}],{ret}]", inputs.join(",")))
}

// A C enum can be exposed as an alias and named integer constants. A
// plain i32 gives us no such evidence. Keep the resolved type identity
// and evaluated discriminants for the C type checker.
fn local_alias(t: &hir::Ty<'_>) -> Option<LocalDefId> {
    let hir::TyKind::Path(hir::QPath::Resolved(None, path)) = t.kind else { return None };
    let Res::Def(DefKind::TyAlias, id) = path.res else { return None };
    id.as_local()
}

fn integer_aliases(tcx: TyCtxt<'_>, id: LocalDefId, shapes: &mut String) -> Option<()> {
    let sig = tcx.fn_sig(id).instantiate_identity().skip_binder();
    if sig.safety().is_safe() {
        return Some(());
    }
    let decl = tcx.hir_node_by_def_id(id).fn_decl()?;
    let mut params = vec![];
    for (index, t) in decl.inputs.iter().enumerate() {
        if sig.inputs()[index] != tcx.types.i32 {
            continue;
        }
        let Some(alias) = local_alias(t) else { continue };
        if tcx.generics_of(alias).count() != 0 {
            continue;
        }
        let mut cases = vec![];
        for item in tcx.hir_free_items() {
            let hir::ItemKind::Const(ident, _, ty, _) = tcx.hir_item(item).kind else { continue };
            if local_alias(ty) != Some(alias) {
                continue;
            }
            let value = tcx.const_eval_poly(item.owner_id.def_id.to_def_id()).ok()?.try_to_bits_for_ty(
                tcx,
                ty::TypingEnv::fully_monomorphized(),
                tcx.types.i32,
            )?;
            cases.push(format!(
                "[\"{}\",{}]",
                name(ident.name)?,
                i32::from_ne_bytes(u32::try_from(value).ok()?.to_ne_bytes())
            ));
        }
        if !cases.is_empty() {
            cases.sort();
            params.push(format!("[{index},\"{}\",[{}]]", name(tcx.item_name(alias.to_def_id()))?, cases.join(",")));
        }
    }
    if !params.is_empty() {
        if shapes.pop() != Some(']') {
            return None;
        }
        shapes.push_str(&format!(",[{}]]", params.join(",")));
    }
    Some(())
}

fn declaration(tcx: TyCtxt<'_>, id: LocalDefId) -> Option<String> {
    if tcx.def_kind(id) != DefKind::Fn {
        return None;
    }
    let attrs = tcx.codegen_fn_attrs(id);
    let signature = tcx.fn_sig(id).instantiate_identity().skip_binder();
    let result = signature.output();
    if attrs.symbol_name.is_some() || attrs.link_ordinal.is_some() || attrs.import_linkage.is_some() {
        return None;
    }
    let mut evidence = function(tcx, signature, 0)?;
    integer_aliases(tcx, id, &mut evidence)?;
    let name = tcx.item_name(id.to_def_id());
    let args = signature
        .inputs()
        .iter()
        .map(|ty| ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!(ty.to_string())))
        .collect::<Vec<_>>()
        .join(",");
    let result = ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!(result.to_string()));
    let safety = if signature.safety().is_safe() { "safe" } else { "unsafe" };
    Some(format!("{name}\t{safety}\t({args})->{result}\t{evidence}"))
}

struct Access {
    id: hir::def_id::DefId,
    found: bool,
}
impl<'tcx> Visitor<'tcx> for Access {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        if let ExprKind::Path(hir::QPath::Resolved(_, p)) = e.kind
            && matches!(p.res,Res::Def(_,id) if id==self.id)
        {
            self.found = true;
        }
        intravisit::walk_expr(self, e);
    }
}

// Keep the initialized pointer itself alive across --gc-sections. Require
// both the source expression and rustc's evaluated allocation to point to
// the very same local foreign declaration.
fn pointer(tcx: TyCtxt<'_>, owner: LocalDefId) -> Option<String> {
    use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags as Flags;
    let id = owner.to_def_id();
    let attr = tcx.codegen_fn_attrs(id);
    let used = attr.flags == Flags::USED_LINKER;
    if (!used && !attr.flags.is_empty())
        || attr.contains_extern_indicator()
        || attr.linkage.is_some()
        || attr.link_section.is_some()
        || attr.symbol_name.is_some()
        || tcx.visibility(id).is_public()
        || !matches!(tcx.def_kind(id), DefKind::Static { mutability: hir::Mutability::Not, nested: false, .. })
    {
        return None;
    }
    let span = tcx.def_ident_span(id)?;
    let expr = tcx.hir_body_owned_by(owner).value;
    let ExprKind::Path(ref path) = expr.kind else { return None };
    if span.from_expansion() || expr.span.from_expansion() {
        return None;
    }
    let ck = tcx.typeck(owner);
    let Res::Def(DefKind::Fn, f) = ck.qpath_res(path, expr.hir_id) else { return None };
    let target = f.as_local()?;
    let t = tcx.type_of(id).instantiate_identity().skip_norm_wip();
    if !matches!(t.kind(), ty::FnPtr(..))
        || !tcx.is_foreign_item(f)
        || ck.expr_ty_adjusted(expr) != t
        || tcx.fn_sig(f).instantiate_identity().skip_binder().safety().is_safe()
        || abi(tcx, t, 0)? != function(tcx, tcx.fn_sig(f).instantiate_identity().skip_binder(), 0)?
    {
        return None;
    }
    declaration(tcx, target)?;
    check_pointer(tcx, id, f)?;
    Some(format!(
        "{}\t{}\t{}\t{}\t{used}",
        tcx.def_path_str(id),
        tcx.def_path_str(f),
        tcx.item_name(f),
        location(tcx, span)
    ))
}

// Neither an archive pointer nor a constructor slot may be observed as
// data. Verify the final allocation and function identity in both cases.
pub(super) fn check_pointer(tcx: TyCtxt<'_>, id: hir::def_id::DefId, f: hir::def_id::DefId) -> Option<()> {
    use rustc_middle::mir::interpret::{GlobalAlloc, Scalar};
    let mut uses = Access { id, found: false };
    for body in tcx.hir_body_owners() {
        uses.visit_expr(tcx.hir_body_owned_by(body).value);
    }
    if uses.found {
        return None;
    }
    let value = tcx.eval_static_initializer(id).ok()?.inner();
    if value.size().bytes() != 8 || value.align.bytes() != 8 {
        return None;
    }
    let Scalar::Ptr(pointer, _) = value.read_scalar(&tcx, (0usize..8).into(), true).ok()? else { return None };
    let (provenance, offset) = pointer.into_raw_parts();
    let GlobalAlloc::Function { instance } = tcx.global_alloc(provenance.alloc_id()) else { return None };
    if offset.bytes() != 0 || instance.def_id() != f || !instance.args.is_empty() {
        return None;
    }
    Some(())
}

pub(super) struct Inspect;
impl Callbacks for Inspect {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        if !tcx.native_libraries(hir::def_id::LOCAL_CRATE).is_empty() {
            println!("unsupported\tadditional link attribute");
        }
        for item in tcx.hir_crate_items(()).foreign_items() {
            let id = item.owner_id.def_id;
            let path = tcx.def_path_str(id);
            match declaration(tcx, id) {
                Some(decl) => println!(
                    "import\t{path}\t{decl}\t{}",
                    tcx.def_ident_span(id).map(|span| location(tcx, span)).unwrap_or_else(|| "expanded".into())
                ),
                None => println!("unsupported\t{path}"),
            }
        }
        use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags as Flags;
        for owner in tcx.hir_body_owners().filter(|&owner| matches!(tcx.def_kind(owner), DefKind::Static { .. })) {
            if let Some(row) = pointer(tcx, owner) {
                println!("pointer\t{row}");
            } else if tcx.codegen_fn_attrs(owner).flags.intersects(Flags::USED_LINKER | Flags::USED_COMPILER) {
                println!("unsupported\tused static {}", tcx.def_path_str(owner));
            }
        }
        Compilation::Stop
    }
}
