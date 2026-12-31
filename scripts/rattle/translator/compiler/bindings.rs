//! Resolve external C declarations through the consumer. An ordinary Rust
//! function with a familiar spelling must never become an import. Nor may
//! the target silently drop arguments, variadic inputs or symbol aliases.
use super::binding_callees::Callees;
use super::binding_records::{checked as record, conversion};
use super::{
    Callbacks, Compilation, Compiler, DefKind, ExprKind, Res, TyCtxt, TypeckResults, Visitor, hir, intravisit, ty,
};
use hir::def_id::{CrateNum, DefId};
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use std::collections::{BTreeSet, HashSet};

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Mode {
    Demand,
    // Replays only run after the original caller was checked against
    // the unmodified API. They may include lowered packed storage.
    Replay,
    Sites,
    Model,
}
pub(super) struct Inspect(pub String, pub Mode, pub Option<std::path::PathBuf>);

// Replacing a supplier with its declarations is inappropriate if that
// action also discards an independent link input or a global hook.
pub(super) struct Supplier;
impl Callbacks for Supplier {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        use hir::def_id::LOCAL_CRATE;
        if !tcx.hir_crate_items(()).foreign_items().any(|f| tcx.def_kind(f.owner_id) == DefKind::Fn) {
            println!("no-foreign-functions\t{}", tcx.crate_name(LOCAL_CRATE));
            return Compilation::Stop;
        }
        if tcx.has_global_allocator(LOCAL_CRATE) || !tcx.native_libraries(LOCAL_CRATE).is_empty() {
            println!("unsupported\textra link inputs");
        }
        for item in tcx.hir_free_items() {
            let id = item.owner_id.def_id;
            if let Some(definition) = super::binding_inline::supply(tcx, id)
                .or_else(|| super::binding_arrays::supply(tcx, id))
                .or_else(|| super::binding_direct::supply(tcx, id))
            {
                println!("{definition}");
            }
            if matches!(tcx.hir_item(item).kind, hir::ItemKind::GlobalAsm { .. })
                || matches!(tcx.def_kind(id), DefKind::Static { .. })
                || tcx.def_kind(id) == DefKind::Fn
                    && (tcx.codegen_fn_attrs(id).contains_extern_indicator()
                        || tcx.codegen_fn_attrs(id).link_section.is_some())
            {
                println!("unsupported\tlinkage at {}", tcx.def_path_str(id));
            }
        }
        println!("supplier\t{}", tcx.crate_name(LOCAL_CRATE));
        Compilation::Stop
    }
}

pub(super) fn integer(t: ty::Ty<'_>) -> bool {
    matches!(t.kind(), ty::Uint(n) if *n != ty::UintTy::U128) || matches!(t.kind(), ty::Int(n) if *n != ty::IntTy::I128)
}

// Keep the mutability of every indirection. A thin outer pointer
// alone says nothing about the type or width of the slot it addresses.
pub(super) fn pointers(mut t: ty::Ty<'_>) -> (String, ty::Ty<'_>) {
    let mut prefix = String::new();
    while let ty::RawPtr(inner, mutability) = *t.kind() {
        prefix.push_str(if mutability.is_mut() { "*mut " } else { "*const " });
        t = inner;
    }
    (prefix, t)
}

pub(super) fn scalar<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Option<String> {
    let (prefix, base) = pointers(t);
    if integer(base) {
        return Some(format!("{prefix}{base}"));
    }
    // c_void is a language item. Only accept it behind a pointer.
    if !prefix.is_empty()
        && let ty::Adt(def, _) = base.kind()
        && tcx.lang_items().c_void() == Some(def.did())
    {
        return Some(format!("{prefix}::core::ffi::c_void"));
    }
    None
}

// Retain safety, nullability and the complete function pointer type.
// No Rust ABI, unwinding, variadic callback or opaque receiver is
// interchangeable with this closed subset of C functions.
pub(super) fn callback<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Option<String> {
    callback_inputs(tcx, t, |arg| scalar(tcx, arg))
}

// A callback parameter of a C function can take a pointer to a record
// when the complete pointed-to type is part of that same declaration
// inventory. Do not recurse into callbacks or infer records by spelling.
fn callback_inputs<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    mut input: impl FnMut(ty::Ty<'tcx>) -> Option<String>,
) -> Option<String> {
    let (pointer, nullable) = match *t.kind() {
        ty::FnPtr(..) => (t, false),
        ty::Adt(def, args)
            if Some(def.did()) == tcx.lang_items().option_type() && matches!(args.type_at(0).kind(), ty::FnPtr(..)) =>
        {
            (args.type_at(0), true)
        }
        _ => return None,
    };
    let sig = pointer.fn_sig(tcx).no_bound_vars()?;
    if sig.abi() != (rustc_abi::ExternAbi::C { unwind: false }) || sig.c_variadic() {
        return None;
    }
    let inputs = sig.inputs().iter().map(|&arg| input(arg)).collect::<Option<Vec<_>>>()?;
    let ret = if sig.output().is_unit() { "()".into() } else { scalar(tcx, sig.output())? };
    let env = ty::TypingEnv::fully_monomorphized();
    let abi = tcx.layout_of(env.as_query_input(tcx.types.usize)).ok()?;
    for item in [pointer, t] {
        let layout = tcx.layout_of(env.as_query_input(item)).ok()?;
        if layout.size != abi.size || layout.align.abi != abi.align.abi {
            return None;
        }
    }
    let safety = if sig.safety().is_safe() { "" } else { "unsafe " };
    let word = format!("{safety}extern \"C\" fn({}) -> {ret}", inputs.join(","));
    Some(if nullable { format!("::core::option::Option<{word}>") } else { word })
}

// Preserve the defining module path in qualified MIR, even for a
// declaration that a library re-exports at the root.
pub(super) fn modules(tcx: TyCtxt<'_>, mut id: DefId) -> Option<String> {
    let mut path = vec![];
    while !id.is_crate_root() {
        id = tcx.parent(id);
        if id.is_crate_root() {
            break;
        }
        match tcx.def_kind(id) {
            DefKind::Mod => path.push(tcx.item_name(id).to_string()),
            DefKind::ForeignMod => {}
            _ => return None,
        }
    }
    path.reverse();
    Some(path.join("::"))
}

// An imported function's address can differ from the C symbol's
// address. Require calls, including uses of private pointer constants.
fn call<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<&'tcx [hir::Expr<'tcx>]> {
    let hir::Node::Expr(parent) = tcx.parent_hir_node(e.hir_id) else { return None };
    let ExprKind::Call(callee, inputs) = parent.kind else { return None };
    if !matches!(e.kind, ExprKind::Path(_)) || callee.hir_id != e.hir_id || !ck.expr_adjustments(e).is_empty() {
        return None;
    }
    Some(inputs)
}

// Keep the actual core type. In particular &AtomicI32 is not a shared
// borrow of an ordinary i32, even though it occupies the same register.
fn atomic<'tcx>(tcx: TyCtxt<'tcx>, word: ty::Ty<'tcx>) -> Option<String> {
    let ty::Adt(def, params) = word.kind() else { return None };
    let core = tcx.get_diagnostic_item(rustc_span::sym::From)?.krate;
    if def.did().krate != core || params.len() != 1 || !integer(params.type_at(0)) {
        return None;
    }
    let sync = super::external_module(tcx, core.as_def_id(), "sync")?;
    let module = super::external_module(tcx, sync, "atomic")?;
    let name = tcx.module_children(module).iter().find_map(|entry| {
        let Res::Def(DefKind::TyAlias, id) = entry.res else { return None };
        (entry.vis.is_public()
            && tcx.generics_of(id).count() == 0
            && tcx.type_of(id).instantiate_identity().skip_norm_wip() == word)
            .then_some(entry.ident.name)
    })?;
    let env = ty::TypingEnv::fully_monomorphized();
    let layout = tcx.layout_of(env.as_query_input(word)).ok()?;
    let value = tcx.layout_of(env.as_query_input(params.type_at(0))).ok()?;
    (layout.size == value.size
        && layout.align.abi == value.align.abi
        && layout.fields.count() == 1
        && layout.fields.offset(0).bytes() == 0)
        .then(|| format!("&::core::sync::atomic::{name}"))
}

impl<'tcx> Uses<'tcx, '_> {
    fn record_name(&mut self, t: ty::Ty<'tcx>) -> Option<String> {
        let ty::Adt(adt, args) = t.kind() else { return None };
        let id = adt.did();
        if !args.is_empty() || id.krate != self.supplier || !self.names.contains(&id) {
            return None;
        }
        let item = record(self.tcx, id, self.names, self.result, self.mode != Mode::Demand)?;
        self.result.insert(item);
        Some(format!("crate::{}", self.tcx.item_name(id)))
    }

    fn plain(&mut self, t: ty::Ty<'tcx>) -> Option<String> {
        if let Some(ty) = scalar(self.tcx, t) {
            return Some(ty);
        }
        // By-value records have a different ABI obligation. Check the
        // entire record even for an inferred output pointer.
        let (prefix, base) = pointers(t);
        if prefix.is_empty() {
            return None;
        }
        Some(format!("{prefix}{}", self.record_name(base)?))
    }

    fn argument(&mut self, t: ty::Ty<'tcx>, promoted: bool) -> Option<String> {
        if let Some(ty) = self.plain(t) {
            return Some(ty);
        }
        if !promoted && let Some(name) = callback_inputs(self.tcx, t, |arg| self.plain(arg)) {
            return Some(name);
        }
        // A variadic tail imposes no reference lifetime constraints.
        // Only our checked, fixed-signature model may introduce one.
        if !promoted && self.mode != Mode::Model {
            return None;
        }
        let ty::Ref(_, word, m) = *t.kind() else { return None };
        if !m.is_mut()
            && let Some(name) = atomic(self.tcx, word)
        {
            return Some(name);
        }
        let name = if matches!(word.kind(), ty::Adt(..)) {
            let name = self.record_name(word)?;
            // A marker behind a raw pointer describes no argument storage.
            let env = ty::TypingEnv::fully_monomorphized();
            if self.tcx.layout_of(env.as_query_input(word)).ok()?.size.bytes() == 0 {
                return None;
            }
            name
        } else {
            super::binding_records::referenced_integer(self.tcx, word)?
        };
        let prefix = if m.is_mut() { "&mut " } else { "&" };
        Some(format!("{prefix}{name}"))
    }

    fn borrow(&self, arg: &'tcx hir::Expr<'tcx>, ty: ty::Ty<'tcx>, name: &str) -> Option<()> {
        let ty::Ref(_, word, access) = *ty.kind() else { return None };
        let value = match arg.kind {
            ExprKind::AddrOf(hir::BorrowKind::Ref, m, base) if m == access && self.ck.expr_ty(base) == word => base,
            ExprKind::Path(_) => arg,
            _ => return None,
        };
        let ExprKind::Path(ref path) = value.kind else { return None };
        if arg.span.from_expansion()
            || value.span.from_expansion()
            || !self.ck.expr_adjustments(arg).is_empty()
            || !self.ck.expr_adjustments(value).is_empty()
        {
            return None;
        }
        let class = match self.ck.qpath_res(path, value.hir_id) {
            Res::Def(
                DefKind::Static { safety: hir::Safety::Safe, mutability: hir::Mutability::Not, nested: false },
                id,
            ) if id.is_local()
                && value.hir_id != arg.hir_id
                && !access.is_mut()
                && atomic(self.tcx, word).is_some() =>
            {
                "atomic_borrow"
            }
            // A shared integer constant can name a promoted allocation.
            // Keep the actual argument and its promotion in both trials.
            // Never substitute the numeric value for the pointer.
            Res::Def(DefKind::Const, id)
                if id.is_local()
                    && value.hir_id != arg.hir_id
                    && !access.is_mut()
                    && integer(word)
                    && !self.tcx.def_span(id).from_expansion()
                    && self.tcx.generics_of(id).count() == 0
                    && self.tcx.type_of(id).instantiate_identity().skip_norm_wip() == word =>
            {
                let env = ty::TypingEnv::fully_monomorphized();
                let bits = self.tcx.const_eval_poly(id).ok()?.try_to_bits_for_ty(self.tcx, env, word)?;
                if self.mode == Mode::Sites {
                    let lo = super::location(self.tcx, arg.span);
                    let hi = super::location(self.tcx, arg.span.shrink_to_hi());
                    println!("constant_borrow\t{lo}\t{hi}\t{bits}\t{name}");
                }
                return Some(());
            }
            // No temporary, closure capture, field projection, or
            // user-defined dereference can be introduced by this control.
            Res::Local(binding)
                if self.tcx.hir_enclosing_body_owner(binding) == self.tcx.hir_enclosing_body_owner(arg.hir_id)
                    && atomic(self.tcx, word).is_none() =>
            {
                "local_borrow"
            }
            _ => return None,
        };
        if self.mode == Mode::Sites {
            let lo = super::location(self.tcx, arg.span);
            let hi = super::location(self.tcx, arg.span.shrink_to_hi());
            println!("{class}\t{lo}\t{hi}\t{name}");
        }
        Some(())
    }
}

// Rattle's SysV adapter supports a distinct import for each promoted
// argument list. Inspect the types the real C call receives.
fn variadic<'tcx>(
    uses: &mut Uses<'tcx, '_>,
    inputs: &'tcx [hir::Expr<'tcx>],
    fixed: &[ty::Ty<'tcx>],
) -> Option<String> {
    if fixed.is_empty()
        || inputs.len() < fixed.len()
        || fixed.iter().zip(inputs).any(|(&ty, arg)| uses.ck.expr_ty_adjusted(arg) != ty)
    {
        return None;
    }
    let mut tail = Vec::new();
    for arg in &inputs[fixed.len()..] {
        let ty = uses.ck.expr_ty_adjusted(arg);
        let name = if let Some(name) = uses.argument(ty, true) {
            if matches!(ty.kind(), ty::Ref(..)) {
                uses.borrow(arg, ty, &name)?;
            }
            if uses.mode == Mode::Sites
                && !arg.span.from_expansion()
                && let Some(word) = super::binding_words::observed(uses.tcx, uses.ck, uses.supplier, arg)
            {
                let lo = super::location(uses.tcx, arg.span);
                let hi = super::location(uses.tcx, arg.span.shrink_to_hi());
                println!("exposed\t{lo}\t{hi}\t{}\t{}\t{name}", word.op, word.origin);
            }
            name
        } else {
            let word = super::binding_words::operand(uses.tcx, uses.ck, uses.supplier, arg)?;
            let name = uses.plain(word.exposed)?;
            let lo = super::location(uses.tcx, arg.span);
            let hi = super::location(uses.tcx, arg.span.shrink_to_hi());
            if !matches!(uses.mode, Mode::Demand | Mode::Sites) {
                return None;
            }
            println!("expose\t{lo}\t{hi}\t{}\t{}\t{name}", word.op, word.origin);
            name
        };
        if !matches!(ty.kind(), ty::RawPtr(..) | ty::Ref(..))
            && !matches!(name.as_str(), "i32" | "u32" | "i64" | "u64" | "isize" | "usize")
        {
            return None;
        }
        tail.push(name);
    }
    Some(tail.join(","))
}

// Preserve symbol identity, attributes and ABI for imports reached
// through a Rust wrapper as well as those called by the consumer.
pub(super) fn checked_foreign(tcx: TyCtxt<'_>, id: DefId, mode: Mode) -> Option<bool> {
    if tcx.def_kind(id) != DefKind::Fn || !tcx.is_foreign_item(id) {
        return None;
    }
    if tcx.generics_of(id).count() != 0 {
        return None;
    }
    let attrs = tcx.codegen_fn_attrs(id);
    let sig = tcx.fn_sig(id).instantiate_identity().skip_binder();
    let alias = attrs.symbol_name.is_some();
    let flags = if alias {
        CodegenFnAttrFlags::FOREIGN_ITEM
    } else {
        CodegenFnAttrFlags::NO_MANGLE | CodegenFnAttrFlags::FOREIGN_ITEM
    };
    if attrs.link_ordinal.is_some()
        || attrs.import_linkage.is_some()
        || attrs.linkage.is_some()
        || attrs.flags != flags
        || !attrs.target_features.is_empty()
        || !attrs.foreign_item_symbol_aliases.is_empty()
        || sig.safety().is_safe()
        || sig.abi() != (rustc_abi::ExternAbi::C { unwind: false })
    {
        return None;
    }
    let symbol = tcx.symbol_name(ty::Instance::mono(tcx, id));
    let name = tcx.item_name(id);
    // Only the generated fixed-signature model may rename a symbol.
    // The Rust projection re-exports its original variadic declaration.
    if alias
        && (mode != Mode::Model
            || sig.c_variadic()
            || attrs.symbol_name?.as_str() != symbol.name
            || name.as_str() == symbol.name)
        || !alias && symbol.name != name.as_str()
    {
        return None;
    }
    Some(alias)
}

fn function<'tcx>(uses: &mut Uses<'tcx, '_>, id: DefId, e: &'tcx hir::Expr<'tcx>) -> Option<String> {
    let tcx = uses.tcx;
    let mode = uses.mode;
    if !tcx.is_foreign_item(id) {
        call(tcx, uses.ck, e)?;
        return super::binding_inline::demand(tcx, id)
            .or_else(|| super::binding_arrays::demand(tcx, id, uses.names, uses.result))
            .or_else(|| super::binding_direct::demand(tcx, id, uses.names, uses.result));
    }
    let alias = checked_foreign(tcx, id, mode)?;
    let sig = tcx.fn_sig(id).instantiate_identity().skip_binder();
    let symbol = tcx.symbol_name(ty::Instance::mono(tcx, id));
    let name = tcx.item_name(id);
    let args = sig.inputs().iter().map(|&t| uses.argument(t, false)).collect::<Option<Vec<_>>>()?;
    let out = if sig.output().is_unit() {
        "()".to_owned()
    } else if sig.output().is_never() && !sig.c_variadic() && call(tcx, uses.ck, e).is_some() {
        // Preserve divergence. Do not replace it with a void import and
        // an unreachable instruction or a second exit call.
        "!".to_owned()
    } else {
        uses.plain(sig.output())?
    };
    let path = modules(tcx, id)?;
    let inputs = call(tcx, uses.ck, e);
    if inputs.is_none() {
        if sig.c_variadic() || alias {
            return None;
        }
        uses.callees.initializer(tcx, uses.ck, id, e)?;
    }
    let params = args.join(",");
    if sig.c_variadic() {
        let tail = variadic(uses, inputs?, sig.inputs())?;
        if mode == Mode::Sites {
            let lo = super::location(tcx, e.span);
            let hi = super::location(tcx, e.span.shrink_to_hi());
            println!("site\t{lo}\t{hi}\t{name}\t{tail}");
        }
        Some(format!("variadic\t{path}\t{}\t{params}\t{tail}\t{out}", symbol.name))
    } else if alias {
        Some(format!("linked\t{path}\t{name}\t{params}\t{out}\t{}", symbol.name))
    } else {
        Some(format!("function\t{path}\t{}\t{params}\t{out}", symbol.name))
    }
}

pub(super) fn constant(tcx: TyCtxt<'_>, id: DefId) -> Option<String> {
    if tcx.generics_of(id).count() != 0 {
        return None;
    }
    let t = tcx.type_of(id).instantiate_identity().skip_norm_wip();
    let scope = ty::TypingEnv::fully_monomorphized();
    let value = tcx.const_eval_poly(id).ok()?;
    let bits = value.try_to_bits_for_ty(tcx, scope, t)?;
    let size = tcx.layout_of(scope.as_query_input(t)).ok()?.size;
    if matches!(t.kind(), ty::RawPtr(..)) {
        // Never serialize the address of an allocation or discard
        // provenance. Only null and the all-ones word are sentinels.
        use rustc_middle::mir::{ConstValue, interpret::Scalar};
        if !matches!(value, ConstValue::Scalar(Scalar::Int(_)))
            || size.bytes() != 8
            || bits != 0 && bits != u64::MAX as u128
        {
            return None;
        }
        return Some(format!("sentinel\t{}\t{}\t{}\t{bits}", modules(tcx, id)?, tcx.item_name(id), scalar(tcx, t)?));
    }
    if !integer(t) {
        return None;
    }
    let literal = if t.is_signed() { size.sign_extend(bits).to_string() } else { bits.to_string() };
    Some(format!("constant\t{}\t{}\t{t}\t{literal}", modules(tcx, id)?, tcx.item_name(id)))
}

pub(super) fn alias(tcx: TyCtxt<'_>, supplier: CrateNum, id: DefId) -> Option<String> {
    if tcx.generics_of(id).count() != 0 {
        return None;
    }
    let name = tcx.item_name(id);
    let t = tcx.type_of(id).instantiate_identity().skip_norm_wip();
    if id.krate == supplier {
        return Some(format!("alias\t{}\t{name}\t{}", modules(tcx, id)?, scalar(tcx, t)?));
    }
    // A re-export of the actual core::ffi item must keep its identity,
    // especially for the nominal c_void type.
    let void = tcx.lang_items().c_void()?;
    if id.krate != void.krate || (id != void && !integer(t)) {
        return None;
    }
    let ffi = super::external_module(tcx, void.krate.as_def_id(), "ffi")?;
    tcx.module_children(ffi)
        .iter()
        .any(|m| m.vis.is_public() && m.ident.name == name && m.res.opt_def_id() == Some(id))
        .then(|| format!("core-alias\t\t{name}\t{}", if id == void { "void".to_owned() } else { t.to_string() }))
}

struct Data<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    supplier: CrateNum,
    mode: Mode,
    supplier_prefix: bool,
    names: &'a HashSet<DefId>,
    result: &'a mut BTreeSet<String>,
}

impl<'tcx> Visitor<'tcx> for Data<'_, 'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::All;
    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }
    fn visit_use(&mut self, tree: &'tcx hir::UseTree<'tcx>, id: hir::HirId, _: hir::def_id::LocalDefId) {
        // In a nested import, the leaf's own path can resolve entirely
        // to core::ffi. Carry only an actual supplier module prefix
        // into its subtree, never a matching spelling in a sibling.
        let before = self.supplier_prefix;
        // The intermediate UsePath has Res::Err in all namespaces on
        // this compiler. Its final *segment* has the module DefId.
        if matches!(tree.kind, hir::UseKind::Nested { .. })
            && let Some(Res::Def(DefKind::Mod, module)) = tree.prefix.segments.last().map(|seg| seg.res)
        {
            self.supplier_prefix = module.krate == self.supplier;
        }
        intravisit::walk_use(self, tree, id);
        self.supplier_prefix = before;
    }
    fn visit_path(&mut self, path: &hir::Path<'tcx>, _id: hir::HirId) {
        if let Res::Def(kind @ (DefKind::Struct | DefKind::Enum | DefKind::TyAlias), id) = path.res
            && (id.krate == self.supplier
                || self.supplier_prefix
                || path.segments.iter().any(|s| s.res.opt_def_id().is_some_and(|part| part.krate == self.supplier)))
        {
            let item = if !self.names.contains(&id) {
                None
            } else if kind == DefKind::Struct && id.krate == self.supplier {
                record(self.tcx, id, self.names, self.result, self.mode != Mode::Demand)
            } else {
                alias(self.tcx, self.supplier, id)
            };
            self.result.insert(item.unwrap_or_else(|| format!("unsupported\t{}", self.tcx.def_path_str(id))));
        }
        intravisit::walk_path(self, path);
    }
}

struct Uses<'tcx, 'a> {
    tcx: TyCtxt<'tcx>,
    mode: Mode,
    ck: &'tcx TypeckResults<'tcx>,
    callees: &'a mut Callees,
    supplier: CrateNum,
    names: &'a HashSet<DefId>,
    result: &'a mut BTreeSet<String>,
}
impl<'tcx> Visitor<'tcx> for Uses<'tcx, '_> {
    // An errno or flag may be used only in a match arm or a range.
    // Such paths are never visited as ordinary expressions.
    fn visit_pat_expr(&mut self, e: &'tcx hir::PatExpr<'tcx>) {
        if let hir::PatExprKind::Path(path) = &e.kind
            && let Res::Def(DefKind::Const, id) = self.ck.qpath_res(path, e.hir_id)
            && id.is_local()
        {
            self.callees.reference(id, false);
        }
        if let hir::PatExprKind::Path(path) = &e.kind
            && let Res::Def(kind, id) = self.ck.qpath_res(path, e.hir_id)
            && id.krate == self.supplier
        {
            let item = match kind {
                DefKind::Const if self.names.contains(&id) => constant(self.tcx, id),
                _ => None,
            };
            self.result.insert(item.unwrap_or_else(|| format!("unsupported\t{}", self.tcx.def_path_str(id))));
        }
        intravisit::walk_pat_expr(self, e);
    }

    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        let id = match &e.kind {
            ExprKind::Path(path) => self.ck.qpath_res(path, e.hir_id).opt_def_id(),
            _ => self.ck.type_dependent_def_id(e.hir_id),
        };
        if let Some(id) = id
            && id.is_local()
            && self.tcx.def_kind(id) == DefKind::Const
        {
            self.callees.reference(id, call(self.tcx, self.ck, e).is_some());
        }
        if let Some(id) = id
            && id.krate == self.supplier
        {
            let tcx = self.tcx;
            let item = match tcx.def_kind(id) {
                DefKind::Fn if self.names.contains(&id) => function(self, id, e),
                DefKind::AssocFn => {
                    let conversion =
                        if self.mode == Mode::Demand { None } else { conversion(tcx, id, self.names, self.result) };
                    conversion.or_else(|| super::binding_views::demand(tcx, id, self.names, self.result))
                }
                DefKind::Const if self.names.contains(&id) => constant(tcx, id),
                _ => None,
            };
            self.result.insert(item.unwrap_or_else(|| format!("unsupported\t{}", tcx.def_path_str(id))));
        }
        intravisit::walk_expr(self, e);
    }
}

impl Callbacks for Inspect {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let matches = tcx
            .crates(())
            .iter()
            .copied()
            .filter(|&num| {
                if tcx.crate_name(num).as_str() != self.0 {
                    return false;
                }
                if let Some(path) = &self.2 {
                    // Bind a transitive dependency by the exact rmeta
                    // supplied to its parent. A sysroot or second Cargo
                    // unit with the same spelling is not the provider.
                    tcx.used_crate_source(num).rmeta.as_ref() == Some(path)
                } else {
                    tcx.extern_crate(num).is_some_and(|s| s.is_direct())
                }
            })
            .collect::<Vec<_>>();
        if matches.is_empty() && self.1 == Mode::Demand && self.2.is_none() {
            // rustc loads --extern metadata lazily. A missing direct
            // match is only a candidate. The driver withholds the file
            // and repeats the original MIR checks in both configurations.
            println!("unloaded\t{}", self.0);
            println!("complete\t{}", self.0);
            return Compilation::Stop;
        }
        let [supplier] = matches.as_slice() else {
            println!("unsupported\tno unambiguous dependency {}", self.0);
            return Compilation::Stop;
        };
        let names = tcx
            .module_children(supplier.as_def_id())
            .iter()
            .filter_map(|item| {
                let Res::Def(DefKind::Fn | DefKind::Const | DefKind::Struct | DefKind::Enum | DefKind::TyAlias, id) =
                    item.res
                else {
                    return None;
                };
                (item.vis.is_public() && tcx.item_name(id) == item.ident.name).then_some(id)
            })
            .collect::<HashSet<_>>();
        if !tcx.native_libraries(*supplier).is_empty() {
            println!("unsupported\tadditional native libraries");
        }
        let mut result = BTreeSet::new();
        tcx.hir_walk_toplevel_module(&mut Data {
            tcx,
            supplier: *supplier,
            mode: self.1,
            supplier_prefix: false,
            names: &names,
            result: &mut result,
        });
        let mut callees = Callees::default();
        for owner in tcx.hir_body_owners() {
            let mut uses = Uses {
                tcx,
                mode: self.1,
                ck: tcx.typeck(owner),
                callees: &mut callees,
                supplier: *supplier,
                names: &names,
                result: &mut result,
            };
            uses.visit_expr(tcx.hir_body_owned_by(owner).value);
        }
        callees.finish(tcx, &mut result);
        super::binding_exports::inspect(tcx, *supplier, &names, &mut result);
        for item in result {
            println!("{item}");
        }
        println!("complete\t{}", self.0);
        Compilation::Stop
    }
}
