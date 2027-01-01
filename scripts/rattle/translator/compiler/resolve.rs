//! Small compiler adapter, pinned by the repository's rust-toolchain.toml.
#![feature(rustc_private)]
use rustc_middle::ty::consts::ConstExt;
extern crate rustc_abi;
extern crate rustc_ast;
extern crate rustc_ast_pretty;
extern crate rustc_attr_ir;
extern crate rustc_data_structures;
extern crate rustc_driver;
extern crate rustc_expand;
extern crate rustc_hashes;
extern crate rustc_hir as hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;
extern crate rustc_trait_selection;

mod aliases;
mod array_projection;
mod assoc_cycle;
mod binding_arrays;
mod binding_callees;
mod binding_direct;
mod binding_expansion;
mod binding_exports;
mod binding_inline;
mod binding_records;
mod binding_traits;
mod binding_views;
mod binding_words;
mod bindings;
mod boolean;
mod boolean_value;
mod borrow_input;
mod borrowed;
mod bounds;
mod box_locals;
mod box_slice;
mod buffers;
mod bulk;
mod byte_calls;
mod byte_clone;
mod byte_machine;
mod byte_steps;
mod byte_strings;
mod byte_view;
mod closure_fields;
mod closure_index;
mod command;
mod cow_owner;
mod cpu;
mod cyclic;
mod defaults;
mod derive;
mod drop_slices;
mod element_index;
mod enum_views;
mod equality;
mod erased_callback;
mod extend;
mod family;
mod fn_storage;
mod foreign_pointer;
mod forward;
mod imports;
mod initialized;
mod integer_defaults;
mod join;
mod join_payload;
mod layout_cleanup;
mod layout_queries;
mod linux;
mod local_impl;
mod locations;
mod named_view;
mod once_eq;
mod opaque;
mod os_collect;
mod overlap;
mod owned_variant;
mod packed;
mod precedence;
mod predicate;
mod process;
mod process_inputs;
mod projection;
mod promoted;
mod public_path;
mod query_ref;
mod range_index;
mod raw_fd;
mod ref_delegates;
mod ref_flow;
mod scalar_clients;
mod scalar_values;
mod scale;
mod shared_array;
mod shared_callback;
mod slice_calls;
mod slice_forward;
mod slice_output;
mod slice_owner;
mod slice_params;
mod slice_ptr;
mod slice_receiver;
mod slice_storage;
mod standard;
mod startup;
mod storage;
mod system;
mod test_checks;
mod vec_mut;
mod vec_pointer;
mod vector_controls;
mod vectors;
mod volatile;
mod whole_receiver;
mod widths;
mod word_cursor;
use hir::def_id::LocalDefId;
use hir::{
    ExprKind,
    def::{DefKind, Res},
    intravisit::{self, Visitor},
};
use rustc_driver::{Callbacks, Compilation};
use rustc_interface::interface::{Compiler, Config};
use rustc_middle::ty::{self, ConstKind};
use rustc_middle::ty::{TyCtxt, TypeckResults};
use rustc_span::{
    Span,
    source_map::{FileLoader, RealFileLoader},
};
use std::{
    io,
    path::{Path, PathBuf},
    sync::Arc,
};

// Temporary declarations inserted by the translator identify which
// expression arm rustc picked. The selected tokens themselves carry the
// caller's syntax context, so checking their spelling is insufficient.
struct CfgSelection;
impl Callbacks for CfgSelection {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        use rustc_span::hygiene::{ExpnKind, MacroKind};
        let core = tcx.lang_items().copy_trait().map(|id| id.krate);
        for item in tcx.hir_free_items() {
            let key = item.owner_id.def_id;
            if tcx.def_kind(key) != DefKind::Const || !tcx.item_name(key).as_str().starts_with("__BALD_CFG_ARM_") {
                continue;
            }
            let Some(id) = tcx.resolutions(()).expn_that_defined.get(&key) else {
                println!("unresolved");
                continue;
            };
            let data = id.expn_data();
            if matches!(data.kind, ExpnKind::Macro(MacroKind::Bang, _))
                && data.parent == rustc_span::hygiene::ExpnId::root()
                && data
                    .macro_def_id
                    .is_some_and(|def| Some(def.krate) == core && tcx.item_name(def) == rustc_span::sym::cfg_select)
            {
                println!("arm\t{}\t{}", tcx.item_name(key), location(tcx, data.call_site));
            } else {
                println!("unresolved");
            }
        }
        Compilation::Stop
    }
}

// An absolute crate::path macro cannot refer to the prelude. Resolve
// re-exports too, since a local use item can name the core builtin.
struct RootSelectors;
impl Callbacks for RootSelectors {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        use hir::def::MacroKinds;
        for child in tcx.module_children_local(hir::def_id::CRATE_DEF_ID) {
            if child.ident.name == rustc_span::sym::cfg_select
                && let Res::Def(DefKind::Macro(MacroKinds::BANG), def) = child.res
                && def.is_local()
            {
                println!(
                    "local\t{}\t{}",
                    location(tcx, tcx.def_span(def)),
                    tcx.def_path(def).to_string_no_crate_verbose()
                );
            }
        }
        println!("complete");
        Compilation::Stop
    }
}

// Track actual reads, including include_bytes!, and module lookup probes.
// An inactive module must be absent from this inventory, not just from HIR.
struct Inputs;
impl Inputs {
    fn record(path: &Path) -> io::Result<()> {
        println!("input\t{:?}", path.canonicalize()?);
        Ok(())
    }
}
impl FileLoader for Inputs {
    fn file_exists(&self, path: &Path) -> bool {
        let exists = RealFileLoader.file_exists(path);
        if exists {
            Self::record(path).expect("record rustc input");
        }
        exists
    }

    fn current_directory(&self) -> io::Result<PathBuf> {
        RealFileLoader.current_directory()
    }

    fn read_file(&self, path: &Path) -> io::Result<String> {
        let text = RealFileLoader.read_file(path)?;
        Self::record(path)?;
        println!("read\t{:?}", path.canonicalize()?);
        Ok(text)
    }

    fn read_binary_file(&self, path: &Path) -> io::Result<Arc<[u8]>> {
        let bytes = RealFileLoader.read_binary_file(path)?;
        Self::record(path)?;
        println!("read\t{:?}", path.canonicalize()?);
        Ok(bytes)
    }
}
impl Callbacks for Inputs {
    fn config(&mut self, c: &mut Config) {
        c.file_loader = Some(Box::new(Inputs));
    }

    fn after_analysis<'tcx>(&mut self, _: &Compiler, _: TyCtxt<'tcx>) -> Compilation {
        println!("inputs-complete");
        Compilation::Stop
    }
}

// Record successful module lookups and file reads in the very
// compilation that resolves caller locations. A second compiler
// invocation need not have read the same inputs.
struct LocationInputs;
impl Callbacks for LocationInputs {
    fn config(&mut self, c: &mut Config) {
        Inputs.config(c);
    }

    fn after_analysis<'tcx>(&mut self, compiler: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        locations::inspect(tcx);
        Inputs.after_analysis(compiler, tcx)
    }
}

fn external_module(tcx: TyCtxt<'_>, parent: hir::def_id::DefId, name: &str) -> Option<hir::def_id::DefId> {
    tcx.module_children(parent).iter().find_map(|m| {
        if m.ident.name.as_str() == name
            && m.vis.is_public()
            && let Res::Def(DefKind::Mod, id) = m.res
        {
            Some(id)
        } else {
            None
        }
    })
}

// Passing a shared argument or returning a shared expression can create
// an implicit &*value. Exclude overloaded deref and any change of pointee.
fn shared_reborrow<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, v: &hir::Expr<'_>) -> bool {
    use ty::adjustment::{Adjust, AutoBorrow, AutoBorrowMutability, DerefAdjustKind};

    let [deref, borrow] = ck.expr_adjustments(v) else { return false };
    !v.span.from_expansion()
        && matches!(deref.kind, Adjust::Deref(DerefAdjustKind::Builtin))
        && matches!(borrow.kind, Adjust::Borrow(AutoBorrow::Ref(AutoBorrowMutability::Not)))
        && matches!(*ck.expr_ty(v).kind(),ty::Ref(_,inner,hir::Mutability::Not) if inner==deref.target)
        && tcx.erase_and_anonymize_regions(ck.expr_ty(v)) == tcx.erase_and_anonymize_regions(borrow.target)
}

fn location(tcx: TyCtxt<'_>, span: Span) -> String {
    if span.from_expansion() {
        return "expanded".into();
    }
    let file = tcx.sess.source_map().lookup_source_file(span.lo());
    format!("{}:{}", file.name.prefer_local_unconditionally(), file.original_relative_byte_pos(span.lo()).0)
}

// Rattle represents several borrowed types as whole reference forms.
// An inferred ToOwned method item can select Clone on the reference.
// Record the Rust definition and the receiver inferred by rustc. Preserve
// the source trait path, including aliases, when making that type explicit.
fn owned_item<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &hir::Expr<'tcx>) {
    let ExprKind::Path(ref qpath) = e.kind else {
        return;
    };
    let segment = match qpath {
        hir::QPath::Resolved(_, p) => p.segments.last(),
        hir::QPath::TypeRelative(_, s) => Some(*s),
    };
    if !segment.is_some_and(|s| s.ident.name.as_str() == "to_owned") {
        return;
    }
    let lo = location(tcx, e.span);
    if !e.span.from_expansion() {
        println!("owned_seen\t{lo}");
    }
    let hir::QPath::Resolved(ty, path) = qpath else {
        return;
    };
    let [.., qualifier, _] = path.segments else {
        return;
    };
    let Res::Def(DefKind::Trait, tr) = qualifier.res else {
        return;
    };
    let Res::Def(DefKind::AssocFn, id) = ck.qpath_res(qpath, e.hir_id) else {
        return;
    };
    let ty::FnDef(function, params) = ck.expr_ty(e).kind() else {
        return;
    };
    let Some(params) = params.no_bound_vars() else {
        return;
    };
    if *function != id
        || params.len() != 1
        || id.is_local()
        || tcx.trait_of_assoc(id) != Some(tr)
        || tcx.get_diagnostic_item(rustc_span::sym::to_owned_method) != Some(id)
    {
        return;
    }
    let receiver = params.type_at(0);
    let ty_name = match receiver.kind() {
        ty::Str => "str",
        ty::Slice(_) => "slice",
        ty::Adt(def, args) if args.is_empty() && !def.did().is_local() => {
            let Some(diag) = tcx.get_diagnostic_name(def.did()) else {
                return;
            };
            match diag.as_str() {
                "OsStr" => "OsStr",
                "Path" => "Path",
                "cstr_type" => "CStr",
                _ => return,
            }
        }
        _ => return,
    };
    let state = if ty.is_some() { "explicit" } else { "inferred" };
    let hi = location(tcx, e.span.shrink_to_hi());
    println!("owned_item\t{state}\t{ty_name}\t{receiver}\t{lo}\t{hi}");
}

// The hosted Unix extension traits supply these constructors in Rust.
// Rattle exposes them on the types themselves. Distinguish calls
// qualified by the trait from calls which already use the type.
fn unix_string<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) {
    let ExprKind::Call(f, [_]) = e.kind else { return };
    let ExprKind::Path(ref path) = f.kind else { return };
    let segment = match path {
        hir::QPath::Resolved(_, p) => p.segments.last(),
        hir::QPath::TypeRelative(_, s) => Some(*s),
    };
    if segment.is_some_and(|s| matches!(s.ident.name.as_str(), "from_bytes" | "from_vec")) {
        // A single physical file may be included with two different imports.
        println!("unix_seen\t{}", location(tcx, f.span));
    }
    let Res::Def(DefKind::AssocFn, method) = ck.qpath_res(path, f.hir_id) else { return };
    let name = tcx.item_name(method);
    if !matches!(name.as_str(), "from_bytes" | "from_vec")
        || method.is_local()
        || !tcx.lang_items().panic_impl().is_some_and(|i| i.krate == method.krate)
    {
        return;
    }
    let Some(tr) = tcx.trait_of_assoc(method) else { return };
    let owner = match (tcx.def_path_str(tr).as_str(), name.as_str()) {
        ("std::os::unix::ffi::OsStrExt", "from_bytes") => "OsStr",
        ("std::os::unix::ffi::OsStringExt", "from_vec") => "OsString",
        _ => return,
    };
    let ty::FnDef(_, args) = *ck.expr_ty(f).kind() else { return };
    let Some(receiver) = args.skip_binder().first().and_then(|a| a.as_type()) else { return };
    let ty::Adt(def, _) = *receiver.kind() else { return };
    if def.did().krate != method.krate || tcx.item_name(def.did()).as_str() != owner {
        return;
    }
    let kind = match path {
        hir::QPath::Resolved(None, _) => "trait",
        hir::QPath::TypeRelative(..) => "type",
        _ => "qualified",
    };
    println!(
        "unix_string\t{kind}\t{owner}\t{}\t{}\t{}\t{}\t{:?}\t{:?}",
        location(tcx, e.span),
        location(tcx, e.span.shrink_to_hi()),
        location(tcx, f.span),
        location(tcx, f.span.shrink_to_hi()),
        tcx.def_path_hash(method),
        tcx.def_path_hash(def.did())
    );
}

// Only the hosted std type has the Windows prefix interpretation. A
// lookalike enum, trait method or locally shadowed std must be left alone.
fn path_prefix(tcx: TyCtxt<'_>, def: hir::def_id::DefId) -> bool {
    !def.is_local()
        && tcx.item_name(def).as_str() == "Prefix"
        && tcx.lang_items().panic_impl().is_some_and(|i| i.krate == def.krate)
        && tcx.def_path_str(def) == "std::path::Prefix"
}

fn prefix_kind<'tcx>(
    tcx: TyCtxt<'tcx>,
    types: &TypeckResults<'tcx>,
    expr: &'tcx hir::Expr<'tcx>,
    method: hir::def_id::DefId,
) {
    if let ExprKind::MethodCall(segment, receiver, [], _) = expr.kind
        && segment.ident.name.as_str() == "kind"
        && !method.is_local()
        && tcx.trait_of_assoc(method).is_none()
        && let ty::Adt(output, _) = types.expr_ty(expr).kind()
        && path_prefix(tcx, output.did())
        && method.krate == output.did().krate
        && let ty::Adt(input, _) = types.expr_ty(receiver).kind()
        && input.did().krate == method.krate
        && tcx.def_path_str(input.did()) == "std::path::PrefixComponent"
    {
        println!("prefix_kind\t{}\t{}", location(tcx, expr.span), location(tcx, expr.span.shrink_to_hi()));
    }
}

// Neither the size of a register nor a pointer niche establishes a
// foreign calling convention. Follow nominal fields as well as arguments.
// Distinguish an unresolved projection from a definite hit. A downstream
// user of a type alias may have a hit with no local import to rewrite.
#[derive(Clone, Copy)]
enum Exposure {
    Clear,
    Unknown,
    Present,
}

fn representation<'tcx>(
    tcx: TyCtxt<'tcx>,
    roots: impl IntoIterator<Item = ty::Ty<'tcx>>,
    test: impl Fn(ty::Ty<'tcx>) -> bool,
) -> Exposure {
    let mut pending: Vec<_> = roots.into_iter().map(|t| (t, 0)).collect();
    let mut seen = std::collections::HashSet::new();
    let mut result = Exposure::Clear;
    while let Some((root, depth)) = pending.pop() {
        for arg in root.walk() {
            let ty::GenericArgKind::Type(nested) = arg.kind() else { continue };
            if test(nested) {
                return Exposure::Present;
            }
            if depth > 64 || matches!(nested.kind(), ty::Alias(..)) {
                result = Exposure::Unknown;
            } else if let ty::Adt(def, args) = *nested.kind()
                && seen.insert(nested)
            {
                pending.extend(def.all_fields().map(|f| (f.ty(tcx, args).skip_norm_wip(), depth + 1)));
            }
        }
    }
    result
}

fn inspect_foreign<'tcx>(tcx: TyCtxt<'tcx>, tag: &str, unknown: &str, test: impl Fn(ty::Ty<'tcx>) -> bool) {
    for owner in tcx.hir_crate_items(()).owners() {
        let id = owner.to_def_id();
        let exposure = match tcx.def_kind(id) {
            DefKind::Fn | DefKind::AssocFn => {
                let sig = tcx.fn_sig(id).instantiate_identity().skip_binder();
                if sig.abi() == rustc_abi::ExternAbi::Rust
                    && !tcx.is_foreign_item(id)
                    && !tcx.codegen_fn_attrs(owner).contains_extern_indicator()
                {
                    continue;
                }
                representation(tcx, sig.inputs().iter().copied().chain([sig.output()]), &test)
            }
            DefKind::Static { .. }
                if tcx.is_foreign_item(id) || tcx.codegen_fn_attrs(owner).contains_extern_indicator() =>
            {
                representation(tcx, [tcx.type_of(id).instantiate_identity().skip_norm_wip()], &test)
            }
            _ => continue,
        };
        let record = match exposure {
            Exposure::Clear => continue,
            Exposure::Unknown => unknown,
            Exposure::Present => tag,
        };
        println!("{record}\t{}", tcx.def_path_str(id));
    }
}

fn local_owner(tcx: TyCtxt<'_>, ty: ty::Ty<'_>) -> Option<String> {
    let ty::Adt(def, args) = ty.kind() else { return None };
    let id = def.did();
    if !id.is_local() || !args.is_empty() {
        return None;
    }
    tcx.def_ident_span(id).map(|s| location(tcx, s))
}

// These targets have a reference form in the Rust dialect. A name from
// the syntax tree cannot distinguish a local Path from the one in std.
fn deref_form(tcx: TyCtxt<'_>, ty: ty::Ty<'_>) -> Option<&'static str> {
    match ty.kind() {
        ty::Dynamic(_, region) if region.is_static() => Some("dyn"),
        ty::Adt(def, args)
            if args.is_empty() && def.did().krate == tcx.get_diagnostic_item(rustc_span::sym::HashMap)?.krate =>
        {
            match tcx.def_path(def.did()).to_string_no_crate_verbose().as_str() {
                "::path::Path" => Some("Path"),
                "::ffi::os_str::OsStr" => Some("OsStr"),
                _ => None,
            }
        }
        _ => None,
    }
}

fn function_address<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) {
    use ty::adjustment::{Adjust, PointerCoercion};
    let ExprKind::Cast(value, _) = e.kind else { return };
    let t = ck.expr_ty(value);
    if ck.expr_ty(e) != tcx.types.usize || !matches!(t.kind(), ty::FnDef(..) | ty::FnPtr(..)) {
        return;
    }
    let sig = t.fn_sig(tcx).skip_binder();
    let adjustments = ck.expr_adjustments(value);
    let operand = match t.kind() {
        ty::FnDef(id, _)
            if !ty::InstanceKind::Item(*id).requires_caller_location(tcx)
                && matches!(adjustments,[a] if matches!(a.kind,Adjust::Pointer(PointerCoercion::ReifyFnPointer(hir::Safety::Safe)))) =>
        {
            "item"
        }
        ty::FnPtr(..) if adjustments.is_empty() => "pointer",
        _ => "unsupported",
    };
    let valid = sig.abi() == rustc_abi::ExternAbi::Rust && sig.safety().is_safe() && !sig.c_variadic();
    println!(
        "function-address\t{}\t{}\t{operand}\t{valid}\t{}\t{t}",
        location(tcx, e.span),
        location(tcx, e.span.shrink_to_hi()),
        sig.inputs().len()
    );
}

fn view_owner(tcx: TyCtxt<'_>, ty: ty::Ty<'_>) -> Option<String> {
    let ty::Adt(def, args) = ty.kind() else { return None };
    (def.did().is_local() && args.is_empty()).then(|| format!("{:?}", tcx.def_path_hash(def.did())))
}

// Compare the actual principal and auto-trait identities before and
// after changing a view. Short printed names can alias different traits.
fn view_target(tcx: TyCtxt<'_>, ty: ty::Ty<'_>) -> Option<String> {
    let ty::Dynamic(bounds, _) = ty.kind() else { return None };
    let principal = bounds.principal_def_id()?;
    if !bounds.principal()?.skip_binder().args.is_empty() || bounds.projection_bounds().next().is_some() {
        return None;
    }
    let mut traits: Vec<_> = bounds.auto_traits().map(|id| format!("{:?}", tcx.def_path_hash(id))).collect();
    traits.sort();
    Some(format!("{:?} {traits:?}", tcx.def_path_hash(principal)))
}

// Rattle comparisons borrow unsized operands. Identify only standard
// text/byte-slice comparisons against an unparameterized local nominal
// type, including which side and level of borrowing rustc selected.
fn equality<'tcx>(tcx: TyCtxt<'tcx>, left: ty::Ty<'tcx>, right: ty::Ty<'tcx>) -> Option<(String, &'static str)> {
    let (local, wide, side) =
        if matches!(left.kind(), ty::Adt(..)) { (left, right, "rhs") } else { (right, left, "lhs") };
    let ty::Adt(adt, args) = local.kind() else { return None };
    let def = adt.did();
    if !def.is_local() || !args.is_empty() {
        return None;
    }
    let (value, mode) = match wide.kind() {
        ty::Ref(_, target, hir::Mutability::Not) => (*target, "borrowed"),
        _ => (wide, "bare"),
    };
    let width = match value.kind() {
        ty::Str => "str",
        ty::Slice(t) if *t == tcx.types.u8 => "bytes",
        _ => return None,
    };
    let span = tcx.def_ident_span(def)?;
    if span.from_expansion() {
        return None;
    }
    Some((format!("{side}\t{width}\t{}", location(tcx, span)), mode))
}

// Only substitute an ASCII check that cannot be on a runtime path.
// The only accepted indirect case is a private inherent const method
// called directly and exclusively from free constants. A function item
// can escape (even from a constant), so any such reference vetoes it.
#[derive(Default)]
struct Ascii {
    methods: std::collections::HashMap<LocalDefId, bool>,
    sites: Vec<(LocalDefId, Span)>,
    counts: std::collections::HashMap<String, usize>,
}
impl Ascii {
    fn finish(self, tcx: TyCtxt<'_>) {
        for (owner, span) in self.sites {
            let direct = matches!(tcx.def_kind(owner), DefKind::Const);
            if self.counts.get(&location(tcx, span)) != Some(&1) {
                continue;
            }
            if direct
                || (self.methods.get(&owner) == Some(&true)
                    && tcx.is_const_fn(owner)
                    && matches!(tcx.assoc_parent(owner.to_def_id()), Some((_, DefKind::Impl { of_trait: false })))
                    && !tcx.effective_visibilities(()).is_reachable(owner)
                    && !tcx.codegen_fn_attrs(owner).contains_extern_indicator())
            {
                println!("const_ascii\t{}\t{}", location(tcx, span), location(tcx, span.shrink_to_hi()));
            }
        }
    }
}

mod identity;

// Typed evidence for promoted callback tables. The recheck compares each
// original function item and its substitutions with its delegate in place.
// Do not use display paths: two different types can print identically.
mod callbacks {
    use super::{
        DefKind, ExprKind, Res, TyCtxt, TypeckResults, Visitor, intravisit, local_owner, location, ty, view_target,
    };
    use hir::def_id::DefId;

    fn arguments<'tcx>(tcx: TyCtxt<'tcx>, args: ty::GenericArgsRef<'tcx>) -> Option<String> {
        let mut key = String::new();
        for arg in args.iter() {
            let id = match arg.kind() {
                ty::GenericArgKind::Type(t) => match t.kind() {
                    ty::Adt(adt, sub) => format!("{:?}<{}>", tcx.def_path_hash(adt.did()), arguments(tcx, sub)?),
                    ty::Dynamic(..) => format!("dyn({})", view_target(tcx, t)?),
                    ty::Param(p) => format!("param{}:{}", p.index, p.name),
                    ty::Bool | ty::Char | ty::Str | ty::Int(..) | ty::Uint(..) | ty::Float(..) => t.to_string(),
                    ty::Tuple(parts) if parts.is_empty() => "()".into(),
                    _ => return None,
                },
                _ => return None,
            };
            key.push_str(&format!("{}:{id}", id.len()));
        }
        Some(key)
    }

    struct Types<'tcx>(TyCtxt<'tcx>);

    impl<'tcx> Visitor<'tcx> for Types<'tcx> {
        fn visit_ty(&mut self, t: &'tcx hir::Ty<'tcx, hir::AmbigArg>) {
            if let hir::TyKind::Path(hir::QPath::Resolved(None, path)) = t.kind
                && let Res::Def(DefKind::Struct | DefKind::Enum | DefKind::TyAlias, def) = path.res
            {
                let n = self
                    .0
                    .generics_of(def)
                    .own_params
                    .iter()
                    .filter(|p| matches!(p.kind, ty::GenericParamDefKind::Lifetime))
                    .count();
                if n != 0 {
                    println!("cb_lifetimes\t{}\t{n}", location(self.0, t.span));
                }
            }
            intravisit::walk_ty(self, t);
        }
    }

    pub fn declaration(tcx: TyCtxt<'_>, id: DefId) {
        if tcx.def_kind(id) != DefKind::Struct || tcx.generics_of(id).count() != 0 {
            return;
        }
        let item = tcx.hir_node_by_def_id(id.expect_local());
        let hir::Node::Item(item) = item else { return };
        let hir::ItemKind::Struct(ident, _, fields) = item.kind else { return };
        let fields = fields.fields();
        // A C function pointer can be resolved at runtime. Its stored
        // address and calling convention must remain exactly as written.
        // Only Rust-ABI slots participate in generic table promotion.
        if fields.is_empty()
            || !fields.iter().all(|field| {
                matches!(tcx.type_of(field.def_id).instantiate_identity().skip_norm_wip().kind(),
                    ty::FnPtr(_,header) if header.abi()==rustc_abi::ExternAbi::Rust)
            })
        {
            return;
        }
        let site = location(tcx, ident.span);
        println!("cb_table\t{site}\t{}", tcx.effective_visibilities(()).is_reachable(id.expect_local()));
        let mut v = Types(tcx);
        for field in fields {
            println!("cb_slot\t{site}\t{}", location(tcx, field.ident.span));
            v.visit_field_def(field);
        }
    }

    fn is_table_ref(t: ty::Ty<'_>, table: DefId) -> bool {
        matches!(t.kind(), ty::Ref(_, t, hir::Mutability::Not)
            if matches!(t.kind(), ty::Adt(adt, _) if adt.did() == table))
    }

    // The promotion removes a reference. Checking all the named fields is
    // insufficient: passing the reference to generic code can expose its
    // address, or select different implementations without reading any field.
    // Inspect the callee *before* substituting inferred generic arguments.
    fn use_kind<'tcx>(
        tcx: TyCtxt<'tcx>,
        ck: &TypeckResults<'tcx>,
        e: &'tcx hir::Expr<'tcx>,
        table: DefId,
    ) -> &'static str {
        use hir::Node;
        match tcx.parent_hir_node(e.hir_id) {
            Node::Expr(parent) => match parent.kind {
                ExprKind::Field(..) => "receiver",
                ExprKind::Call(callee, args) => {
                    let ty::FnDef(id, _) = ck.expr_ty(callee).kind() else { return "escape" };
                    if id.is_local()
                        && matches!(tcx.def_kind(*id), DefKind::Fn | DefKind::AssocFn | DefKind::Ctor(..))
                        && let Some(index) = args.iter().position(|arg| arg.hir_id == e.hir_id)
                        && let Some(&param) = tcx.fn_sig(*id).instantiate_identity().skip_binder().inputs().get(index)
                        && is_table_ref(param, table)
                    {
                        "parameter"
                    } else {
                        "escape"
                    }
                }
                _ => "escape",
            },
            Node::LetStmt(l) if matches!(l.pat.kind, hir::PatKind::Binding(hir::BindingMode::NONE, _, _, None)) => {
                "local"
            }
            Node::ExprField(field) => {
                if let Node::Expr(record) = tcx.parent_hir_node(field.hir_id)
                    && let ty::Adt(adt, _) = ck.expr_ty(record).kind()
                    && adt.is_struct()
                    && adt.did().is_local()
                    && let Some(def) = adt.non_enum_variant().fields.iter().find(|d| d.name == field.ident.name)
                    && is_table_ref(tcx.type_of(def.did).instantiate_identity().skip_norm_wip(), table)
                {
                    "storage"
                } else {
                    "escape"
                }
            }
            // The enclosing block expression will be checked in turn.
            Node::Block(_) => "tail",
            Node::Item(_) | Node::ImplItem(_) => {
                let def = e.hir_id.owner.to_def_id();
                if matches!(tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn)
                    && is_table_ref(tcx.fn_sig(def).instantiate_identity().skip_binder().output(), table)
                {
                    "return"
                } else {
                    "escape"
                }
            }
            _ => "escape",
        }
    }

    pub fn expression<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) {
        if let ty::Ref(_, t, _) = ck.expr_ty(e).kind()
            && let ty::Adt(adt, _) = t.kind()
            && let Some(owner) = local_owner(tcx, *t)
        {
            println!("cb_ref\t{owner}\t{}\t{}", location(tcx, e.span), use_kind(tcx, ck, e, adt.did()));
        }
        match e.kind {
            ExprKind::Path(_) => {
                if let ty::FnDef(def, args) = ck.expr_ty(e).kind()
                    && tcx.def_kind(*def) == DefKind::Fn
                {
                    let key = arguments(tcx, args.skip_binder()).unwrap_or_else(|| "?".into());
                    println!("cb_target\t{}\t{:?}\t{key}", location(tcx, e.span), tcx.def_path_hash(*def));
                }
            }
            ExprKind::Struct(..) => {
                if let Some(owner) = local_owner(tcx, ck.expr_ty(e)) {
                    println!("cb_new\t{owner}\t{}", location(tcx, e.span));
                }
            }
            ExprKind::Field(base, ident) => {
                if let Some(owner) = local_owner(tcx, ck.expr_ty_adjusted(base)) {
                    let borrows = matches!(ck.expr_ty(base).kind(),ty::Ref(_, t, _) if local_owner(tcx,*t).as_ref()==Some(&owner));
                    println!("cb_read\t{owner}\t{}\t{borrows}", location(tcx, ident.span));
                }
            }
            ExprKind::MethodCall(seg, _, _, _) => {
                if let Some(def) = ck.type_dependent_def_id(e.hir_id)
                    && def.is_local()
                    && tcx.trait_of_assoc(def).is_some()
                    && let Some(decl) = tcx.def_ident_span(def)
                {
                    println!("cb_call\t{}\t{}", location(tcx, seg.ident.span), location(tcx, decl));
                }
            }
            _ => {}
        }
    }
}

// Evidence for transparent, non-owning NonNull + PhantomData views. The
// lifetime must be attached to the very same type parameter as the pointer.
mod raw_views {
    use super::{DefKind, ExprKind, Res, TyCtxt, TypeckResults, location, ty};
    use hir::def_id::DefId;

    fn non_null(tcx: TyCtxt<'_>, def: DefId) -> bool {
        let Some(from) = tcx.get_diagnostic_item(rustc_span::sym::From) else { return false };
        def.krate == from.krate
            && tcx.item_name(def).as_str() == "NonNull"
            && tcx.item_name(tcx.parent(def)) == rustc_span::sym::non_null
    }

    fn path(tcx: TyCtxt<'_>, mut def: DefId) -> Option<String> {
        let mut parts = vec![tcx.item_name(def).to_string()];
        while !tcx.parent(def).is_crate_root() {
            def = tcx.parent(def);
            if tcx.def_kind(def) != DefKind::Mod {
                return None;
            }
            parts.push(tcx.item_name(def).to_string());
        }
        parts.push("crate".into());
        parts.reverse();
        Some(parts.join("::"))
    }

    pub fn declaration(tcx: TyCtxt<'_>, id: DefId) {
        if let DefKind::Impl { of_trait: true } = tcx.def_kind(id) {
            let tr = tcx.impl_trait_ref(id).skip_binder();
            if let ty::Adt(adt, args) = tr.self_ty().kind()
                && adt.did().is_local()
                && args.len() == 2
                && let Some(site) = tcx.def_ident_span(adt.did())
            {
                let kind = if Some(tr.def_id) == tcx.lang_items().copy_trait() {
                    "copy"
                } else if Some(tr.def_id) == tcx.lang_items().clone_trait() {
                    "clone"
                } else {
                    "other"
                };
                println!("raw_impl\t{}\t{kind}\t{}", location(tcx, site), location(tcx, tcx.def_span(id)));
            }
            return;
        }
        if tcx.def_kind(id) != DefKind::Struct || tcx.generics_of(id).count() != 2 {
            return;
        }
        let def = tcx.adt_def(id);
        if !def.repr().transparent() {
            return;
        }
        let mut fields = def.non_enum_variant().fields.iter();
        let (Some(ptr), Some(marker), None) = (fields.next(), fields.next(), fields.next()) else { return };
        let ty::Adt(nn, a) = tcx.type_of(ptr.did).instantiate_identity().skip_norm_wip().kind() else { return };
        let ty::Adt(phantom, b) = tcx.type_of(marker.did).instantiate_identity().skip_norm_wip().kind() else { return };
        if !non_null(tcx, nn.did()) || !phantom.is_phantom_data() {
            return;
        }
        let ty::Ref(region, t, mutable) = b.type_at(0).kind() else { return };
        if !matches!(region.kind(), ty::ReEarlyParam(p) if p.index == 0)
            || !matches!(t.kind(), ty::Param(p) if p.index == 1)
            || *t != a.type_at(0)
        {
            return;
        }
        if let Some(name) = path(tcx, id)
            && let (Some(decl), Some(field), Some(zst)) =
                (tcx.def_ident_span(id), tcx.def_ident_span(ptr.did), tcx.def_ident_span(marker.did))
        {
            let scope = tcx.effective_visibilities(()).is_reachable(id.expect_local());
            let kind = if mutable.is_mut() { "unique" } else { "shared" };
            println!(
                "raw_decl\t{}\t{kind}\t{scope}\t{name}\t{}\t{}",
                location(tcx, decl),
                location(tcx, field),
                location(tcx, zst)
            );
        }
    }

    fn object(t: ty::Ty<'_>) -> Option<DefId> {
        let ty::Adt(adt, args) = t.kind() else { return None };
        if adt.did().is_local()
            && args.len() == 2
            && let ty::GenericArgKind::Type(inner) = args[1].kind()
            && matches!(inner.kind(), ty::Dynamic(..))
        {
            Some(adt.did())
        } else {
            None
        }
    }

    // Rust attaches metadata to the *mut T argument of new_unchecked.
    // Rattle infers the concrete wrapper there, then calls FromSized
    // on the whole wrapper. Only a direct pass-through may move this step.
    fn construction<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<String> {
        use ty::adjustment::{Adjust, PointerCoercion};
        let ExprKind::Call(func, [arg]) = e.kind else { return None };
        let ty::FnDef(method, _) = ck.expr_ty(func).kind() else { return None };
        if !method.is_local() || !matches!(tcx.assoc_parent(*method), Some((_, DefKind::Impl { of_trait: false }))) {
            return None;
        }
        let mut value = arg;
        while let ExprKind::Block(block, _) = value.kind
            && block.stmts.is_empty()
        {
            value = block.expr?;
        }
        let ty::Adt(nn, args) = ck.expr_ty_adjusted(arg).kind() else { return None };
        if !non_null(tcx, nn.did()) || !matches!(args.type_at(0).kind(), ty::Dynamic(..)) {
            return None;
        }
        let ExprKind::Call(make, [ptr]) = value.kind else { return None };
        let ty::FnDef(maker, _) = ck.expr_ty(make).kind() else { return None };
        if maker.krate != nn.did().krate
            || tcx.item_name(*maker).as_str() != "new_unchecked"
            || !matches!(tcx.assoc_parent(*maker), Some((_, DefKind::Impl { of_trait: false })))
            || !matches!(ck.expr_ty(ptr).kind(),ty::RawPtr(t,hir::Mutability::Mut) if !matches!(t.kind(),ty::Dynamic(..)))
            || !matches!(ck.expr_ty_adjusted(ptr).kind(),ty::RawPtr(t,hir::Mutability::Mut) if *t == args.type_at(0))
            || !matches!(ck.expr_adjustments(ptr),[a] if matches!(a.kind,Adjust::Pointer(PointerCoercion::Unsize)))
        {
            return None;
        }
        Some(location(tcx, tcx.def_ident_span(*method)?))
    }

    pub fn expression<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) {
        use hir::Node;
        use ty::adjustment::{Adjust, PointerCoercion};
        let actual = ck.expr_ty(e);
        let adjusted = ck.expr_ty_adjusted(e);
        if let Some(id) = object(adjusted)
            && !ck.expr_adjustments(e).is_empty()
            && let Some(site) = tcx.def_ident_span(id)
        {
            let ok = matches!(actual.kind(), ty::Adt(src,_) if src.did()==id)
                && matches!(ck.expr_adjustments(e),[a] if matches!(a.kind,Adjust::Pointer(PointerCoercion::Unsize)));
            println!("raw_cast\t{}\t{}\t{ok}", location(tcx, site), location(tcx, e.span));
        }
        if let Some(id) = object(actual).or_else(|| object(adjusted))
            && let Some(decl) = tcx.def_ident_span(id)
        {
            // Check the producer as well as its consumer. A struct literal,
            // an unrelated method or a projection can create a dynamic
            // handle without going through the checked coercion. Calls
            // through a Rust function pointer return an existing handle.
            let maker = match e.kind {
                ExprKind::Call(func, _) => match ck.expr_ty(func).kind() {
                    ty::FnDef(def, _) if tcx.def_kind(*def) == DefKind::AssocFn => {
                        Some(construction(tcx, ck, e).unwrap_or_else(|| "unsupported".into()))
                    }
                    ty::FnDef(def, _)
                        if def.is_local()
                            && tcx.def_kind(*def) == DefKind::Fn
                            && tcx.fn_sig(*def).instantiate_identity().skip_binder().abi()
                                == rustc_abi::ExternAbi::Rust =>
                    {
                        None
                    }
                    ty::FnPtr(_, header) if header.abi() == rustc_abi::ExternAbi::Rust => None,
                    _ => Some("unsupported".into()),
                },
                ExprKind::Block(..) => None,
                ExprKind::Path(ref path) if matches!(ck.qpath_res(path, e.hir_id), Res::Local(_)) => None,
                ExprKind::MethodCall(_, base, [], _) if object(ck.expr_ty(base)).is_some() => None,
                _ => Some("unsupported".into()),
            };
            if let Some(maker) = maker {
                println!("raw_new\t{}\t{}\t{maker}", location(tcx, decl), location(tcx, e.span));
            }
            let mut after = "-".to_owned();
            let use_at = match tcx.parent_hir_node(e.hir_id) {
                Node::Expr(parent) => match parent.kind {
                    ExprKind::MethodCall(_, base, [], _)
                        if base.hir_id == e.hir_id
                            && ck.expr_adjustments(e).is_empty()
                            && let Some(method) = ck.type_dependent_def_id(parent.hir_id)
                            && method.is_local()
                            && matches!(tcx.assoc_parent(method), Some((_, DefKind::Impl { of_trait: false })))
                            && let Some(site) = tcx.def_ident_span(method) =>
                    {
                        let next = ck.expr_ty(parent);
                        after = match next.kind() {
                            ty::Ref(_, t, m) if matches!(t.kind(), ty::Dynamic(..)) => {
                                if m.is_mut() { "mut" } else { "ref" }.into()
                            }
                            _ => object(next)
                                .and_then(|id| tcx.def_ident_span(id))
                                .map(|s| location(tcx, s))
                                .unwrap_or_else(|| "unknown".into()),
                        };
                        location(tcx, site)
                    }
                    _ => "escape".into(),
                },
                Node::Block(_) => "tail".into(),
                Node::Item(_) | Node::ImplItem(_) => "return".into(),
                Node::LetStmt(l) if matches!(l.pat.kind, hir::PatKind::Binding(hir::BindingMode::NONE, _, _, None)) => {
                    "local".into()
                }
                _ => "escape".into(),
            };
            println!("raw_use\t{}\t{}\t{use_at}\t{after}", location(tcx, decl), location(tcx, e.span));
        }
        if let ExprKind::MethodCall(_, base, [], _) = e.kind
            && let ty::Adt(adt, _) = ck.expr_ty(base).kind()
            && non_null(tcx, adt.did())
            && let Some(method) = ck.type_dependent_def_id(e.hir_id)
            && method.krate == adt.did().krate
            && tcx.item_name(method).as_str() == "as_ptr"
            && matches!(tcx.assoc_parent(method), Some((_, DefKind::Impl { of_trait: false })))
            && let Some(owner) = tcx.def_ident_span(e.hir_id.owner.to_def_id())
        {
            println!("raw_expose\t{}\t{}", location(tcx, owner), location(tcx, e.span));
        }
        // NonNull::from(&T) takes the address of a potentially unsized
        // argument. Record its actual callee, not just its spelling.
        if let ExprKind::Call(func, [arg]) = e.kind
            && let ExprKind::Path(ref path) = func.kind
            && let Res::Def(DefKind::AssocFn, method) = ck.qpath_res(path, func.hir_id)
            && let ty::Adt(nn, args) = actual.kind()
            && non_null(tcx, nn.did())
            && let ty::Ref(_, inner, hir::Mutability::Not) = ck.expr_ty(arg).kind()
            && args.type_at(0) == *inner
            && matches!(inner.kind(),ty::Param(p) if p.index==1)
            && tcx.trait_of_assoc(method).is_some_and(|t| tcx.is_diagnostic_item(rustc_span::sym::From, t))
            && tcx.item_name(method).as_str() == "from"
            && let Some(owner) = tcx.def_ident_span(e.hir_id.owner.to_def_id())
        {
            println!("raw_from\t{}\t{}", location(tcx, owner), location(tcx, e.span));
        }
    }
}

// Identify the std panic boundary, even if the handle or resume_unwind
// was imported under another name. No inference from the spelling alone.
// Recognize a checked, immediate move between the two arms of a local
// repr(C) union. Never decide this from field or function spellings.
struct UnionMoves;
impl Callbacks for UnionMoves {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        for owner in tcx.hir_body_owners() {
            if matches!(tcx.def_kind(owner), DefKind::Fn)
                && let Some((kind, block)) = move_bits(tcx, owner)
                && let Some(name) = tcx.def_ident_span(owner)
            {
                println!(
                    "move_bits\t{kind}\t{}\t{}\t{}\t{:?}",
                    location(tcx, name),
                    location(tcx, block),
                    location(tcx, block.shrink_to_hi()),
                    tcx.def_path_hash(owner.to_def_id())
                );
            }
        }
        Compilation::Stop
    }
}

fn move_bits(tcx: TyCtxt<'_>, owner: LocalDefId) -> Option<(&'static str, Span)> {
    let body = tcx.hir_body_owned_by(owner);
    let [parameter] = body.params else { return None };
    let hir::PatKind::Binding(_, binding, _, None) = parameter.pat.kind else { return None };
    let ExprKind::Block(block, None) = body.value.kind else { return None };
    let (decl, assertion) = match block.stmts {
        [decl, check] if let hir::StmtKind::Item(id) = decl.kind => (Some(id), check),
        [check] => (None, check),
        _ => return None,
    };
    let hir::StmtKind::Semi(assertion) = assertion.kind else { return None };
    let ExprKind::If(condition, _, None) = assertion.kind else { return None };
    let ExprKind::Unary(hir::UnOp::Not, comparison) = condition.kind else { return None };
    let ExprKind::Binary(op, left, right) = comparison.kind else { return None };
    let call = block.expr?;
    let ExprKind::Call(unwrap, [project]) = call.kind else { return None };
    let ck = tcx.typeck(owner);
    let core = tcx.get_diagnostic_item(rustc_span::sym::From)?.krate;
    let is_core = |def: hir::def_id::DefId, suffix: &str| {
        def.krate == core && !def.is_local() && tcx.def_path_str(def).ends_with(suffix)
    };
    let is_size = |e: &hir::Expr<'_>, t| {
        matches!(e.kind, ExprKind::Call(callee, [])
            if matches!(ck.expr_ty(callee).kind(), ty::FnDef(def,args)
                if is_core(*def, "::mem::size_of") && args.skip_binder().len() == 1 && args.skip_binder().type_at(0)==t))
    };
    let input = ck.pat_ty(parameter.pat);
    let output = ck.expr_ty(call);
    let no_changes = |e: &hir::Expr<'_>| !e.span.from_expansion() && ck.expr_adjustments(e).is_empty();
    let manual = |e: &hir::Expr<'_>, t| matches!(ck.expr_ty(e).kind(), ty::Adt(def, args) if def.is_manually_drop() && args.type_at(0) == t);
    let inherent = |e: &hir::Expr<'_>, method: &str| {
        matches!(ck.expr_ty(e).kind(), ty::FnDef(def, _)
           if def.krate == core && !def.is_local() && tcx.item_name(*def).as_str() == method
              && matches!(tcx.assoc_parent(*def),Some((_, DefKind::Impl { of_trait: false }))))
    };
    if body.value.span.from_expansion()
        || !tcx.is_diagnostic_item(rustc_span::sym::assert_macro, assertion.span.ctxt().outer_expn_data().macro_def_id?)
        || op.node != hir::BinOpKind::Ge
        || !matches!((input.kind(),output.kind()), (ty::Param(a),ty::Param(b)) if a.index != b.index)
        || !is_size(left, input)
        || !is_size(right, output)
        || ![call, unwrap, project].into_iter().all(no_changes)
        || !inherent(unwrap, "into_inner")
        || !manual(project, output)
    {
        return None;
    }
    let (kind, wrapped) = if let Some(id) = decl {
        let ExprKind::Field(literal, read) = project.kind else { return None };
        let ExprKind::Struct(_, [field], hir::StructTailExpr::None) = literal.kind else { return None };
        let ty::Adt(u, _) = ck.expr_ty(literal).kind() else { return None };
        if !no_changes(literal)
            || u.did() != id.owner_id.to_def_id()
            || !u.is_union()
            || !u.repr().c()
            || u.repr().packed()
            || u.non_enum_variant().fields.len() != 2
            || read.name == field.ident.name
        {
            return None;
        }
        ("union", field.expr)
    } else {
        let ExprKind::Call(copy, [borrow]) = project.kind else { return None };
        let ExprKind::AddrOf(rustc_ast::BorrowKind::Ref, hir::Mutability::Not, wrapped) = borrow.kind else {
            return None;
        };
        use ty::adjustment::{Adjust, AutoBorrow, AutoBorrowMutability, DerefAdjustKind};
        let reborrow = match ck.expr_adjustments(borrow) {
            [] => true,
            [read, lend] => {
                matches!(read.kind, Adjust::Deref(DerefAdjustKind::Builtin))
                    && matches!(lend.kind, Adjust::Borrow(AutoBorrow::Ref(AutoBorrowMutability::Not)))
                    && read.target == ck.expr_ty(wrapped)
                    && lend.target == ck.expr_ty(borrow)
            }
            _ => false,
        };
        if !no_changes(copy)
            || !matches!(ck.expr_ty(copy).kind(),ty::FnDef(def,_) if is_core(*def,"::mem::transmute_copy"))
            || !reborrow
        {
            return None;
        }
        ("copy", wrapped)
    };
    let ExprKind::Call(new, [arg]) = wrapped.kind else { return None };
    let ExprKind::Path(ref path) = arg.kind else { return None };
    ([new, wrapped, arg].into_iter().all(no_changes)
        && inherent(new, "new")
        && manual(wrapped, input)
        && matches!(ck.qpath_res(path,arg.hir_id),Res::Local(id) if id==binding))
    .then_some((kind, body.value.span))
}

// Rattle's thread::Result assumes a join cannot unwind. A Rust caller
// returning catch_unwind directly uses the alias for its payload shape,
// independently of thread spawning. Report only the resolved pair.
fn compat_return<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: hir::def_id::LocalDefId,
    body: &'tcx hir::Body<'tcx>,
    ck: &TypeckResults<'tcx>,
) -> Option<()> {
    let decl = tcx.hir_node_by_def_id(owner).fn_decl()?;
    let hir::FnRetTy::Return(ret) = decl.output else { return None };
    if ret.span.from_expansion() {
        return None;
    }
    // Rust's DerefMut<Target=[T]> is DerefSliceMut in Rattle. In a
    // slice return position a reborrow can use the coercion directly.
    // Require one concrete local owner and later compare the entire MIR.
    if let ExprKind::Block(block, _) = body.value.kind
        && let Some(tail) = block.expr
        && let ExprKind::MethodCall(_, recv, [], _) = tail.kind
        && !tail.span.from_expansion()
        && !recv.span.from_expansion()
        && let Some(def) = ck.type_dependent_def_id(tail.hir_id)
        && let Some(tr) = tcx.trait_of_assoc(def)
        && Some(tr) == tcx.lang_items().deref_mut_trait()
        && tcx.item_name(def).as_str() == "deref_mut"
        && let ty::Ref(_, owner_ty, m) = *ck.expr_ty(recv).kind()
        && m.is_mut()
        && local_owner(tcx, owner_ty).is_some()
        && owner_ty == ck.node_args(tail.hir_id).type_at(0)
        && let ty::Ref(_, slice, m) = *ck.expr_ty(tail).kind()
        && m.is_mut()
        && matches!(slice.kind(), ty::Slice(_))
    {
        println!("deref_slice_return\t{}", location(tcx, tail.span));
    }
    if let hir::TyKind::OpaqueDef(opaque) = ret.kind
        && tcx.def_kind(owner) == DefKind::AssocFn
        && matches!(tcx.assoc_parent(owner.to_def_id()), Some((_, DefKind::Impl { of_trait: false })))
        && !tcx.effective_visibilities(()).is_reachable(owner)
        && tcx.generics_of(opaque.def_id).count() == 0
        && tcx.opaque_captured_lifetimes(opaque.def_id).is_empty()
    {
        println!("empty_capture\t{}", location(tcx, ret.span));
    }
    let hir::TyKind::Path(hir::QPath::Resolved(None, path)) = ret.kind else { return None };
    let Res::Def(DefKind::TyAlias, alias) = path.res else { return None };
    let std = tcx.lang_items().panic_impl()?.krate;
    if std != alias.krate
        || alias.is_local()
        || tcx.crate_name(std).as_str() != "std"
        || tcx.def_path_str(alias) != "std::thread::Result"
    {
        return None;
    }
    let ExprKind::Block(block, _) = body.value.kind else { return None };
    let tail = block.expr?;
    let ExprKind::Call(func, [_]) = tail.kind else { return None };
    let ExprKind::Path(ref q) = func.kind else { return None };
    let Res::Def(DefKind::Fn, catch) = ck.qpath_res(q, func.hir_id) else { return None };
    if catch.krate == std
        && tcx.def_path_str(catch) == "std::panic::catch_unwind"
        && !tail.span.from_expansion()
        && !func.span.from_expansion()
        && ck.expr_adjustments(tail).is_empty()
    {
        println!("caught_payload\t{}", location(tcx, ret.span));
    }
    Some(())
}

fn discarded_owner<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, stmt: &'tcx hir::LetStmt<'tcx>) -> Option<()> {
    let ascribed = stmt.ty?;
    let value = stmt.init?;
    if !matches!(stmt.pat.kind, hir::PatKind::Wild)
        || ascribed.span.from_expansion()
        || value.span.from_expansion()
        || !ck.expr_adjustments(value).is_empty()
        || ck.node_type(stmt.pat.hir_id) != ck.expr_ty(value)
    {
        return None;
    }
    let ExprKind::Call(callee, [arg]) = value.kind else { return None };
    let ExprKind::Path(ref path) = callee.kind else { return None };
    let Res::Def(DefKind::AssocFn, func) = ck.qpath_res(path, callee.hir_id) else { return None };
    let (parent, DefKind::Impl { of_trait: false }) = tcx.assoc_parent(func)? else { return None };
    let ty::Adt(handle, tyargs) = *ck.expr_ty(arg).kind() else { return None };
    if !handle.is_manually_drop()
        || handle.did().krate != func.krate
        || tcx.item_name(func).as_str() != "into_inner"
        || !matches!(tcx.type_of(parent).instantiate_identity().skip_norm_wip().kind(),ty::Adt(d,_) if *d==handle)
        || tyargs.type_at(0) != ck.expr_ty(value)
        || !ck.expr_adjustments(arg).is_empty()
    {
        return None;
    }
    if let ty::Adt(outer, a) = *ck.expr_ty(value).kind()
        && outer.is_box()
        && let ty::Adt(inner, b) = *a.type_at(0).kind()
        && inner.is_box()
        && matches!(b.type_at(0).kind(), ty::Dynamic(..))
    {
        println!("discarded_owner\t{}", location(tcx, ascribed.span));
    }
    Some(())
}

fn abort_join<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<(&'static str, Span)> {
    use ty::adjustment::{Adjust, PointerCoercion};
    let ExprKind::MethodCall(outer, joined, [fallback], _) = e.kind else { return None };
    let ExprKind::MethodCall(inner, handle, [], _) = joined.kind else { return None };
    if outer.ident.name.as_str() != "unwrap_or_else" || inner.ident.name.as_str() != "join" {
        return None;
    }
    let ty::Adt(h, _) = ck.expr_ty(handle).kind() else { return None };
    let ty::Adt(result, args) = ck.expr_ty(joined).kind() else { return None };
    let std = tcx.lang_items().panic_impl()?.krate;
    let join = ck.type_dependent_def_id(joined.hir_id)?;
    let unwrap = ck.type_dependent_def_id(e.hir_id)?;
    if h.did().is_local()
        || h.did().krate != std
        || join.krate != std
        || tcx.crate_name(std).as_str() != "std"
        || !tcx.is_diagnostic_item(rustc_span::sym::Result, result.did())
        || unwrap.krate != result.did().krate
        || ![join, unwrap]
            .iter()
            .all(|id| matches!(tcx.assoc_parent(*id), Some((_, DefKind::Impl { of_trait: false }))))
        || !ck.expr_adjustments(handle).is_empty()
        || !ck.expr_adjustments(joined).is_empty()
    {
        return None;
    }
    let kind = match tcx.def_path_str(h.did()).as_str() {
        "std::thread::ScopedJoinHandle" => "scoped",
        "std::thread::JoinHandle" => "unscoped",
        _ => return None,
    };
    let ExprKind::Closure(c) = fallback.kind else { return None };
    let b = tcx.hir_body(c.body);
    let [param] = b.params else { return None };
    let hir::PatKind::Binding(hir::BindingMode::NONE, id, _, None) = param.pat.kind else { return None };
    let ExprKind::Call(resume, [payload]) = b.value.kind else { return None };
    let ExprKind::Path(ref path) = payload.kind else { return None };
    let ExprKind::Path(ref func) = resume.kind else { return None };
    let Res::Def(DefKind::Fn, resume_id) = ck.qpath_res(func, resume.hir_id) else { return None };
    if resume_id.krate != std || tcx.def_path_str(resume_id) != "std::panic::resume_unwind"
        || ck.qpath_res(path, payload.hir_id) != Res::Local(id)
        || ck.expr_ty(payload) != args.type_at(1)
        // rustc may insert a Box unsizing step at the call even though
        // std's Result error and resume_unwind's argument are identical.
        || (!ck.expr_adjustments(payload).is_empty()
            && !matches!(ck.expr_adjustments(payload), [a] if matches!(a.kind, Adjust::Pointer(PointerCoercion::Unsize))))
        || [e,joined,handle,fallback,b.value,resume,payload].iter().any(|v|v.span.from_expansion())
    {
        return None;
    }
    Some((kind, payload.span))
}

struct Uses<'a, 'tcx> {
    discover: bool,
    abort_joins: bool,
    forwarding: bool,
    pairs: bool,
    raw_views: bool,
    callbacks: bool,
    identity: Option<&'a mut identity::Graph>,
    ascii: &'a mut Ascii,
    slice_starts: &'a mut std::collections::BTreeMap<String, (usize, Option<Span>)>,
    slice_params: &'a mut slice_params::Capture<'tcx>,
    byte_view: &'a mut byte_view::Capture<'tcx>,
    borrow_input: &'a mut borrow_input::Capture<'tcx>,
    scale: &'a mut scale::Capture,
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    results: &'tcx TypeckResults<'tcx>,
}

// A name match would also select user functions and sized array inputs.
// Use the core crate supplying the From lang diagnostic, the defining
// module and the instantiated generic argument after type checking.
fn slice_layout<'tcx>(tcx: TyCtxt<'tcx>, results: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
    let ExprKind::Call(callee, [_]) = e.kind else { return None };
    let ExprKind::Path(ref path) = callee.kind else { return None };
    if e.span.from_expansion() || callee.span.from_expansion() {
        return None;
    }
    let Res::Def(DefKind::Fn, id) = results.qpath_res(path, callee.hir_id) else { return None };
    if id.is_local()
        || !matches!(tcx.item_name(id), rustc_span::sym::size_of_val | rustc_span::sym::align_of_val)
        || id.krate != tcx.get_diagnostic_item(rustc_span::sym::From)?.krate
        || tcx.item_name(tcx.parent(id)).as_str() != "mem"
        || !tcx.parent(tcx.parent(id)).is_crate_root()
    {
        return None;
    }
    let args = results.node_args(callee.hir_id);
    if args.len() != 1 {
        return None;
    }
    let kind = match args.type_at(0).kind() {
        ty::Slice(_) => "slice",
        ty::Str => "str",
        _ => return None,
    };
    println!(
        "slice_layout\t{}\t{kind}\t{}\t{}",
        tcx.item_name(id),
        location(tcx, callee.span),
        location(tcx, callee.span.shrink_to_hi())
    );
    Some(())
}
// Only erase the wide pointer when its metadata is immediately discarded by
// core's inherent NonNull::cast. Check the actual core crate via the From
// diagnostic item, including for an import alias or a locally shadowed path.
fn slice_start<'tcx>(tcx: TyCtxt<'tcx>, results: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<Span> {
    let ExprKind::MethodCall(seg, recv, [], _) = e.kind else { return None };
    let ExprKind::Call(func, [arg]) = recv.kind else { return None };
    let ExprKind::Path(ref path) = func.kind else { return None };
    let ExprKind::Path(ref local) = arg.kind else { return None };
    let Res::Def(DefKind::AssocFn, method) = results.qpath_res(path, func.hir_id) else { return None };
    let ty::Ref(_, inner, hir::Mutability::Not) = results.expr_ty(arg).kind() else { return None };
    let ty::Adt(nn, args) = results.expr_ty(recv).kind() else { return None };
    let ty::Adt(out, _) = results.expr_ty(e).kind() else { return None };
    let from = tcx.get_diagnostic_item(rustc_span::sym::From)?;
    let cast = results.type_dependent_def_id(e.hir_id)?;
    (seg.ident.name.as_str() == "cast"
        && [e, recv, func, arg].iter().all(|v| !v.span.from_expansion())
        && matches!(results.qpath_res(local, arg.hir_id), Res::Local(_))
        && matches!(inner.kind(), ty::Slice(_))
        && results.expr_adjustments(arg).is_empty()
        && results.expr_adjustments(recv).is_empty()
        && tcx.trait_of_assoc(method) == Some(from)
        && tcx.item_name(method).as_str() == "from"
        && nn.did().krate == from.krate
        && tcx.item_name(nn.did()).as_str() == "NonNull"
        && tcx.item_name(tcx.parent(nn.did())) == rustc_span::sym::non_null
        && nn == out
        && args.len() == 1
        && args.type_at(0) == *inner
        && cast.krate == from.krate
        && matches!(tcx.assoc_parent(cast), Some((_, DefKind::Impl { of_trait: false }))))
    .then_some(func.span)
}
impl<'tcx> Visitor<'tcx> for Uses<'_, 'tcx> {
    fn visit_local(&mut self, local: &'tcx hir::LetStmt<'tcx>) {
        if self.discover {
            discarded_owner(self.tcx, self.results, local);
        }
        intravisit::walk_local(self, local)
    }
    // Patterns resolve separately from expressions. Removing an inherent
    // constant could leave a same-named trait constant as a silent fallback.
    fn visit_pat_expr(&mut self, e: &'tcx hir::PatExpr<'tcx>) {
        if let hir::PatExprKind::Path(q) = &e.kind
            && let Res::Def(DefKind::AssocConst { .. }, id) = self.results.qpath_res(q, e.hir_id)
        {
            if self.discover {
                boolean_value::read(self.tcx, self.results, e.hir_id, id, "pattern");
            }
            if id.is_local()
                && let Some(span) = self.tcx.def_ident_span(id)
            {
                println!("pattern\t{}", location(self.tcx, span));
            }
        }
        intravisit::walk_pat_expr(self, e);
    }
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        // Removing the inline const around a literal choice can change
        // integer inference. Retain the types at both arms and their join,
        // including any adjustment imposed by the surrounding expression.
        if self.forwarding
            && let ExprKind::If(condition, yes, Some(no)) = e.kind
            && let ExprKind::Path(ref path) = condition.kind
            && let Res::Def(DefKind::ConstParam, param) = self.results.qpath_res(path, condition.hir_id)
            && let Some(decl) = self.tcx.def_ident_span(param)
            && self.results.expr_ty(condition).is_bool()
            && !e.span.from_expansion()
        {
            println!(
                "choice_types\t{}\t{}\t{}\t{}\t{}\t{}",
                location(self.tcx, condition.span),
                location(self.tcx, decl),
                self.results.expr_ty(yes),
                self.results.expr_ty(no),
                self.results.expr_ty(e),
                self.results.expr_ty_adjusted(e)
            );
        }
        if self.discover {
            function_address(self.tcx, self.results, e);
            foreign_pointer::inspect(self.tcx, e, self.results);
            linux::operation(self.tcx, self.results, e);
            opaque::conversion(self.tcx, self.results, e);
            owned_variant::inspect(self.tcx, self.results, e);
            promoted::inspect(self.tcx, self.results, e);
            standard::inspect(self.tcx, self.results, e);
            range_index::access(self.tcx, self.results, e);
            owned_item(self.tcx, self.results, e);
            cyclic::discover(self.tcx, self.results, e);
            shared_array::inspect(self.tcx, self.owner, self.results, e);
            byte_machine::inspect(self.tcx, self.owner, self.results, e);
            unix_string(self.tcx, self.results, e);
            erased_callback::inspect(self.tcx, self.results, e);
            fn_storage::inspect(self.tcx, self.results, e);
            bounds::map_projection(self.tcx, self.owner, self.results, e);
            bounds::forwarded_pair(self.tcx, self.owner, self.results, e);
            bounds::projected_call(self.tcx, self.owner, self.results, e);
            precedence::call(self.tcx, self.owner, self.results, e);
            slice_receiver::inspect(self.tcx, self.owner, self.results, e);
            slice_forward::inspect(self.tcx, self.owner, self.results, e);
            bulk::inspect(self.tcx, self.owner, self.results, e);
            raw_fd::inspect(self.tcx, self.owner, self.results, e);
            os_collect::inspect(self.tcx, self.owner, self.results, e);
            enum_views::inspect(self.tcx, self.results, e);
            family::inspect(self.tcx, self.results, e);
            slice_layout(self.tcx, self.results, e);
            box_slice::inspect(self.tcx, self.results, e);
            vec_pointer::inspect(self.tcx, self.owner, self.results, e);
            slice_calls::discover(self.tcx, self.owner, self.results, e);
            initialized::inspect(self.tcx, self.owner, self.results, e);
            initialized::write_copy(self.tcx, self.owner, self.results, e);
            initialized::view(self.tcx, self.owner, self.results, e);
            buffers::inspect(self.tcx, self.results, e);
            byte_steps::inspect(self.tcx, self.results, e);
            slice_ptr::inspect(self.tcx, self.results, e);
            join::inspect(self.tcx, self.results, e);
            drop_slices::inspect(self.tcx, self.results, e);
            once_eq::inspect(self.tcx, self.results, e);
            boolean::conditional(self.tcx, self.owner, self.results, e);
            boolean::expansion(self.tcx, e);
        }
        if self.abort_joins {
            join_payload::storage(self.tcx, self.results, e);
        }
        if self.abort_joins
            && let Some((kind, arg)) = abort_join(self.tcx, self.results, e)
        {
            println!("abort_join\t{kind}\t{}\t{}", location(self.tcx, arg), location(self.tcx, arg.shrink_to_hi()));
        }
        if self.raw_views {
            raw_views::expression(self.tcx, self.results, e);
        }
        if self.callbacks {
            callbacks::expression(self.tcx, self.results, e);
        }
        if e.span.from_expansion() {
            if self.discover {
                cpu::expansion(self.tcx, self.owner, e.span);
            }
            let expansion = e.span.ctxt().outer_expn_data();
            if let Some(id) = expansion.macro_def_id
                && !id.is_local()
                && self.tcx.crate_name(id.krate).as_str() == "core"
            {
                let kind = match self.tcx.def_path_str(id).as_str() {
                    "std::cfg" | "core::cfg" => Some("cfg"),
                    "std::assert" | "core::assert" => Some("assert"),
                    _ => None,
                };
                if let Some(kind) = kind {
                    println!("{kind}\t{}", location(self.tcx, expansion.call_site));
                    if kind == "assert"
                        && let ExprKind::Call(_, [arg]) = e.kind
                        && let ExprKind::Lit(literal) = arg.kind
                        && let rustc_ast::LitKind::Str(text, _) = literal.node
                        && text.as_str().starts_with("assertion failed: ")
                    {
                        println!("panic_text\t{}\t{:?}", location(self.tcx, expansion.call_site), text.as_str());
                    }
                }
            }
        }
        if let ExprKind::Path(ref q) = e.kind
            && let Res::Def(DefKind::ConstParam, id) = self.results.qpath_res(q, e.hir_id)
            && let Some(span) = self.tcx.def_ident_span(id)
        {
            println!("operand\t{}\t{}", location(self.tcx, e.span), location(self.tcx, span));
            if self.discover {
                boolean::operand(self.tcx, self.owner, id);
            }
        }
        if let ExprKind::Path(qpath) = &e.kind
            && let Res::Def(DefKind::Fn, id) = self.results.qpath_res(qpath, e.hir_id)
            && id.is_local()
            && let Some(span) = self.tcx.def_ident_span(id)
        {
            let args = self.results.node_args(e.hir_id);
            let value = if args.len() == 1 {
                args[0]
                    .as_const()
                    .and_then(|c| c.try_to_value())
                    .and_then(|v| v.try_to_scalar().and_then(|s| s.try_to_scalar_int().ok()))
                    .map(|s| s.to_uint(s.size()).to_string())
            } else {
                None
            };
            println!(
                "use\t{}\t{}\t{}",
                location(self.tcx, span),
                location(self.tcx, e.span),
                value.as_deref().unwrap_or("?")
            );
        }
        let tcx = self.tcx;
        // A file may be compiled as two modules with different imports.
        // Count every occurrence, also the ones that fail the type checks.
        if let ExprKind::MethodCall(seg, recv, [], _) = e.kind
            && seg.ident.name.as_str() == "cast"
            && let ExprKind::Call(func, [_]) = recv.kind
            && !func.span.from_expansion()
        {
            let site = self.slice_starts.entry(location(tcx, func.span)).or_default();
            site.0 += 1;
            site.1 = site.1.or_else(|| slice_start(tcx, self.results, e));
        }
        let id = match e.kind {
            ExprKind::Path(ref q) => self.results.qpath_res(q, e.hir_id).opt_def_id(),
            ExprKind::MethodCall(..) => self.results.type_dependent_def_id(e.hir_id),
            _ => None,
        };
        if self.discover {
            self.slice_params.inspect(tcx, self.results, e, id);
            self.byte_view.inspect(tcx, self.results, e, id);
            self.borrow_input.inspect(tcx, self.results, e);
            if let Some(method) = id
                && tcx.def_kind(method) == DefKind::AssocFn
                && tcx.item_name(method).as_str() == "last_os_error"
                && tcx.trait_of_assoc(method).is_none()
                && !method.is_local()
                && tcx.lang_items().panic_impl().is_some_and(|i| i.krate == method.krate)
                && tcx.crate_name(method.krate).as_str() == "std"
            {
                if tcx.def_path_str(method) == "std::io::error::<impl std::io::Error>::last_os_error"
                    && let hir::Node::Expr(parent) = tcx.parent_hir_node(e.hir_id)
                    && let ExprKind::Call(callee, []) = parent.kind
                    && matches!(e.kind, ExprKind::Path(_))
                    && callee.hir_id == e.hir_id
                    && self.results.expr_adjustments(e).is_empty()
                    && !e.span.from_expansion()
                    && !parent.span.from_expansion()
                {
                    println!("errno_site\t{}\t{}", location(tcx, e.span), location(tcx, e.span.shrink_to_hi()));
                } else {
                    println!("errno_block\t{}", location(tcx, e.span));
                }
            }
        }
        if self.discover
            && let Some(def) = id
        {
            prefix_kind(tcx, self.results, e, def);
            initialized::method(tcx, self.owner, self.results, e, def);
            boolean::usage(tcx, self.results, e, def);
            boolean_value::read(tcx, self.results, e.hir_id, def, "expression");
            self.scale.inspect(tcx, self.results, e, def);
        }
        if self.forwarding {
            extend::flow(tcx, self.owner, self.results, e);
            if let Some(def) = id {
                forward::usage(tcx, self.owner, self.results, e, def);
            }
        }
        if self.pairs
            && let ExprKind::MethodCall(seg, _, [], _) = e.kind
            && seg.ident.name.as_str() == "collect"
            && let Some(def) = id
            && tcx.trait_of_assoc(def).is_some_and(|t| Some(t) == tcx.lang_items().iterator_trait())
            && let ty::Adt(v, args) = self.results.expr_ty(e).kind()
            && tcx.is_diagnostic_item(rustc_span::Symbol::intern("Vec"), v.did())
        {
            println!("vector_collect\t{}\t{}", location(tcx, seg.ident.span), args.type_at(0));
        }
        if self.pairs
            && let ExprKind::MethodCall(seg, _, _, _) = e.kind
            && seg.ident.name.as_str() == "flat_map"
            && let Some(def) = id
            && tcx.trait_of_assoc(def).is_some_and(|t| Some(t) == tcx.lang_items().iterator_trait())
        {
            println!("iterator_flat_map\t{}", location(tcx, seg.ident.span));
        }
        if let Some(def) = id {
            if let Some(graph) = self.identity.as_deref_mut() {
                graph.usage(tcx, self.owner, def, self.results.node_args(e.hir_id), e.span);
            } else if identity::root(tcx, def) {
                println!("identity_root");
            }
        }
        if let Some(def) = id
            && tcx.def_kind(def) == DefKind::AssocFn
            && let Some(parent) = tcx.trait_of_assoc(def)
            && (Some(parent) == tcx.lang_items().deref_trait() || Some(parent) == tcx.lang_items().deref_mut_trait())
        {
            let args = self.results.node_args(e.hir_id);
            if let Some(owner) = local_owner(tcx, args.type_at(0)) {
                println!("deref_call\t{owner}\t{}", location(tcx, e.span));
            }
        }
        if let Some(def) = id
            && tcx.def_kind(def) == DefKind::AssocFn
            && tcx.item_name(def).as_str() == "as_ref"
        {
            let standard = tcx.trait_of_assoc(def).is_some_and(|t| tcx.is_diagnostic_item(rustc_span::sym::AsRef, t));
            if let ExprKind::MethodCall(_, recv, [], _) = e.kind
                && let Some(owner) = view_owner(tcx, self.results.expr_ty_adjusted(recv).peel_refs())
            {
                let kind = if standard {
                    "standard"
                } else if tcx.trait_of_assoc(def).is_none() {
                    "inherent"
                } else {
                    "other"
                };
                let target = match self.results.expr_ty(e).kind() {
                    ty::Ref(_, ty, hir::Mutability::Not) => view_target(tcx, *ty),
                    _ => None,
                };
                let target = target.as_deref().unwrap_or("other");
                println!("view_call\t{owner}\t{kind}\t{target}");
            } else if standard
                && let Some(owner) = view_owner(tcx, self.results.node_args(e.hir_id).type_at(0).peel_refs())
            {
                println!("view_call\t{owner}\texplicit\tother");
            }
        }
        // A method on &&str can resolve to a different trait than the
        // identically spelled one on &str. Only report calls to an inherent
        // method on an actual str or a shared local nominal type.
        if let ExprKind::MethodCall(seg, recv, [], _) = e.kind
            && seg.ident.name.as_str() == "as_bytes"
            && !seg.ident.span.from_expansion()
            && let Some(def) = id
            && let Some((_, DefKind::Impl { of_trait: false })) = tcx.assoc_parent(def)
            && self.results.node_args(e.hir_id).is_empty()
            && let ty::Ref(_, element, hir::Mutability::Not) = self.results.expr_ty(e).kind()
            && matches!(element.kind(), ty::Slice(b) if *b == tcx.types.u8)
            && let ty::Ref(_, target, hir::Mutability::Not) = self.results.expr_ty_adjusted(recv).kind()
        {
            let owner = match target.kind() {
                ty::Str if tcx.crate_name(def.krate).as_str() == "core" => Some("str"),
                ty::Adt(adt, args)
                    if adt.did().is_local()
                        && args.is_empty()
                        && def.is_local()
                        && self.results.expr_ty(recv).peel_refs() == *target =>
                {
                    Some("local")
                }
                _ => None,
            };
            if let Some(owner) = owner {
                println!("byte_view\t{}\t{owner}\t{:?}", location(tcx, seg.ident.span), tcx.def_path_hash(def));
            }
        }
        if let ExprKind::Binary(op, a, b) = e.kind
            && matches!(op.node, hir::BinOpKind::Eq | hir::BinOpKind::Ne)
            && let Some((key, "bare")) = equality(tcx, self.results.expr_ty(a), self.results.expr_ty(b))
        {
            let operand = if key.starts_with("lhs\t") { a } else { b };
            println!(
                "eq_operand\t{key}\t{}\t{}",
                location(tcx, operand.span),
                location(tcx, operand.span.shrink_to_hi())
            );
        }
        if let Some(def) = id
            && tcx.def_kind(def) == DefKind::AssocFn
            && let Some(parent) = tcx.trait_of_assoc(def)
            && Some(parent) == tcx.lang_items().eq_trait()
        {
            let args = self.results.node_args(e.hir_id);
            if args.len() == 2
                && let Some((key, "bare")) = equality(tcx, args.type_at(0), args.type_at(1))
            {
                println!("eq_explicit\t{key}\t{}", location(tcx, e.span));
            }
        }
        if let ExprKind::MethodCall(seg, ..) = e.kind
            && seg.ident.name.as_str() == "is_ascii"
            && !e.span.from_expansion()
        {
            *self.ascii.counts.entry(location(tcx, e.span)).or_default() += 1;
        }
        if let Some(def) = id {
            if let Some(local) = def.as_local()
                && tcx.def_kind(def) == DefKind::AssocFn
                && tcx.is_const_fn(def)
            {
                let safe =
                    matches!(e.kind, ExprKind::MethodCall(..)) && matches!(tcx.def_kind(self.owner), DefKind::Const);
                *self.ascii.methods.entry(local).or_insert(true) &= safe;
            }
            if let ExprKind::MethodCall(seg, recv, [], _) = e.kind
                && seg.ident.name.as_str() == "is_ascii"
                && !e.span.from_expansion()
                && !recv.span.from_expansion()
                && !def.is_local()
                && tcx.crate_name(def.krate).as_str() == "core"
                && tcx.def_kind(def) == DefKind::AssocFn
                && matches!(tcx.assoc_parent(def), Some((_, DefKind::Impl { of_trait: false })))
                && let ty::Ref(_, inner, hir::Mutability::Not) = self.results.expr_ty(recv).kind()
                && matches!(inner.kind(), ty::Slice(t) if *t == tcx.types.u8)
                && self.results.expr_ty_adjusted(recv) == self.results.expr_ty(recv)
            {
                self.ascii.sites.push((self.owner, e.span));
            }
        }
        if let Some(id) = id
            && id.is_local()
            && matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn | DefKind::AssocConst { .. })
            && let Some(span) = tcx.def_ident_span(id)
        {
            if let ExprKind::Path(_) = e.kind
                && matches!(tcx.def_kind(id), DefKind::AssocFn | DefKind::AssocConst { .. })
                && let Some(parent) = tcx.trait_of_assoc(id)
                && let Some(decl) = tcx.def_ident_span(parent)
            {
                let kind = if tcx.def_kind(id) == DefKind::AssocFn { "method" } else { "constant" };
                println!(
                    "associated\t{kind}\t{}\t{}\t{}\t{}",
                    location(tcx, decl),
                    location(tcx, span),
                    location(tcx, e.span),
                    location(tcx, e.span.shrink_to_hi()),
                );
            }
            let args = self.results.node_args(e.hir_id);
            let mut constants = args.iter().filter_map(|a| a.as_const());
            if let Some(c) = constants.next() {
                let kind = if constants.next().is_some() {
                    "?".into()
                } else if let ConstKind::Param(p) = c.kind() {
                    format!("@{}", p.name)
                } else {
                    c.try_to_value()
                        .and_then(|v| v.try_to_scalar().and_then(|s| s.try_to_scalar_int().ok()))
                        .map(|s| s.to_uint(s.size()).to_string())
                        .unwrap_or("?".into())
                };
                if matches!(tcx.def_kind(id), DefKind::AssocConst { .. }) {
                    println!(
                        "read\t{}\t{}\t{}\t{}",
                        location(tcx, span),
                        location(tcx, e.span),
                        location(tcx, e.span.shrink_to_hi()),
                        kind
                    );
                }
                println!(
                    "edge\t{}\t{}\t{}",
                    location(tcx, span),
                    tcx.def_ident_span(self.owner).map(|s| location(tcx, s)).unwrap_or_default(),
                    kind
                );
            }
        }
        // A chain may occur once per expansion of a macro argument.
        // Only expose a source-written intermediate *const parameter when
        // rustc inferred exactly the original mutable pointer's pointee.
        if let ExprKind::Cast(mid, _) = e.kind
            && let ExprKind::Cast(src, annotation) = mid.kind
            && !annotation.span.from_expansion()
            && let ty::RawPtr(from, hir::Mutability::Mut) = self.results.expr_ty(src).kind()
            && let ty::RawPtr(to, hir::Mutability::Not) = self.results.expr_ty(mid).kind()
            && matches!(self.results.expr_ty(e).kind(), ty::RawPtr(_, hir::Mutability::Not))
            && from == to
            && let ty::Param(param) = from.kind()
        {
            println!(
                "intermediate\t{}\t{}\t{}",
                location(tcx, annotation.span),
                location(tcx, annotation.span.shrink_to_hi()),
                param.name
            );
        }
        // Only direct calls with no pointee conversion are eligible.
        if let ExprKind::Call(func, args) = e.kind
            && let ExprKind::Path(ref q) = func.kind
            && let Res::Def(DefKind::Fn, id) = self.results.qpath_res(q, func.hir_id)
        {
            let slice_eq = !id.is_local()
                && args.len() == 2
                && tcx.item_name(id).as_str() == "eq"
                && tcx.crate_name(id.krate).as_str() == "core"
                && matches!(tcx.def_path_str(id).as_str(), "std::ptr::eq" | "core::ptr::eq")
                && args.iter().all(|arg| {
                    let ty::Ref(_, inner, hir::Mutability::Not) = self.results.expr_ty(arg).kind() else {return false;};
                    matches!(inner.kind(), ty::Slice(_))
                        && matches!(self.results.expr_ty_adjusted(arg).kind(), ty::RawPtr(p, hir::Mutability::Not) if p == inner)
                });
            if slice_eq {
                println!("slice_eq\t{}\t{}", location(tcx, func.span), location(tcx, func.span.shrink_to_hi()));
            } else {
                for arg in args {
                    if let ty::Ref(_, inner, hir::Mutability::Not) = self.results.expr_ty(arg).kind()
                        && let ty::RawPtr(p, hir::Mutability::Not) = self.results.expr_ty_adjusted(arg).kind()
                        && inner == p
                        && matches!(inner.kind(), ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_))
                        && !arg.span.from_expansion()
                    {
                        println!("raw\t{}\t{}", location(tcx, arg.span), location(tcx, arg.span.shrink_to_hi()));
                    }
                }
            }
        }
        intravisit::walk_expr(self, e);
    }
}

// Report the compiler's actual string constants. Only give a rewrite
// candidate to a direct call of core's checked decoder on a local byte array.
struct Strings(Vec<String>);
impl Callbacks for Strings {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        for owner in tcx.hir_body_owners() {
            if !matches!(tcx.def_kind(owner), DefKind::Const) {
                continue;
            }
            let Some(span) = tcx.def_ident_span(owner) else { continue };
            let def = owner.to_def_id();
            let id = format!("{:?}", tcx.def_path_hash(def));
            println!("constant\t{id}\t{}", location(tcx, span));
            let ty = tcx.type_of(owner).instantiate_identity().skip_norm_wip();
            if tcx.generics_of(owner).count() != 0
                || !matches!(ty.kind(),
                    ty::Ref(_, ty, hir::Mutability::Not) if ty.is_str())
            {
                continue;
            }
            let expr = tcx.hir_body_owned_by(owner).value;
            if !self.0.is_empty() {
                // Re-check the edited constants by identity, even after spans move.
                if !self.0.contains(&id) {
                    continue;
                }
            } else if let ExprKind::Match(scrutinee, ..) = expr.kind
                && let ExprKind::Call(callee, [arg]) = scrutinee.kind
                && let ExprKind::Path(ref path) = callee.kind
                && let ExprKind::AddrOf(rustc_ast::BorrowKind::Ref, hir::Mutability::Not, data) = arg.kind
                && let ExprKind::Path(ref source) = data.kind
                && ![span, expr.span, scrutinee.span, callee.span, arg.span, data.span]
                    .into_iter()
                    .any(Span::from_expansion)
            {
                let types = tcx.typeck(owner);
                if let Res::Def(DefKind::Fn, f) = types.qpath_res(path, callee.hir_id)
                    && !f.is_local()
                    && tcx.is_diagnostic_item(rustc_span::sym::str_from_utf8, f)
                    && let Res::Def(DefKind::Const, table) = types.qpath_res(source, data.hir_id)
                    && table.is_local()
                    && matches!(types.expr_ty(data).kind(), ty::Array(element, _) if *element == tcx.types.u8)
                {
                    println!("decode\t{id}\t{}\t{}", location(tcx, callee.span), location(tcx, data.span));
                } else {
                    continue;
                }
            } else {
                continue;
            }
            // Use the type checker's value tree. Never read a compiler
            // allocation as unchecked bytes or guess a string's layout.
            let cid = rustc_middle::mir::interpret::GlobalId { instance: ty::Instance::mono(tcx, def), promoted: None };
            if let Ok(Ok(value)) = tcx.const_eval_global_id_for_typeck(ty::TypingEnv::fully_monomorphized(), cid, span)
                && let Some(bytes) = (ty::Value { ty, valtree: value }).try_to_raw_bytes(tcx)
                && let Ok(s) = std::str::from_utf8(bytes)
            {
                println!("string\t{id}\t{s:?}");
            }
        }
        println!("strings-complete");
        Compilation::Stop
    }
}

struct Inspect {
    discover: bool,
    abort_joins: bool,
    forwarding: bool,
    pairs: bool,
    identity: Option<String>,
    callbacks: bool,
    raw_views: bool,
}
impl Callbacks for Inspect {
    fn config(&mut self, c: &mut Config) {
        if self.forwarding {
            Inputs.config(c);
        }
    }

    fn after_analysis<'tcx>(&mut self, compiler: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        if self.discover {
            UnionMoves.after_analysis(compiler, tcx);
            storage::Inspect.after_analysis(compiler, tcx);
            vectors::inspect(tcx);
            system::inspect(tcx);
            process_inputs::inspect(tcx);
            linux::imports(tcx);
            process::inspect(tcx);
            command::inspect(tcx);
            opaque::inspect(tcx);
            slice_ptr::types(tcx);
            word_cursor::discover(tcx);
            vec_mut::discover(tcx);
            local_impl::discover(tcx);
            predicate::inspect(tcx);
            ref_delegates::discover(tcx);
            tcx.hir_visit_all_item_likes_in_crate(&mut SliceBounds(tcx));
            tcx.hir_visit_all_item_likes_in_crate(&mut bounds::Iterators(tcx));
        }
        if self.forwarding {
            LocationInputs.after_analysis(compiler, tcx);
            tcx.hir_visit_all_item_likes_in_crate(&mut forward::Bounds(tcx));
        }
        let mut identity = self.identity.as_deref().map(identity::Graph::new);
        for item in tcx.hir_free_items() {
            let id = item.owner_id.to_def_id();
            if self.discover {
                projection::declaration(tcx, id);
                assoc_cycle::discover(tcx, id);
                precedence::parents(tcx, id);
            }
            if self.discover && matches!(tcx.def_kind(id), DefKind::TyAlias | DefKind::Use) {
                let item = tcx.hir_item(item);
                legacy_types(tcx, item);
                if let hir::ItemKind::Use(tree) = item.kind
                    && let Some(Res::Def(DefKind::Enum, def)) = tree.prefix.res.type_ns
                    && path_prefix(tcx, def)
                {
                    println!(
                        "prefix_import\t{}\t{}",
                        location(tcx, item.span),
                        location(tcx, item.span.shrink_to_hi())
                    );
                }
            }
            if self.discover && tcx.def_kind(id) == DefKind::Union {
                overlap::candidate(tcx, id);
                if packed::exported_union(tcx, tcx.adt_def(id)) {
                    println!("packed_candidate");
                }
            }
            if self.discover && tcx.def_kind(id) == DefKind::Struct {
                borrowed::candidate(tcx, id);
                named_view::candidate(tcx, id);
                slice_owner::candidate(tcx, id);
                let repr = tcx.adt_def(id).repr();
                if repr.pack.is_some() {
                    println!("packed_candidate");
                }
            }
            if self.raw_views {
                raw_views::declaration(tcx, id);
            }
            if self.callbacks {
                callbacks::declaration(tcx, id);
            }
            if let DefKind::Impl { of_trait: true } = tcx.def_kind(id) {
                // One source header may be included in several modules, or
                // name unrelated traits through different imports.
                let site = location(tcx, tcx.def_span(id));
                if self.discover {
                    derive::callback_debug(tcx, id);
                    boolean::declaration(tcx, id);
                    defaults::declaration(tcx, id);
                    bounds::implied_projection(tcx, id);
                    cow_owner::inspect(tcx, id);
                    whole_receiver::candidate(tcx, id);
                    if !range_index::discover(tcx, id) && slice_output::candidate(tcx, id) {
                        println!("slice_output_candidate");
                    }
                }
                if self.forwarding || self.discover {
                    forward::declaration(tcx, id);
                }
                println!("trait_impl\t{site}");
                let tr = tcx.impl_trait_ref(id).skip_binder();
                if tcx.is_diagnostic_item(rustc_span::sym::AsRef, tr.def_id)
                    && let Some(owner) = view_owner(tcx, tr.self_ty())
                {
                    // Type checking erases regions at calls. Require a
                    // static object lifetime at the implementation itself.
                    let target = match tr.args.type_at(1).kind() {
                        ty::Dynamic(_, lifetime) if lifetime.is_static() => view_target(tcx, tr.args.type_at(1)),
                        _ => None,
                    };
                    println!("view_impl\t{owner}\t{site}\t{}", target.as_deref().unwrap_or("other"));
                }
                if let Some(owner) = local_owner(tcx, tr.self_ty()) {
                    if Some(tr.def_id) == tcx.lang_items().deref_trait()
                        && let Some(target) = tcx
                            .associated_items(id)
                            .in_definition_order()
                            .find(|a| tcx.def_kind(a.def_id) == DefKind::AssocTy)
                        && let Some(form) =
                            deref_form(tcx, tcx.type_of(target.def_id).instantiate_identity().skip_norm_wip())
                    {
                        println!("borrow_deref\t{owner}\t{site}\t{form}");
                    } else if Some(tr.def_id) == tcx.lang_items().deref_mut_trait() {
                        println!("deref_mut\t{owner}\t{site}");
                    }
                }
            }
            if let DefKind::Impl { of_trait: true } = tcx.def_kind(id)
                && let tr = tcx.impl_trait_ref(id).skip_binder()
                && Some(tr.def_id) == tcx.lang_items().eq_trait()
                && let Some((key, mode)) = equality(tcx, tr.self_ty(), tr.args.type_at(1))
            {
                println!("eq_impl\t{key}\t{mode}\t{}", location(tcx, tcx.def_span(id)));
                if let Some((call, source)) =
                    equality::delegate(tcx, id, !matches!(tr.self_ty().kind(), ty::Adt(..)), mode == "borrowed")
                {
                    println!("eq_delegate\t{key}\t{mode}\t{call}\t{source}");
                }
            }
            if let Some(graph) = &mut identity
                && let DefKind::Impl { of_trait: true } = tcx.def_kind(id)
            {
                for item in tcx.associated_items(id).in_definition_order() {
                    if let Some(decl) = item.trait_item_def_id() {
                        graph.bind(tcx, decl, item.def_id);
                    }
                }
            }
            if let DefKind::Impl { of_trait: true } = tcx.def_kind(id)
                && let parent = tcx.impl_trait_ref(id).skip_binder().def_id
                && parent.is_local()
                && let Some(decl) = tcx.def_ident_span(parent)
            {
                println!("implementation\t{}\t{}", location(tcx, decl), location(tcx, tcx.def_span(id)));
                for item in tcx.associated_items(id).in_definition_order() {
                    if let Some(decl) = item.trait_item_def_id()
                        && let (Some(d), Some(i)) = (tcx.def_ident_span(decl), tcx.def_ident_span(item.def_id))
                    {
                        if self.discover {
                            bounds::method(tcx, id, tcx.impl_trait_ref(id).skip_binder(), decl, item.def_id);
                        }
                        println!("implements\t{}\t{}", location(tcx, d), location(tcx, i));
                    }
                }
            }
        }
        let mut ascii = Ascii::default();
        let mut slice_starts = std::collections::BTreeMap::new();
        let mut slice_params = slice_params::Capture::default();
        let mut byte_view = byte_view::Capture::default();
        let mut borrow_input = borrow_input::Capture::default();
        let mut scale = scale::Capture::default();
        if self.discover {
            scalar_values::inspect(tcx);
            array_projection::inspect(tcx);
            shared_callback::inspect(tcx);
            layout_queries::inspect(tcx);
            for owner in tcx.hir_body_owners() {
                slice_params.register(tcx, owner);
                byte_view.register(tcx, owner);
                borrow_input.register(tcx, owner);
                scale.register(tcx, owner);
                integer_defaults::candidate(tcx, owner);
                whole_receiver::c_string_candidate(tcx, owner.to_def_id());
                cpu::attributes(tcx, owner);
                query_ref::inspect(tcx, owner);
                if tcx.def_kind(owner) == DefKind::Closure {
                    let _ = closure_fields::inspect(tcx, owner);
                    let _ = closure_index::inspect(tcx, owner, true);
                }
            }
        }
        for owner in tcx.hir_body_owners() {
            if matches!(tcx.def_kind(owner), DefKind::Fn | DefKind::AssocFn | DefKind::AssocConst { .. })
                && let Some(span) = tcx.def_ident_span(owner)
            {
                println!("def\t{}", location(tcx, span));
            }
            if tcx.effective_visibilities(()).is_reachable(owner)
                && let Some(span) = tcx.def_ident_span(owner)
            {
                println!("export\t{}", location(tcx, span));
            }
            let body = tcx.hir_body_owned_by(owner);
            if self.discover && matches!(tcx.def_kind(owner), DefKind::AssocConst { .. }) {
                let _ = boolean_value::declaration(tcx, owner.to_def_id(), body.value);
            }
            if self.abort_joins && matches!(tcx.def_kind(owner), DefKind::Fn | DefKind::AssocFn) {
                join_payload::result(tcx, owner, body, tcx.typeck(owner));
            }
            if self.discover && matches!(tcx.def_kind(owner), DefKind::Fn | DefKind::AssocFn) {
                if tcx.def_kind(owner) == DefKind::AssocFn {
                    let _ = slice_calls::export(tcx, owner);
                }
                compat_return(tcx, owner, body, tcx.typeck(owner));
            }
            let mut visitor = Uses {
                discover: self.discover,
                abort_joins: self.abort_joins,
                forwarding: self.forwarding,
                pairs: self.pairs,
                raw_views: self.raw_views,
                callbacks: self.callbacks,
                identity: identity.as_mut(),
                tcx,
                owner,
                results: tcx.typeck(owner),
                ascii: &mut ascii,
                slice_starts: &mut slice_starts,
                slice_params: &mut slice_params,
                byte_view: &mut byte_view,
                borrow_input: &mut borrow_input,
                scale: &mut scale,
            };
            visitor.visit_expr(body.value);
        }
        if let Some(graph) = identity {
            graph.finish(tcx);
        }
        ascii.finish(tcx);
        slice_params.finish(tcx);
        byte_view.finish(tcx);
        borrow_input.finish(tcx);
        scale.finish(tcx);
        for (loc, (count, span)) in slice_starts {
            if let Some(span) = span {
                for _ in 0..count {
                    println!("slice_start\t{loc}\t{}", location(tcx, span.shrink_to_hi()));
                }
            }
        }
        Compilation::Stop
    }
}
// Accept an immediate return of an owned field only when the siblings are
// dropped in declaration order with no intervening call or other cleanup.
// Inspect drop-elaborated MIR with optimizations disabled: inlining or dead
// code elimination must not make an earlier side effect disappear.
mod tail_fields {
    use super::*;
    use rustc_middle::mir::{self, Operand, ProjectionElem, Rvalue, StatementKind as S, TerminatorKind as T};

    // A move can also feed a call in the middle of a function. Consuming
    // the whole owner at that point requires two extra facts: the other
    // fields are all Copy, and nothing else can observe its storage.
    // A fresh local may have preceding, by-value field reads, but no
    // borrows, raw addresses, other partial moves or later uses.
    fn fresh_owner<'tcx>(body: &mir::Body<'tcx>, local: mir::Local, take: mir::Location) -> bool {
        use mir::visit::{
            MutatingUseContext as Mut, NonMutatingUseContext as Read, NonUseContext as Marker, PlaceContext as Use,
            Visitor,
        };

        struct Check {
            local: mir::Local,
            take: mir::Location,
            valid: bool,
            writes: usize,
            moves: usize,
        }
        impl<'tcx> Visitor<'tcx> for Check {
            fn visit_place(&mut self, place: &mir::Place<'tcx>, usage: Use, at: mir::Location) {
                if place.local != self.local {
                    self.super_place(place, usage, at);
                    return;
                }
                match (usage, place.projection.as_slice()) {
                    (Use::NonUse(Marker::VarDebugInfo), _) => {}
                    (Use::MutatingUse(Mut::Call | Mut::Store), []) => self.writes += 1,
                    (Use::NonMutatingUse(Read::Move), [ProjectionElem::Field(..)]) if at == self.take => {
                        self.moves += 1
                    }
                    (Use::NonMutatingUse(Read::Copy), [ProjectionElem::Field(..)])
                        if at.block == self.take.block && at.statement_index < self.take.statement_index => {}
                    _ => self.valid = false,
                }
            }
            fn visit_local(&mut self, local: mir::Local, usage: Use, _: mir::Location) {
                if local == self.local
                    && !matches!(usage, Use::NonUse(Marker::StorageLive | Marker::StorageDead | Marker::VarDebugInfo))
                {
                    self.valid = false;
                }
            }
        }
        let mut check = Check { local, take, valid: true, writes: 0, moves: 0 };
        check.visit_body(body);
        check.valid && check.writes == 1 && check.moves == 1
    }

    fn tail<'tcx>(
        body: &mir::Body<'tcx>,
        mut bb: mir::BasicBlock,
        mut start: usize,
        parent: mir::Local,
        mut value: mir::Local,
        drops: &[rustc_abi::FieldIdx],
    ) -> bool {
        let mut next = drops.iter();
        let named = |local| {
            body.var_debug_info.iter().any(|v| matches!(v.value,mir::VarDebugInfoContents::Place(p) if p.local==local))
        };
        let mut flag = None;
        let mut dropping = false;
        let mut seen = std::collections::HashSet::new();
        while seen.insert(bb) {
            let block = &body.basic_blocks[bb];
            if start >= 2
                && let S::Assign(a) = &block.statements[start - 2].kind
                && let (Some(local), Rvalue::Use(Operand::Constant(c), _)) = (a.0.as_local(), &a.1)
                && c.const_.try_to_bool() == Some(false)
                && !named(local)
            {
                flag = Some(local);
            }
            for s in &block.statements[start..] {
                match &s.kind {
                    S::StorageLive(_) | S::StorageDead(_) | S::Nop => {}
                    S::Assign(a) if !dropping && value != mir::RETURN_PLACE => {
                        let Some(out) = a.0.as_local() else { return false };
                        if out == parent || Some(out) == flag || named(out) {
                            return false;
                        }
                        match &a.1 {
                            Rvalue::Use(Operand::Copy(place), _)
                                if place.as_local().is_some() && place.local != parent && out != value => {}
                            Rvalue::Use(Operand::Move(place), _) if place.as_local() == Some(value) => value = out,
                            Rvalue::Aggregate(_, args) => {
                                let mut moved = false;
                                for arg in args {
                                    match arg {
                                        Operand::Move(p) if p.as_local() == Some(value) => moved = true,
                                        Operand::Copy(p) | Operand::Move(p)
                                            if p.as_local().is_some() && p.local != parent => {}
                                        _ => return false,
                                    }
                                }
                                if !moved {
                                    return false;
                                }
                                value = out;
                            }
                            _ => return false,
                        }
                    }
                    // A compiler drop flag may be cleared after cleanup.
                    S::Assign(a)
                        if dropping
                            && flag.is_some()
                            && a.0.as_local() == flag
                            && matches!(&a.1,Rvalue::Use(Operand::Constant(c),_) if c.const_.try_to_bool()==Some(false)) =>
                        {}
                    _ => return false,
                }
            }
            start = 0;
            match &block.terminator().kind {
                T::Goto { target } => bb = *target,
                T::SwitchInt { discr: Operand::Copy(p), targets }
                    if flag.is_some() && p.as_local() == flag && value == mir::RETURN_PLACE =>
                {
                    bb = targets.target_for_value(0)
                }
                T::Drop { place, target, .. } if value == mir::RETURN_PLACE && place.local == parent => {
                    let [ProjectionElem::Field(index, _)] = place.projection.as_slice() else { return false };
                    if next.next() != Some(index) {
                        return false;
                    }
                    dropping = true;
                    bb = *target
                }
                T::Return => return value == mir::RETURN_PLACE && dropping && next.next().is_none(),
                _ => return false,
            }
        }
        false
    }

    pub(super) struct Inspect;
    impl Callbacks for Inspect {
        fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
            for owner in tcx.hir_body_owners() {
                if !matches!(tcx.def_kind(owner), DefKind::Fn | DefKind::AssocFn) {
                    continue;
                }
                let body = tcx.optimized_mir(owner.to_def_id());
                for (bb, data) in body.basic_blocks.iter_enumerated() {
                    if data.is_cleanup {
                        continue;
                    }
                    for (i, s) in data.statements.iter().enumerate() {
                        let S::Assign(a) = &s.kind else { continue };
                        let (Some(dest), Rvalue::Use(Operand::Move(place), _)) = (a.0.as_local(), &a.1) else {
                            continue;
                        };
                        let [ProjectionElem::Field(index, _)] = place.projection.as_slice() else { continue };
                        let ty::Adt(adt, args) = body.local_decls[place.local].ty.kind() else { continue };
                        let id = adt.did();
                        let span = s.source_info.span;
                        if id.is_local()
                            || !adt.is_struct()
                            || adt.has_dtor(tcx)
                            || !tcx.parent(id).is_crate_root()
                            || span.from_expansion()
                            || !tcx.visibility(id).is_public()
                        {
                            continue;
                        }
                        let fields = &adt.non_enum_variant().fields;
                        let field = &fields[*index];
                        if !field.vis.is_public() || !fields.iter().any(|f| !f.vis.is_public()) {
                            continue;
                        }
                        let env = body.typing_env(tcx);
                        let drops = fields
                            .iter_enumerated()
                            .filter_map(|(j, f)| {
                                (j != *index && f.ty(tcx, args).skip_norm_wip().needs_drop(tcx, env)).then_some(j)
                            })
                            .collect::<Vec<_>>();
                        let only_owner = drops.is_empty()
                            && !adt.repr().packed()
                            && field.ty(tcx, args).skip_norm_wip().needs_drop(tcx, env)
                            && fields.iter_enumerated().all(|(j, f)| {
                                j == *index || tcx.type_is_copy_modulo_regions(env, f.ty(tcx, args).skip_norm_wip())
                            })
                            && fresh_owner(body, place.local, mir::Location { block: bb, statement_index: i });
                        if only_owner || !drops.is_empty() && tail(body, bb, i + 1, place.local, dest, &drops) {
                            println!(
                                "extract\t{}\t{}\t{}\t{}\t{}\t{}",
                                location(tcx, span),
                                location(tcx, span.shrink_to_hi()),
                                tcx.crate_name(id.krate),
                                tcx.item_name(id),
                                field.name,
                                drops.iter().map(|j| fields[*j].name.to_string()).collect::<Vec<_>>().join(",")
                            );
                        }
                    }
                }
            }
            Compilation::Stop
        }
    }
}

// Compare actual definition paths, never the shortest visible re-export.
// Even -Ztrim-diagnostic-paths=no permits "std::rt::panic_fmt" as an
// alternative spelling of "core::panicking::panic_fmt".
struct QualifiedMir {
    control: Option<binding_expansion::Control>,
    moved_modules: bool,
}
impl Callbacks for QualifiedMir {
    fn config(&mut self, c: &mut Config) {
        if let Some(v) = self.control.take() {
            c.file_loader = Some(Box::new(v));
        }
    }
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        if self.moved_modules {
            for id in tcx.hir_free_items() {
                // A literal in a transcriber has a macro context. Keep
                // that provenance in the call and definition columns,
                // then use its unexpanded coordinates for the token.
                let item = tcx.hir_item(id);
                if let hir::ItemKind::Mod(name, body) = item.kind
                    && item.span.from_expansion()
                    && !body.spans.inner_span.from_expansion()
                {
                    let ex = item.span.ctxt().outer_expn_data();
                    if let Some(def) = ex.macro_def_id
                        && def.is_local()
                        && !ex.call_site.from_expansion()
                    {
                        println!(
                            "macro-module\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                            location(tcx, ex.call_site),
                            location(tcx, ex.call_site.shrink_to_hi()),
                            tcx.item_name(def),
                            location(tcx, tcx.def_span(def)),
                            location(tcx, tcx.def_span(def).shrink_to_hi()),
                            name.name,
                            location(tcx, name.span.with_ctxt(rustc_span::SyntaxContext::root())),
                            location(tcx, body.spans.inner_span)
                        );
                    }
                }
                if let hir::ItemKind::Mod(name, body) = tcx.hir_item(id).kind
                    && !name.span.from_expansion()
                    && !body.spans.inner_span.from_expansion()
                {
                    println!(
                        "module\t{}\t{}\t{}",
                        location(tcx, name.span),
                        name.name,
                        location(tcx, body.spans.inner_span)
                    );
                }
            }
            println!("modules-complete");
        }
        Self::write(tcx, false, self.moved_modules)
    }
}

impl QualifiedMir {
    fn write(tcx: TyCtxt<'_>, slice: bool, moved_modules: bool) -> Compilation {
        let mut bytes = Vec::new();
        ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!(
            rustc_middle::mir::pretty::write_mir_pretty(tcx, &mut bytes)
        ))
        .expect("writing MIR");
        if slice {
            ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!(slice_storage::inspect(
                tcx,
                std::str::from_utf8(&bytes).unwrap()
            )));
            println!("slice-output-complete");
        }
        Self::emit(tcx, &bytes, moved_modules)
    }

    fn emit(tcx: TyCtxt<'_>, bytes: &[u8], moved_modules: bool) -> Compilation {
        use std::io::Write;
        // The final column of an impl header includes its where clause.
        // Identify a named method by its actual impl definition and the
        // start of that header. Never edit instructions or string values.
        let mut names = std::collections::BTreeMap::new();
        let map = tcx.sess.source_map();
        for item in tcx.hir_free_items() {
            let id = item.owner_id.to_def_id();
            if !matches!(tcx.def_kind(id), DefKind::Impl { .. }) {
                continue;
            }
            let span = tcx.def_span(id);
            // A derive can emit both a method impl and an empty
            // marker impl at a single span. Only the former can have
            // a method header in MIR. Keep ambiguous names unchanged.
            if span.from_expansion()
                && (!moved_modules || tcx.associated_items(id).in_definition_order().next().is_none())
            {
                continue;
            }
            let original = format!("<impl at {}>", map.span_to_diagnostic_string(span));
            // Moving a module body changes its defining file. That
            // check also compares the entire expanded Rust source.
            let stable = if moved_modules {
                format!("<impl {:?}>", tcx.def_path_hash(id))
            } else {
                format!("<impl at {} {:?}>", map.span_to_diagnostic_string(span.shrink_to_lo()), tcx.def_path_hash(id))
            };
            names.entry(original).and_modify(|v| *v = None).or_insert(Some(stable));
        }
        let mut out = io::stdout().lock();
        for line in std::str::from_utf8(bytes).unwrap().split_inclusive('\n') {
            if (line.starts_with("fn ") || line.starts_with("const "))
                && let Some(i) = line.find("<impl at ")
                && !line[..i].contains(['"', '(', '='])
                && let Some(n) = line[i..].find(">::")
                && let Some(Some(stable)) = names.get(&line[i..i + n + 1])
            {
                write!(out, "{prefix}{stable}{suffix}", prefix = &line[..i], suffix = &line[i + n + 1..]).unwrap();
            } else {
                out.write_all(line.as_bytes()).unwrap();
            }
        }
        Compilation::Stop
    }
}

// A Rust 2015 leading :: can name a local definition. Record the
// original resolution as well as the one after adding the crate token.
fn legacy_types(tcx: TyCtxt<'_>, item: &hir::Item<'_>) {
    if item.span.from_expansion() || item.span.edition().at_least_rust_2018() {
        return;
    }
    match item.kind {
        hir::ItemKind::TyAlias(_, _, rhs)
            if let hir::TyKind::Path(hir::QPath::Resolved(None, path)) = rhs.kind
                && let Res::Def(DefKind::TyAlias | DefKind::Struct | DefKind::Enum | DefKind::Union, def) =
                    path.res
                && def.is_local()
                && !rhs.span.from_expansion() =>
        {
            println!(
                "local_type_alias\t{}\t{}\t{:?}\t{:?}",
                location(tcx, rhs.span),
                location(tcx, rhs.span.shrink_to_hi()),
                tcx.def_path_hash(item.owner_id.to_def_id()),
                tcx.def_path_hash(def)
            );
        }
        hir::ItemKind::Use(tree)
            if let hir::UseKind::Glob = tree.kind
                && let Some(Res::Def(DefKind::Mod, def)) = tree.prefix.res.type_ns
                && let Some(local) = def.as_local()
                && let hir::Node::Item(target) = tcx.hir_node_by_def_id(local)
                && let hir::ItemKind::Mod(_, body) = target.kind
                && body.item_ids.is_empty() =>
        {
            println!("empty_glob\t{}\t{}", location(tcx, item.span), location(tcx, item.span.shrink_to_hi()));
        }
        _ => (),
    }
}

struct SliceBounds<'tcx>(TyCtxt<'tcx>);

impl<'tcx> Visitor<'tcx> for SliceBounds<'tcx> {
    fn visit_trait_ref(&mut self, tr: &'tcx hir::TraitRef<'tcx>) {
        if let Some(last) = tr.path.segments.last()
            && let [hir::GenericArg::Type(ty)] = last.args().args
            && matches!(ty.kind, hir::TyKind::Slice(_))
            && tr.trait_def_id().is_some_and(|id| self.0.is_diagnostic_item(rustc_span::sym::SliceIndex, id))
        {
            println!(
                "slice_index\t{}\t{}",
                location(self.0, tr.path.span),
                location(self.0, tr.path.span.shrink_to_hi())
            );
        }
        intravisit::walk_trait_ref(self, tr);
    }
}

fn main() {
    let mut args = std::env::args().collect::<Vec<_>>();
    if args.get(1).is_some_and(|s| s == "--bald-once-eq") {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut once_eq::Check);
    } else if let Some(mode) = args.get(1).and_then(|s| match s.as_str() {
        "--bald-fingerprint" => Some(projection::Mode::Exact),
        "--bald-identity-mir" => Some(projection::Mode::Identity),
        _ if s.starts_with("--bald-pointer=") => {
            Some(projection::Mode::Pointer(s["--bald-pointer=".len()..].to_owned()))
        }
        "--bald-queries" => Some(projection::Mode::Queries),
        "--bald-closure-index" => Some(projection::Mode::Indices),
        "--bald-byte-steps" => Some(projection::Mode::ByteSteps),
        "--bald-functions" => Some(projection::Mode::Functions),
        "--bald-closure-mir" => Some(projection::Mode::Closures),
        "--bald-slice-forward" => Some(projection::Mode::SliceForward(String::new())),
        _ if s.starts_with("--bald-slice-forward=") => {
            Some(projection::Mode::SliceForward(s["--bald-slice-forward=".len()..].to_owned()))
        }
        _ if s.starts_with("--bald-owned-item=") => {
            Some(projection::Mode::OwnedItem(s["--bald-owned-item=".len()..].to_owned()))
        }
        "--bald-cyclic" => Some(projection::Mode::Cyclic),
        "--bald-os-calls" => Some(projection::Mode::OsCalls),
        _ if s.starts_with("--bald-family=") => Some(projection::Mode::Family(s["--bald-family=".len()..].to_owned())),
        _ => None,
    }) {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut projection::Inspect(mode));
    } else if args.get(1).is_some_and(|s| s == "--bald-ref-flow") {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut ref_flow::Inspect);
    } else if args.get(1).is_some_and(|s| s == "--bald-ref-delegates") {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut ref_delegates::Inspect);
    } else if args.get(1).is_some_and(|s| s == "--bald-local-impl") {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut local_impl::Inspect);
    } else if args.get(1).is_some_and(|s| matches!(s.as_str(), "--bald-qualified-mir" | "--bald-module-mir")) {
        let moved_modules = args.remove(1) == "--bald-module-mir";
        let control = binding_expansion::Control::take(&mut args);
        rustc_driver::run_compiler(&args, &mut QualifiedMir { moved_modules, control });
    } else if args.get(1).is_some_and(|s| s == "--bald-bulk-blocks") {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut bulk::Blocks);
    } else if args.get(1).is_some_and(|s| s == "--bald-entry") {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut system::Entry);
    } else if args.get(1).is_some_and(|s| s == "--bald-slice-output") {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut slice_output::Inspect);
    } else if args.get(1).is_some_and(|s| s == "--bald-aliases") {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut aliases::Inspect);
    } else if args.get(1).is_some_and(|s| s == "--bald-derive") {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut derive::Inspect);
    } else if args.get(1).is_some_and(|s| s.starts_with("--bald-cpu-module=")) {
        let path = args.remove(1).split_once('=').unwrap().1.to_owned();
        rustc_driver::run_compiler(&args, &mut cpu::Module(path));
    } else if args.get(1).is_some_and(|s| s == "--bald-volatile") {
        args.remove(1);
        let provider = args.remove(1);
        rustc_driver::run_compiler(&args, &mut volatile::Inspect(provider));
    } else if args.get(1).is_some_and(|s| s == "--bald-widths") {
        struct Widths;
        impl Callbacks for Widths {
            fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
                for row in widths::rows(tcx, location) {
                    println!("{row}");
                }
                println!("widths-complete");
                Compilation::Stop
            }
        }
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut Widths);
    } else if args.get(1).is_some_and(|s| s == "--bald-slice-calls") {
        args.remove(1);
        let copies = args.remove(1);
        let callers = args.remove(1);
        rustc_driver::run_compiler(&args, &mut slice_calls::Inspect { copies, callers });
    } else if args.get(1).is_some_and(|s| s == "--bald-defaults") {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut defaults::Inspect);
    } else if args.get(1).is_some_and(|s| s == "--bald-overlap") {
        args.remove(1);
        let names = args.remove(1).split('|').map(str::to_owned).collect();
        let records = args.remove(1).split('|').map(str::to_owned).collect();
        rustc_driver::run_compiler(&args, &mut overlap::Inspect(names, records));
    } else if args.get(1).is_some_and(|s| s == "--bald-test-checks") {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut test_checks::Inspect);
    } else if args.get(1).is_some_and(|s| s == "--bald-packed") {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut packed::Inspect);
    } else if args.get(1).is_some_and(|s| s == "--bald-binding-expansion") {
        args.remove(1);
        let mut inspect = binding_expansion::Inspect::new(&mut args);
        rustc_driver::run_compiler(&args, &mut inspect);
    } else if args.get(1).is_some_and(|s| s == "--bald-supplier") {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut bindings::Supplier);
    } else if args.get(1).is_some_and(|s| {
        matches!(
            s.as_str(),
            "--bald-bindings"
                | "--bald-binding-through"
                | "--bald-binding-replay"
                | "--bald-binding-sites"
                | "--bald-binding-model"
        )
    }) {
        let through = args[1] == "--bald-binding-through";
        let mode = match args.remove(1).as_str() {
            "--bald-binding-sites" => bindings::Mode::Sites,
            "--bald-binding-replay" => bindings::Mode::Replay,
            "--bald-binding-model" => bindings::Mode::Model,
            _ => bindings::Mode::Demand,
        };
        let provider = args.remove(1);
        let metadata = through.then(|| std::path::PathBuf::from(args.remove(1)));
        rustc_driver::run_compiler(&args, &mut bindings::Inspect(provider, mode, metadata));
    } else if args.get(1).is_some_and(|s| s == "--bald-vec-mut") {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut vec_mut::Inspect);
    } else if args.get(1).is_some_and(|s| s == "--bald-named-view") {
        args.remove(1);
        let target = args.remove(1);
        rustc_driver::run_compiler(&args, &mut named_view::Inspect(target));
    } else if args.get(1).is_some_and(|s| s == "--bald-borrowed") {
        args.remove(1);
        let target = args.remove(1);
        rustc_driver::run_compiler(&args, &mut borrowed::Inspect(target));
    } else if args.get(1).is_some_and(|s| s == "--bald-byte-strings") {
        args.remove(1);
        let target = args.remove(1);
        rustc_driver::run_compiler(&args, &mut byte_strings::Inspect(target));
    } else if args.get(1).is_some_and(|s| s == "--bald-slice-owner") {
        args.remove(1);
        let target = args.remove(1);
        rustc_driver::run_compiler(&args, &mut slice_owner::Inspect(target));
    } else if args.get(1).is_some_and(|s| s == "--bald-scalar-clients") {
        args.remove(1);
        let targets = args.remove(1);
        rustc_driver::run_compiler(&args, &mut scalar_clients::Inspect(targets));
    } else if args.get(1).is_some_and(|s| s == "--bald-integer-defaults") {
        args.remove(1);
        let targets = args.remove(1);
        rustc_driver::run_compiler(&args, &mut integer_defaults::Inspect(targets));
    } else if args.get(1).is_some_and(|s| s == "--bald-imports") {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut imports::Inspect);
    } else if args.get(1).is_some_and(|s| s == "--bald-whole-receiver") {
        args.remove(1);
        let names = args.remove(1);
        let after = args.remove(1).parse::<bool>().expect("receiver stage");
        rustc_driver::run_compiler(&args, &mut whole_receiver::Inspect(names, after));
    } else if args.get(1).is_some_and(|s| s == "--bald-c-string-views") {
        args.remove(1);
        let after = args.remove(1).parse::<bool>().expect("C string stage");
        rustc_driver::run_compiler(&args, &mut whole_receiver::CStrings(after));
    } else if args.get(1).is_some_and(|s| s == "--bald-cfg-select") {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut CfgSelection);
    } else if args.get(1).is_some_and(|s| s == "--bald-root-selectors") {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut RootSelectors);
    } else if args.get(1).is_some_and(|s| s == "--bald-location-inputs") {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut LocationInputs);
    } else if args.get(1).is_some_and(|s| s == "--bald-inputs") {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut Inputs);
    } else if args.get(1).is_some_and(|s| s == "--bald-storage") {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut storage::Inspect);
    } else if args.get(1).is_some_and(|s| s == "--bald-concrete") {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut forward::Concrete);
    } else if args.get(1).is_some_and(|s| s == "--bald-tail-fields") {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut tail_fields::Inspect);
    } else if args.get(1).is_some_and(|s| s == "--bald-union-moves") {
        args.remove(1);
        rustc_driver::run_compiler(&args, &mut UnionMoves);
    } else if args.get(1).is_some_and(|s| s == "--bald-strings") {
        args.remove(1);
        let selected = args.remove(1).lines().map(String::from).collect();
        rustc_driver::run_compiler(&args, &mut Strings(selected));
    } else {
        let identity = args.get(1).is_some_and(|s| s == "--bald-identity");
        let discover = args.get(1).is_some_and(|s| s == "--bald-discover");
        let callbacks = discover || args.get(1).is_some_and(|s| s == "--bald-callbacks");
        let raw_views = discover || args.get(1).is_some_and(|s| s == "--bald-raw-views");
        let abort_joins = discover || args.get(1).is_some_and(|s| s == "--bald-abort-joins");
        let pairs = args.get(1).is_some_and(|s| s == "--bald-pairs");
        let forwarding = args.get(1).is_some_and(|s| s == "--bald-forward");
        if identity || callbacks || raw_views || abort_joins || pairs || forwarding {
            args.remove(1);
        }
        let identity = identity.then(|| {
            if args.get(1).is_some_and(|s| s.starts_with("--bald-inputs=")) {
                args.remove(1)["--bald-inputs=".len()..].to_owned()
            } else {
                String::new()
            }
        });
        rustc_driver::run_compiler(
            &args,
            &mut Inspect { discover, identity, callbacks, raw_views, abort_joins, pairs, forwarding },
        );
    }
}
