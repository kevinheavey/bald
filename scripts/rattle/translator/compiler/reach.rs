//! Cargo rustc wrapper. Target units only. Keep overlays in memory so the
//! original source paths, line numbers and Cargo checkout remain unchanged.
#![feature(rustc_private)]
extern crate rustc_abi;
extern crate rustc_attr_ir;
extern crate rustc_driver;
extern crate rustc_hir as hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;
mod widths;
use hir::{
    ExprKind,
    def_id::{DefId, LOCAL_CRATE},
    intravisit::{self, Visitor},
};
use rustc_driver::{Callbacks, Compilation};
use rustc_interface::interface::{Compiler, Config};
use rustc_middle::ty::{TyCtxt, TypeckResults};
use rustc_span::{
    Span,
    source_map::{FileLoader, RealFileLoader},
};
use std::{
    collections::BTreeSet,
    env, fs,
    io::{self, Write},
    os::unix::process::CommandExt,
    path::{Path, PathBuf},
    process::Command,
    sync::Arc,
};

struct Overlay(PathBuf);
impl Overlay {
    fn substitute(&self, path: &Path) -> io::Result<PathBuf> {
        let file = self.0.join(path.canonicalize()?.strip_prefix("/").unwrap());
        Ok(if file.is_file() { file } else { path.to_owned() })
    }
}
impl FileLoader for Overlay {
    fn file_exists(&self, p: &Path) -> bool {
        p.exists()
    }
    fn current_directory(&self) -> io::Result<PathBuf> {
        env::current_dir()
    }
    fn read_binary_file(&self, p: &Path) -> io::Result<Arc<[u8]>> {
        RealFileLoader.read_binary_file(&self.substitute(p)?)
    }
    fn read_file(&self, p: &Path) -> io::Result<String> {
        RealFileLoader.read_file(&self.substitute(p)?)
    }
}
fn pos(tcx: TyCtxt<'_>, s: Span) -> String {
    raw_pos(tcx, s.source_callsite())
}
fn raw_pos(tcx: TyCtxt<'_>, span: Span) -> String {
    if span.is_dummy() {
        return "_".into();
    }
    let file = tcx.sess.source_map().lookup_source_file(span.lo());
    // Cargo supplies workspace-local inputs relative to rustc's cwd.
    // Use the same absolute path spelling for owners and references.
    static CWD: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    let name = file.name.prefer_local_unconditionally().to_string();
    let path = CWD.get_or_init(|| env::current_dir().unwrap()).join(name);
    format!("{}:{}", path.display(), file.original_relative_byte_pos(span.lo()).0)
}
fn name(tcx: TyCtxt<'_>, id: DefId) -> String {
    // DefPathHash includes the stable crate identity and definition
    // disambiguators, unlike the human-readable path.
    format!("{}:{:?}:{}", tcx.crate_name(id.krate), tcx.def_path_hash(id), tcx.def_path_str(id))
}

// Some unsupported pointer conversions operate on uninstantiated owned
// slices. Use the actual allocator types, even through a local alias.
fn owner_cast(tcx: TyCtxt<'_>, id: DefId) -> bool {
    use rustc_middle::ty;
    use rustc_span::sym;
    let sig = tcx.fn_sig(id).instantiate_identity().skip_binder();
    let [value] = sig.inputs() else { return false };
    let ty::Adt(adt, args) = *value.kind() else { return false };
    if !(adt.is_box()
        || Some(adt.did()) == tcx.get_diagnostic_item(sym::Rc)
        || Some(adt.did()) == tcx.get_diagnostic_item(sym::Arc))
    {
        return false;
    }
    let ty::Slice(from) = args.type_at(0).kind() else { return false };
    matches!(from.kind(), ty::Param(_))
        && sig.output().walk().any(|t| {
            let ty::GenericArgKind::Type(t) = t.kind() else { return false };
            let ty::Adt(new, params) = *t.kind() else { return false };
            new == adt
                && matches!(params.type_at(0).kind(),ty::Slice(to) if matches!(to.kind(),ty::Param(_)) && from!=to)
        })
}

fn boxed_method<'tcx>(tcx: TyCtxt<'tcx>, id: DefId, receiver: rustc_middle::ty::Ty<'tcx>) -> bool {
    use rustc_middle::ty;
    if !matches!(tcx.def_kind(id), hir::def::DefKind::AssocFn) {
        return false;
    }
    let sig = tcx.fn_sig(id).instantiate_identity().skip_binder();
    sig.inputs().iter().copied().chain([sig.output()]).any(|v| {
        v.walk().any(|t| {
            let ty::GenericArgKind::Type(t) = t.kind() else { return false };
            matches!(*t.kind(),ty::Adt(adt,args) if adt.is_box() && args.type_at(0)==receiver)
        })
    })
}

// Body traces cannot see an empty impl. Keep the invocation location,
// the actual definition span (including local macro templates), the
// resolved receiver and the enclosing impl disambiguator. Other free
// items veto removal of a mixed expansion.
// These impls can require a value of a type represented only by a
// borrowed view in Rattle. Identify the standard types after resolution.
// This is nomination only. The consumer, instance and second-build
// checks still have to accept each omitted body and header.
fn view_impl<'tcx>(tcx: TyCtxt<'tcx>, owner: DefId, method: DefId) -> Option<(&'static str, DefId)> {
    use hir::def::DefKind;
    use rustc_middle::ty;
    use rustc_span::sym;
    if tcx.def_kind(method) != DefKind::AssocFn
        || tcx.codegen_fn_attrs(method).contains_extern_indicator()
        || tcx.asyncness(method).is_async()
    {
        return None;
    }
    let sig = tcx.fn_sig(method).instantiate_identity().skip_norm_wip().skip_binder();
    if sig.safety().is_unsafe() || sig.abi() != rustc_abi::ExternAbi::Rust {
        return None;
    }
    let tr = tcx.impl_trait_ref(owner).skip_binder();
    let view = |ty: ty::Ty<'tcx>| {
        matches!(ty.kind(),ty::Adt(def,_) if tcx.get_diagnostic_name(def.did()).is_some_and(|k|
        matches!(k.as_str(),"Path"|"OsStr"|"cstr_type")))
    };
    let t = tr.self_ty();
    let ty::Adt(def, args) = *t.kind() else { return None };
    if view(t) {
        return Some(("view", def.did()));
    }
    if def.is_box() {
        let target = args.first()?.as_type()?;
        let inner = target.ty_adt_def()?.did();
        // The standard library already has BoxPath.
        if view(target) && tcx.get_diagnostic_name(inner)?.as_str() != "Path" {
            return Some(("box_view", inner));
        }
        return None;
    }
    if tcx.is_diagnostic_item(sym::Cow, def.did()) {
        let arg = args.get(1)?.as_type()?;
        return (matches!(arg.kind(), ty::Param(_)) && !arg.is_sized(tcx, ty::TypingEnv::post_analysis(tcx, owner)))
            .then_some(("cow_view", def.did()));
    }
    // An owner can forward a call to the implementation for a borrowed
    // view. Only keep this as a joint proposal for that exact trait.
    if def.did().krate != tcx.get_diagnostic_item(sym::HashMap)?.krate || !args.is_empty() {
        return None;
    }
    let body = tcx.hir_body_owned_by(method.as_local()?);
    let end = body.value.peel_blocks();
    let ExprKind::MethodCall(_, borrow, _, _) = end.kind else { return None };
    let ExprKind::MethodCall(_, receiver, [], _) = borrow.kind else { return None };
    let ck = tcx.typeck(method.as_local()?);
    let target = ck.type_dependent_def_id(end.hir_id)?;
    let accessor = ck.type_dependent_def_id(borrow.hir_id)?;
    let ty::Ref(_, inner, hir::Mutability::Not) = *ck.expr_ty(borrow).kind() else { return None };
    let ExprKind::Path(ref path) = receiver.kind else { return None };
    let hir::def::Res::Local(id) = ck.qpath_res(path, receiver.hir_id) else { return None };
    let hir::PatKind::Binding(_, param, _, None) = body.params.first()?.pat.kind else { return None };
    (id == param
        && view(inner)
        && ck.node_args(end.hir_id).first()?.as_type()? == inner
        && tcx.trait_of_assoc(target) == Some(tr.def_id)
        && tcx.item_name(target) == tcx.item_name(method)
        && tcx.inherent_impls(def.did()).contains(&tcx.impl_of_assoc(accessor)?)
        && tcx.trait_of_assoc(accessor).is_none())
    .then_some(("view_delegate", inner.ty_adt_def()?.did()))
}

// A forwarding implementation on a dyn value is representable on the
// reference held by the formatter. Recognize both sides independently
// and identify the vtable method by its resolved definition.
fn display_forward(tcx: TyCtxt<'_>, owner: DefId, method: DefId) -> Option<(&'static str, String)> {
    use hir::def::{DefKind, Res};
    use rustc_middle::ty;
    use rustc_span::sym;
    let tr = tcx.impl_trait_ref(owner).skip_binder();
    if !tcx.is_diagnostic_item(sym::Display, tr.def_id) || tcx.def_kind(method) != DefKind::AssocFn {
        return None;
    }
    let (inner, borrow) = match *tr.self_ty().kind() {
        ty::Ref(_, ty, hir::Mutability::Not) => (ty, true),
        _ => (tr.self_ty(), false),
    };
    let ty::Dynamic(predicates, _) = *inner.kind() else { return None };
    let principal = predicates.principal_def_id()?;
    if !principal.is_local() || predicates.len() != 1 {
        return None;
    }
    let local = method.as_local()?;
    let body = tcx.hir_body_owned_by(local);
    let [receiver, output] = body.params else { return None };
    let ExprKind::Call(f, [input, arg]) = body.value.peel_blocks().kind else { return None };
    let ExprKind::Path(ref path) = f.kind else { return None };
    let ck = tcx.typeck(local);
    let Res::Def(DefKind::AssocFn, forwarded) = ck.qpath_res(path, f.hir_id) else { return None };
    let local_arg = |param: &hir::Param<'_>, e: &hir::Expr<'_>| {
        let hir::PatKind::Binding(_, id, _, None) = param.pat.kind else { return false };
        let ExprKind::Path(ref path) = e.kind else { return false };
        matches!(ck.qpath_res(path,e.hir_id),Res::Local(arg) if id==arg)
    };
    let base = if borrow {
        let ExprKind::Unary(hir::UnOp::Deref, e) = input.kind else { return None };
        if ck.type_dependent_def_id(input.hir_id).is_some() {
            return None;
        }
        e
    } else {
        input
    };
    let ty::Ref(_, pointee, hir::Mutability::Not) = *ck.expr_ty_adjusted(input).kind() else { return None };
    if tcx.trait_of_assoc(forwarded) != Some(principal)
        || tcx.item_name(forwarded) != tcx.item_name(method)
        || tcx.erase_and_anonymize_regions(pointee) != tcx.erase_and_anonymize_regions(inner)
        || !local_arg(receiver, base)
        || !local_arg(output, arg)
    {
        return None;
    }
    Some((
        if borrow { "display_borrow" } else { "display_object" },
        format!("{:?}:{:?}", tcx.def_path_hash(principal), tcx.def_path_hash(forwarded)),
    ))
}

fn markers(tcx: TyCtxt<'_>, path: &Path) -> io::Result<()> {
    use rustc_middle::ty;
    let mut out = io::BufWriter::new(fs::File::create_new(path)?);
    let core = tcx.get_diagnostic_item(rustc_span::sym::From).map(|id| id.krate);
    for item_id in tcx.hir_crate_items(()).free_items() {
        let item = tcx.hir_item(item_id);
        let id = item.owner_id.to_def_id();
        let mut kind = "other";
        let mut identity = String::from("-");
        if let hir::ItemKind::Impl(imp) = item.kind
            && let Some(header) = imp.of_trait
        {
            let tr = tcx.impl_trait_ref(id).skip_binder();
            kind = "impl";
            identity = format!(
                "{:?}:{}:{:?}:{:?}:{}",
                tcx.def_path_hash(tr.def_id),
                tr,
                header.polarity,
                header.safety,
                imp.items.len()
            );
            let lang = tcx.lang_items();
            if [lang.drop_trait(), lang.deref_trait(), lang.deref_mut_trait(), lang.unpin_trait(), lang.copy_trait()]
                .contains(&Some(tr.def_id))
            {
                identity.push_str(":ownership");
            }
            if tr.def_id.is_local()
                && imp.items.is_empty()
                && matches!(header.polarity, hir::ImplPolarity::Positive)
                && matches!(header.defaultness, hir::Defaultness::Final)
            {
                let ty = tr.self_ty();
                kind = match ty.kind() {
                    ty::Adt(def, _) if ty.is_simd() && Some(def.did().krate) == core => "vector",
                    ty::RawPtr(inner, _) if matches!(inner.kind(), ty::Slice(_) | ty::Str) => "wide",
                    ty::FnPtr(_, header) if matches!(header.abi(), rustc_abi::ExternAbi::System { unwind: false }) => {
                        "system"
                    }
                    _ => "impl",
                };
            } else if tr.def_id.is_local()
                && let [method] = imp.items
                && matches!(header.polarity, hir::ImplPolarity::Positive)
                && matches!(header.defaultness, hir::Defaultness::Final)
                && matches!(tr.self_ty().kind(), ty::Slice(_) | ty::Str)
                && boxed_method(tcx, method.owner_id.to_def_id(), tr.self_ty())
            {
                kind = "boxed";
            } else if tr.def_id.is_local()
                && let [method] = imp.items
                && matches!(header.polarity, hir::ImplPolarity::Positive)
                && matches!(header.safety, hir::Safety::Safe)
                && matches!(header.defaultness, hir::Defaultness::Final)
                && let Some((which, base)) = view_impl(tcx, id, method.owner_id.to_def_id())
            {
                kind = which;
                identity.push_str(&format!(":view({:?})", tcx.def_path_hash(base)));
            } else if let [method] = imp.items
                && let Some((form, target)) = display_forward(tcx, id, method.owner_id.to_def_id())
            {
                kind = form;
                identity.push_str(&format!(":forward({target})"));
            }
        } else if matches!(item.kind, hir::ItemKind::Impl(..)) {
            kind = "inherent";
            identity = tcx.type_of(id).instantiate_identity().skip_norm_wip().to_string();
        } else if matches!(item.kind, hir::ItemKind::Struct(..)) && storage_owner(tcx, id).is_some() {
            kind = "storage";
            identity = tcx.item_name(id).to_string();
        } else if matches!(item.kind, hir::ItemKind::Fn { .. }) && owner_cast(tcx, id) {
            kind = "owner_cast";
        } else if let hir::ItemKind::Use(tree) = item.kind {
            // Keep the unexpanded declaration range of an ordinary
            // import. A lint may refer back to a macro definition.
            let mut views = tree.resolutions().filter_map(|res| {
                let hir::def::Res::Def(hir::def::DefKind::Struct, d) = res.type_ns? else { return None };
                tcx.get_diagnostic_name(d).filter(|n| matches!(n.as_str(), "cstr_type" | "Path" | "OsStr"))?;
                Some(d)
            });
            if let Some(def) = views.next()
                && views.next().is_none()
            {
                identity = format!("view_use({:?})", tcx.def_path_hash(def));
            }
            let mut items = tree.resolutions().into_iter();
            if let Some(res) = items.next()
                && items.next().is_none()
                && let Some(hir::def::Res::Def(hir::def::DefKind::Mod, module)) = res.type_ns
                && Some(module.krate) == core
                && res.value_ns.is_none()
                && res.macro_ns.is_none()
            {
                kind = "module";
                identity = name(tcx, module);
            }
        }
        let scope = tcx.parent(id);
        writeln!(
            out,
            "{kind}\t{}\t{}\t{}\t{:?}\t{}\t{}\t{identity}",
            pos(tcx, item.span),
            raw_pos(tcx, item.span),
            raw_pos(tcx, item.span.shrink_to_hi()),
            tcx.def_path_hash(scope),
            tcx.def_key(id).disambiguated_data.disambiguator,
            name(tcx, id)
        )?;
    }
    out.flush()
}

// Establish the ownership shape by type, including the marker on the
// pointee. A type with the same name or a similar method is insufficient.
fn storage_owner(tcx: TyCtxt<'_>, id: DefId) -> Option<DefId> {
    use rustc_middle::ty;
    let def = tcx.adt_def(id);
    let mut fields = def.non_enum_variant().fields.iter();
    let (Some(slot), Some(state), None) = (fields.next(), fields.next(), fields.next()) else { return None };
    if tcx.generics_of(id).count() != 2 || !def.has_dtor(tcx) || slot.vis.is_public() {
        return None;
    }
    let ty::Param(second) = tcx.type_of(state.did).instantiate_identity().skip_norm_wip().kind() else { return None };
    let ty::Adt(owner, args) = tcx.type_of(slot.did).instantiate_identity().skip_norm_wip().kind() else { return None };
    if second.index != 1
        || !owner.did().is_local()
        || tcx.effective_visibilities(()).is_reachable(owner.did().expect_local())
        || !owner.is_struct()
        || !owner.repr().transparent()
        || owner.has_dtor(tcx)
        || args.len() != 1
    {
        return None;
    }
    let element = args[0].as_type()?;
    if !matches!(element.kind(),ty::Param(p) if p.index==0) {
        return None;
    }
    let mut fields = owner.non_enum_variant().fields.iter();
    let (Some(pointer), Some(marker), None) = (fields.next(), fields.next(), fields.next()) else { return None };
    let ty::Adt(nn, a) = pointer.ty(tcx, args).skip_norm_wip().kind() else { return None };
    let ty::Adt(phantom, b) = marker.ty(tcx, args).skip_norm_wip().kind() else { return None };
    (tcx.get_diagnostic_item(rustc_span::sym::From)?.krate == nn.did().krate
        && tcx.item_name(nn.did()).as_str() == "NonNull"
        && tcx.item_name(tcx.parent(nn.did())) == rustc_span::sym::non_null
        && phantom.is_phantom_data()
        && a.type_at(0) == element
        && b.type_at(0) == element)
        .then_some(owner.did())
}

// An application can refer to the same container through a re-export or
// an import alias. Only inspect types whose compiler identity is in the
// reduction receipt. Leave unrelated, similarly named paths alone.
fn owned_types(tcx: TyCtxt<'_>, dir: &Path) -> io::Result<()> {
    let config = dir.join("storage-ids");
    if !config.is_file() {
        return Ok(());
    }
    let targets = fs::read_to_string(config)?;
    struct Types<'a, 'tcx> {
        tcx: TyCtxt<'tcx>,
        targets: &'a str,
        pointers: Vec<(DefId, String)>,
        rows: Vec<String>,
    }
    impl<'tcx> Visitor<'tcx> for Types<'_, 'tcx> {
        type NestedFilter = rustc_middle::hir::nested_filter::All;
        fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
            self.tcx
        }
        fn visit_ty(&mut self, t: &'tcx hir::Ty<'tcx, hir::AmbigArg>) {
            let tcx = self.tcx;
            if let hir::TyKind::Path(hir::QPath::Resolved(_, path)) = t.kind
                && let hir::def::Res::Def(hir::def::DefKind::Struct, id) = path.res
            {
                // The inner pointer is private, but it could be shared with
                // another owner in this crate. Index every explicit use of
                // its identity, including paths written through aliases.
                for (pointer, hash) in &self.pointers {
                    if id == *pointer {
                        let kind = if t.span.from_expansion() { "unsupported" } else { "pointer" };
                        self.rows.push(format!("{hash}\t{kind}\t{}\t-\t-", pos(tcx, t.span)));
                    }
                }
                let hash = format!("{:?}", tcx.def_path_hash(id));
                if !self.targets.lines().any(|target| target == hash) {
                    return intravisit::walk_ty(self, t);
                }
                let (kind, lo, hi) = match path.segments.last().and_then(|s| s.args).and_then(|a| a.args.first()) {
                    Some(hir::GenericArg::Type(arg)) if !arg.span.from_expansion() && !t.span.from_expansion() => {
                        let kind = if matches!(arg.kind, hir::TyKind::Slice(_)) { "slice" } else { "other" };
                        (kind, pos(tcx, arg.span), pos(tcx, arg.span.shrink_to_hi()))
                    }
                    None if !t.span.from_expansion() => ("inferred", "-".into(), "-".into()),
                    _ => ("unsupported", "-".into(), "-".into()),
                };
                self.rows.push(format!("{hash}\t{kind}\t{}\t{lo}\t{hi}", pos(tcx, t.span)));
            }
            intravisit::walk_ty(self, t)
        }
    }
    let mut types = Types { tcx, targets: &targets, pointers: vec![], rows: vec![] };
    for free in tcx.hir_crate_items(()).free_items() {
        let item = tcx.hir_item(free);
        let id = item.owner_id.to_def_id();
        if matches!(item.kind, hir::ItemKind::Struct(..)) {
            let hash = format!("{:?}", tcx.def_path_hash(id));
            if targets.lines().any(|s| s == hash)
                && let Some(pointer) = storage_owner(tcx, id)
            {
                types.pointers.push((pointer, hash.clone()));
                types.rows.push(format!(
                    "{hash}\towner\t{}\t{}\t{}",
                    pos(tcx, item.span),
                    pos(tcx, tcx.def_span(pointer)),
                    tcx.item_name(pointer)
                ));
            }
        }
    }
    tcx.hir_walk_toplevel_module(&mut types);
    let krate = tcx.crate_name(LOCAL_CRATE);
    fs::write(dir.join(format!("{krate}.storage")), types.rows.join("\n"))
}

struct Refs<'t> {
    cells: Option<CellLayouts<'t>>,
    tcx: TyCtxt<'t>,
    ck: &'t TypeckResults<'t>,
    edges: Vec<String>,
    unwind: BTreeSet<String>,
    environment: bool,
    platform: Option<BTreeSet<String>>,
}
// This is a survey of resolved definitions. A feature-bearing reference
// may be a function pointer or an uninstantiated body, not a dynamic trace.
fn features(tcx: TyCtxt<'_>, id: DefId) -> String {
    use hir::def::DefKind;
    if !matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn) {
        return String::new();
    }
    let mut names: Vec<_> =
        tcx.codegen_fn_attrs(id).target_features.iter().map(|f| format!("{}:{:?}", f.name, f.kind)).collect();
    names.sort();
    names.join(",")
}

fn arch_function(tcx: TyCtxt<'_>, def: DefId) -> bool {
    if !matches!(tcx.def_kind(def), hir::def::DefKind::Fn)
        || !tcx.lang_items().sized_trait().is_some_and(|s| s.krate == def.krate)
    {
        return false;
    }
    // core::arch re-exports core_arch. Walk the defining modules even
    // when the displayed path is e.g. std::arch or a renamed import.
    let mut current = def;
    while let Some(parent) = tcx.opt_parent(current) {
        if tcx.opt_item_name(parent).is_some_and(|s| matches!(s.as_str(), "core_arch" | "arch")) {
            return true;
        }
        current = parent;
    }
    false
}

fn platform(tcx: TyCtxt<'_>, e: &hir::Expr<'_>, id: Option<DefId>, rows: &mut BTreeSet<String>) {
    use rustc_span::hygiene::ExpnKind;
    if matches!(e.kind, ExprKind::InlineAsm(..)) {
        rows.insert(format!("asm\t{}\t-\t", pos(tcx, e.span)));
    }
    // Match the macro definition (including renamed imports). Keep its
    // identity in the report. This never selects a source transformation.
    if e.span.from_expansion() {
        for expansion in e.span.macro_backtrace() {
            if let ExpnKind::Macro(..) = expansion.kind
                && let Some(def) = expansion.macro_def_id
                && tcx.opt_item_name(def).is_some_and(|s| s.as_str().ends_with("_feature_detected"))
            {
                rows.insert(format!("detection\t{}\t{}\t", pos(tcx, expansion.call_site), name(tcx, def)));
            }
        }
    }
    if let Some(id) = id {
        let attrs = features(tcx, id);
        let category = if tcx.intrinsic(id).is_some() {
            "intrinsic"
        } else if tcx.is_foreign_item(id) {
            "foreign"
        } else if arch_function(tcx, id) {
            "core-arch"
        } else if !attrs.is_empty() {
            "feature-reference"
        } else {
            return;
        };
        rows.insert(format!("{category}\t{}\t{}\t{attrs}", pos(tcx, e.span), name(tcx, id)));
    }
}
// A call can be fully optimized away before collection of mono items.
// Keep the trait edge and record the implementation rustc selected as
// well, including from generic functions that never reach codegen.
fn view_method<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, expr: &hir::Expr<'tcx>, id: DefId) -> Option<DefId> {
    use hir::def::DefKind;
    use rustc_middle::ty;
    use rustc_span::sym;
    if tcx.def_kind(id) != DefKind::AssocFn {
        return None;
    }
    let tr = tcx.trait_of_assoc(id)?;
    let args = ck.node_args(expr.hir_id);
    let ty::Adt(def, _) = *args.first()?.as_type()?.kind() else { return None };
    // Only local traits of third-party crates can be candidates. The
    // owned forwarder can have a different nominal type from the view.
    let std = tcx.get_diagnostic_item(sym::HashMap)?.krate;
    if [std, tcx.get_diagnostic_item(sym::From)?.krate, tcx.get_diagnostic_item(sym::Cow)?.krate].contains(&tr.krate)
        || !(def.did().krate == std
            || def.is_box()
            || tcx.is_diagnostic_item(sym::Cow, def.did())
            || tcx.is_diagnostic_item(sym::cstr_type, def.did()))
    {
        return None;
    }
    let env = ty::TypingEnv::post_analysis(tcx, tcx.hir_enclosing_body_owner(expr.hir_id));
    let target = ty::Instance::try_resolve(tcx, env, id, args).ok()??.def_id();
    let (_, DefKind::Impl { of_trait: true }) = tcx.assoc_parent(target)? else { return None };
    (target != id && target.krate == tr.krate).then_some(target)
}
impl<'t> Visitor<'t> for Refs<'t> {
    fn visit_expr(&mut self, e: &'t hir::Expr<'t>) {
        let id = match &e.kind {
            ExprKind::Path(q) => self.ck.qpath_res(q, e.hir_id).opt_def_id(),
            _ => self.ck.type_dependent_def_id(e.hir_id),
        };
        if let Some(rows) = &mut self.platform {
            platform(self.tcx, e, id, rows);
        }
        if let Some(cells) = &mut self.cells
            && let Some(subject) = self.ck.node_type_opt(e.hir_id)
        {
            cells.observe(self.tcx, subject);
        }
        if let Some(id) = id {
            if let Some(cells) = &mut self.cells {
                cells.call(self.tcx, id, self.ck.node_args(e.hir_id));
            }
            let args = self.ck.node_args(e.hir_id).iter().map(|a| a.to_string()).collect::<Vec<_>>().join(",");
            let target = name(self.tcx, id);
            if (target.ends_with(":std::env::remove_var") || target.ends_with(":std::env::set_var"))
                && self.tcx.get_diagnostic_item(rustc_span::sym::HashMap).is_some_and(|d| d.krate == id.krate)
            {
                self.environment = true;
            }
            // A package named std can export lookalikes. Identify the
            // defining crate exactly, including through renamed imports.
            if target.starts_with("std:")
                && (target.ends_with(":std::panic::catch_unwind") || target.ends_with(":std::panic::resume_unwind"))
            {
                let standard =
                    self.tcx.get_diagnostic_item(rustc_span::sym::HashMap).is_some_and(|d| d.krate == id.krate);
                self.unwind.insert(format!("{standard}\t{target}"));
            }
            self.edges.push(format!("{}\t{target}\t{args}", pos(self.tcx, e.span)));
            if let Some(selected) = view_method(self.tcx, self.ck, e, id) {
                self.edges.push(format!("{}\t{}\t{args}", pos(self.tcx, e.span), name(self.tcx, selected)));
            }
        }
        intravisit::walk_expr(self, e)
    }
}
// Omission of an impl renumbers anonymous sibling impls. Record the
// compiler's enclosing definition and the whole path below the outer
// impl. A method can define a local type with its own destructor. That
// inner impl's parent hash changes, but its own disambiguator must not.
fn impl_index(tcx: TyCtxt<'_>, path: &Path) -> io::Result<()> {
    use hir::def::DefKind;
    let mut out = io::BufWriter::new(fs::File::create_new(path)?);
    // Constructors and const parameters have no body. They can still
    // appear as the target of a resolved expression in another body.
    let bodies = tcx.hir_body_owners().map(|id| (id, "body"));
    let targets = tcx
        .iter_local_def_id()
        .filter_map(|id| matches!(tcx.def_kind(id), DefKind::Ctor(..) | DefKind::ConstParam).then_some((id, "target")));
    for (owner, kind) in bodies.chain(targets) {
        let id = owner.to_def_id();
        let mut current = id;
        let mut chain = vec![];
        let mut outer = None;
        while let Some(parent) = tcx.opt_parent(current) {
            chain.push(current);
            if matches!(tcx.def_kind(parent), DefKind::Impl { .. }) {
                outer = Some((parent, chain.len()));
            }
            current = parent;
        }
        let Some((block, n)) = outer else { continue };
        let suffix = chain[..n]
            .iter()
            .map(|&d| (tcx.def_key(d).disambiguated_data, tcx.def_kind(d), pos(tcx, tcx.def_span(d))))
            .collect::<Vec<_>>();
        writeln!(
            out,
            "{kind}\t{:?}\t{}\t{}\t{}\t{}\t{:?}",
            tcx.def_path_hash(tcx.parent(block)),
            tcx.def_key(block).disambiguated_data.disambiguator,
            pos(tcx, tcx.def_span(block)),
            pos(tcx, tcx.def_span(id)),
            name(tcx, id),
            suffix,
        )?;
    }
    out.flush()
}
// Module reachability does not imply that removing a module is harmless.
// Recheck the expanded crate, including hooks generated by macros defined
// outside the module. These records are never eligible for removal.
fn obligations(tcx: TyCtxt<'_>, path: &Path) -> io::Result<()> {
    use rustc_attr_ir::{Attribute, AttributeKind as A};
    let mut rows = Vec::new();
    let items = tcx.hir_crate_items(());
    for id in items.free_items() {
        let item = tcx.hir_item(id);
        let kind = match item.kind {
            hir::ItemKind::Const(ident, ..)
                if ident.name == rustc_span::kw::Underscore
                    || tcx.type_of(id.owner_id).instantiate_identity().skip_norm_wip().is_unit() =>
            {
                "check"
            }
            hir::ItemKind::GlobalAsm { .. } => "asm",
            _ => continue,
        };
        rows.push(format!("{kind}\t{}\t{}", pos(tcx, item.span), name(tcx, id.owner_id.to_def_id())));
    }
    for owner in items.owners() {
        let id = owner.to_def_id();
        for attr in tcx.hir_attrs(hir::HirId::make_owner(owner.def_id)) {
            if let Attribute::Parsed(
                a @ (A::Used { .. }
                | A::NoMangle(..)
                | A::ExportName { .. }
                | A::LinkSection { .. }
                | A::Link(..)
                | A::Linkage(..)
                | A::Lang(..)
                | A::MacroExport { .. }
                | A::RustcStdInternalSymbol),
            ) = attr
            {
                rows.push(format!("hook\t{}\t{}\t{:?}", pos(tcx, tcx.def_span(id)), name(tcx, id), a));
            }
        }
    }
    rows.sort();
    let mut out = io::BufWriter::new(fs::File::create_new(path)?);
    for row in rows {
        writeln!(out, "{row}")?;
    }
    out.flush()
}

// Measure the real instantiated union, including layout-only
// references which need not construct an instance or call a method.
#[derive(Default)]
struct CellLayouts<'t> {
    walked: std::collections::HashSet<rustc_middle::ty::Ty<'t>>,
    checked: std::collections::HashSet<rustc_middle::ty::Ty<'t>>,
    rows: BTreeSet<String>,
}

impl<'t> CellLayouts<'t> {
    fn observe(&mut self, tcx: TyCtxt<'t>, subject: rustc_middle::ty::Ty<'t>) {
        // A layout-only use can hide behind generic instantiation and
        // nested value fields, e.g. size_of::<Option<[Wrapper<U>; 2]>>().
        // Walk generic arguments once per starting type. A field only
        // contributes by value. Do not follow arbitrary pointee chains.
        use rustc_middle::ty::{self, TypeVisitableExt};
        if !self.walked.insert(subject) {
            return;
        }
        let mut todo = subject.walk().filter_map(|arg| arg.as_type()).collect::<Vec<_>>();
        while let Some(ty) = todo.pop() {
            if !self.checked.insert(ty) {
                continue;
            }
            match *ty.kind() {
                ty::Array(element, _) | ty::Slice(element) => todo.push(element),
                ty::Tuple(fields) => todo.extend(fields.iter()),
                ty::Adt(record, args)
                    if !args.has_non_region_param() && !args.has_escaping_bound_vars() && !args.has_aliases() =>
                {
                    cell_layout(tcx, ty, &mut self.rows);
                    for field in record.all_fields() {
                        todo.push(field.ty(tcx, args).skip_norm_wip());
                    }
                }
                _ => (),
            }
        }
    }

    fn call(&mut self, tcx: TyCtxt<'t>, method: DefId, parameters: rustc_middle::ty::GenericArgsRef<'t>) {
        use hir::def::DefKind;
        for ty in parameters.types() {
            self.observe(tcx, ty);
        }
        // An inherent method may carry only the two type arguments,
        // even when it returns something other than the owner.
        if parameters.len() >= 2
            && matches!(tcx.def_kind(method), DefKind::AssocFn)
            && let Some((owner, DefKind::Impl { of_trait: false })) = tcx.assoc_parent(method)
            && tcx.generics_of(owner).own_params.len() == 2
            && tcx.generics_of(owner).parent.is_none()
            && parameters.len() == tcx.generics_of(method).count()
        {
            self.observe(tcx, tcx.type_of(owner).instantiate(tcx, parameters).skip_norm_wip());
        }
    }
}

fn cell_layout<'t>(tcx: TyCtxt<'t>, subject: rustc_middle::ty::Ty<'t>, seen: &mut BTreeSet<String>) -> Option<()> {
    use rustc_middle::ty::{self, TypeVisitableExt};

    let ty::Adt(record, args) = *subject.kind() else { return None };
    if !record.is_struct()
        || !tcx.parent(record.did()).is_crate_root()
        || args.len() != 2
        || args.types().count() != 2
        || args.has_non_region_param()
        || args.has_escaping_bound_vars()
        || args.has_aliases()
    {
        return None;
    }
    for field in &record.non_enum_variant().fields {
        let ty::Adt(cell, contents) = *field.ty(tcx, args).skip_norm_wip().kind() else { continue };
        if Some(cell.did()) != tcx.lang_items().unsafe_cell_type() {
            continue;
        }
        let slot = contents.type_at(0);
        let ty::Adt(def, params) = *slot.kind() else { continue };
        if !def.is_union()
            || def.did().krate != record.did().krate
            || params != args
            || !tcx.parent(def.did()).is_crate_root()
            || def.non_enum_variant().fields.len() != 2
        {
            continue;
        }
        let env = ty::TypingEnv::fully_monomorphized();
        let layout = tcx.layout_of(env.as_query_input(slot)).ok()?;
        let mut row = format!(
            "{}\t{}\t{}\t{}\t{}",
            tcx.crate_name(record.did().krate),
            tcx.item_name(def.did()),
            tcx.item_name(record.did()),
            layout.size.bytes(),
            layout.align.abi.bytes()
        );
        for (i, f) in def.non_enum_variant().fields.iter().enumerate() {
            let member = f.ty(tcx, params).skip_norm_wip();
            let l = tcx.layout_of(env.as_query_input(member)).ok()?;
            row.push_str(&format!(
                "\t{}\t{}\t{}\t{}",
                f.name,
                layout.fields.offset(i).bytes(),
                l.size.bytes(),
                l.align.abi.bytes()
            ));
        }
        seen.insert(row);
    }
    Some(())
}

// One compiler invocation per wrapper process. A generic function can
// ask for size_of::<Owner<T, U>>() without ever naming Owner<Concrete, U>
// in HIR or in its instance arguments. Collect the concrete layouts rustc
// actually computes, including those requested after analysis. Keep HIR
// coverage too: rustc need not compute a layout for discarded expressions.
static QUERIED_CELLS: std::sync::Mutex<BTreeSet<String>> = std::sync::Mutex::new(BTreeSet::new());

struct Inspect {
    dir: PathBuf,
    cells: Option<PathBuf>,
}

impl Callbacks for Inspect {
    fn config(&mut self, c: &mut Config) {
        if self.dir.join("observe-cells").is_file() {
            c.override_queries = Some(|_, providers| {
                providers.queries.layout_of = |tcx, input| {
                    let result = (rustc_interface::DEFAULT_QUERY_PROVIDERS.queries.layout_of)(tcx, input);
                    if let Ok(layout) = result
                        && let rustc_middle::ty::Adt(record, args) = *layout.ty.kind()
                        && record.is_struct()
                        && args.len() == 2
                    {
                        // Measuring members may run this provider recursively.
                        // Never hold the lock while asking rustc a question.
                        let mut rows = BTreeSet::new();
                        cell_layout(tcx, layout.ty, &mut rows);
                        if !rows.is_empty() {
                            QUERIED_CELLS.lock().unwrap().extend(rows);
                        }
                    }
                    result
                };
            });
        }
        c.opts.unstable_opts.always_encode_mir = true;
        c.file_loader = Some(Box::new(Overlay(self.dir.join("overlay"))))
    }
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let krate = tcx.crate_name(LOCAL_CRATE);
        owned_types(tcx, &self.dir).unwrap();
        if self.dir.join(format!("{krate}.index")).is_file() {
            impl_index(tcx, &self.dir.join(format!("{krate}.impls"))).unwrap();
            markers(tcx, &self.dir.join(format!("{krate}.markers"))).unwrap();
        }
        let pending = self.dir.join(format!("{krate}.pending"));
        if self.dir.join("observe-widths").is_file() {
            let rows = widths::rows(tcx, raw_pos);
            fs::write(self.dir.join(format!("{krate}.widths")), rows.into_iter().collect::<Vec<_>>().join("\n"))
                .unwrap();
        }
        let mut data = io::BufWriter::new(fs::File::create_new(&pending).unwrap());
        writeln!(data, "U\t{krate}\t{:?}", tcx.stable_crate_id(LOCAL_CRATE)).unwrap();
        // The additional specialization check compares bindings. The two
        // full captures above it always collect every concrete item.
        let mut cells = self.dir.join("observe-cells").is_file().then(CellLayouts::default);
        if !self.dir.join("bindings-only").exists() {
            let mut mono = BTreeSet::new();
            for unit in tcx.collect_and_partition_mono_items(()).codegen_units {
                for item in unit.items().keys() {
                    if let Some(rows) = &mut cells
                        && let rustc_middle::mono::MonoItem::Fn(instance) = item
                    {
                        rows.call(tcx, instance.def_id(), instance.args);
                    }
                    let id = item.def_id();
                    mono.insert(format!("M\t{}\t{}\t{}", name(tcx, id), pos(tcx, tcx.def_span(id)), item));
                }
            }
            for line in mono {
                writeln!(data, "{line}").unwrap()
            }
        }
        let mut extra = self.dir.join("inventory").is_file().then(|| {
            let path = self.dir.join(format!("{krate}.platform"));
            let mut out = io::BufWriter::new(fs::File::create_new(path).unwrap());
            let mut base: Vec<_> = tcx.sess.internal_target_features.iter().map(|x| x.as_str()).collect();
            base.sort();
            writeln!(out, "baseline\t{krate}\t{}", base.join(",")).unwrap();
            for free in tcx.hir_crate_items(()).free_items() {
                let item = tcx.hir_item(free);
                if matches!(item.kind, hir::ItemKind::GlobalAsm { .. }) {
                    writeln!(out, "{}\tglobal-asm\t{}\t-\t", name(tcx, free.owner_id.to_def_id()), pos(tcx, item.span))
                        .unwrap();
                }
            }
            out
        });
        let mut environment = false;
        let mut unwind = BTreeSet::new();
        for owner in tcx.hir_body_owners() {
            let id = owner.to_def_id();
            let mut v = Refs {
                cells: cells.take(),
                tcx,
                ck: tcx.typeck(owner),
                edges: vec![],
                unwind: BTreeSet::new(),
                environment: false,
                platform: extra.as_ref().map(|_| BTreeSet::new()),
            };
            v.visit_expr(tcx.hir_body_owned_by(owner).value);
            cells = v.cells;
            environment |= v.environment;
            unwind.extend(v.unwind);
            let key = format!("{}\t{}", pos(tcx, tcx.def_span(id)), name(tcx, id));
            if let (Some(out), Some(mut rows)) = (&mut extra, v.platform) {
                let attrs = features(tcx, id);
                if !attrs.is_empty() {
                    rows.insert(format!("definition\t{}\t-\t{attrs}", pos(tcx, tcx.def_span(id))));
                }
                for record in rows {
                    writeln!(out, "{}\t{record}", name(tcx, id)).unwrap();
                }
            }
            writeln!(data, "D\t{key}").unwrap();
            for edge in v.edges {
                writeln!(data, "R\t{key}\t{edge}").unwrap()
            }
        }
        if let Some(CellLayouts { rows, .. }) = cells {
            QUERIED_CELLS.lock().unwrap().extend(rows);
            self.cells = Some(self.dir.join(format!("{krate}.cells")));
        }
        // Also inventory compile-time effects for workspace packages
        // nominated by the resolved std call, before proposing any edits.
        if environment {
            fs::write(self.dir.join(format!("{krate}.environment")), "").unwrap();
        }
        if !unwind.is_empty() {
            let mut out = fs::File::create_new(self.dir.join(format!("{krate}.unwind"))).unwrap();
            for target in unwind {
                writeln!(out, "{target}").unwrap();
            }
        }
        if environment || self.dir.join(format!("{krate}.watch")).is_file() {
            obligations(tcx, &self.dir.join(format!("{krate}.obligations"))).unwrap();
        }
        if let Some(mut out) = extra {
            out.flush().unwrap();
        }
        data.flush().unwrap();
        // Publish only complete records. Duplicate crate names must never
        // overwrite a trace from an earlier compiler process.
        fs::hard_link(&pending, self.dir.join(format!("{krate}.reach"))).unwrap();
        fs::remove_file(pending).unwrap();
        Compilation::Continue
    }
}
fn main() {
    let args = env::args().skip(1).collect::<Vec<_>>();
    if !args.iter().any(|s| s == "--target")
        || !args.iter().any(|s| s == "--crate-name")
        || args.iter().any(|s| s == "-")
    {
        panic!("{}", Command::new(&args[0]).args(&args[1..]).exec());
    }
    let root = PathBuf::from(env::var_os("REACH_DIR").unwrap());
    let mut inspect = Inspect { dir: root, cells: None };
    rustc_driver::run_compiler(&args, &mut inspect);
    if let Some(path) = inspect.cells {
        let mut out = fs::File::create_new(path).unwrap();
        for row in QUERIED_CELLS.lock().unwrap().iter() {
            writeln!(out, "{row}").unwrap();
        }
    }
}
