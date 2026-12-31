//! Collect types, layouts and uses from the actual core definitions.
use super::{DefKind, Res, TyCtxt, hir, intravisit, location, ty};
use hir::def_id::DefId;
use std::collections::{BTreeMap, HashMap, HashSet};

// A module or glob import reveals no function names. Resolve actual uses
// in bodies as well, including aliases and macro expansions. In particular,
// do not offer a reduced glob when a used core operation would disappear.
struct Calls<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    functions: &'a HashMap<DefId, rustc_span::Symbol>,
    uses: BTreeMap<String, usize>,
    controls: super::vector_controls::Capture,
}

impl<'tcx> intravisit::Visitor<'tcx> for Calls<'_, 'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::All;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    fn visit_item(&mut self, item: &'tcx hir::Item<'tcx>) {
        if !matches!(item.kind, hir::ItemKind::Use(_)) {
            intravisit::walk_item(self, item);
        }
    }

    fn visit_path(&mut self, path: &hir::Path<'tcx>, _id: hir::HirId) {
        if let Res::Def(DefKind::Fn, d) = path.res
            && let Some(name) = self.functions.get(&d)
        {
            *self.uses.entry(name.to_string()).or_default() += 1;
        }
        intravisit::walk_path(self, path);
    }

    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        if let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = e.kind
            && let Res::Def(DefKind::Fn, d) = path.res
            && let Some(name) = self.functions.get(&d)
            && self.tcx.generics_of(d).count() != 0
        {
            if self.controls.record(self.tcx, e, path, name.as_str()).is_none() {
                println!("vector_control\t{name}\t?\t{}", location(self.tcx, e.span));
            }
        }
        intravisit::walk_expr(self, e);
    }
}

fn record(tcx: TyCtxt<'_>) -> Option<()> {
    let core = tcx.get_diagnostic_item(rustc_span::sym::From)?.krate;
    let arch = super::external_module(tcx, core.as_def_id(), "arch")?;
    let namespace = super::external_module(tcx, arch, "x86_64")?;
    let mut names = HashMap::new();
    let mut functions = HashMap::new();
    for child in tcx.module_children(namespace).iter() {
        if let Res::Def(DefKind::Fn, def) = child.res
            && child.vis.is_public()
            && def.krate == core
        {
            functions.insert(def, child.ident.name);
        }
        let Res::Def(DefKind::Struct, def) = child.res else { continue };
        if !child.vis.is_public() || def.krate != core || tcx.generics_of(def).count() != 0 {
            continue;
        }
        let t = tcx.type_of(def).instantiate_identity().skip_norm_wip();
        if !t.is_simd() {
            continue;
        }
        names.insert(def, (child.ident.name, t));
    }
    let mut found = false;
    let mut local_glob = false;
    for id in tcx.hir_free_items() {
        let item = tcx.hir_item(id);
        let hir::ItemKind::Use(tree) = item.kind else { continue };
        if item.span.from_expansion() {
            continue;
        }
        // A module may collect the architecture glob and its own functions
        // and then import both in its parent. Keep the second use intact.
        // Resolving a name to core does not mean its spelling starts there.
        let prefix = tree.prefix.segments;
        let parent =
            if matches!(tree.kind, hir::UseKind::Single(_)) { prefix.iter().rev().nth(1) } else { prefix.last() };
        let local = parent.is_some_and(|s| matches!(s.res,Res::Def(DefKind::Mod,id) if id.is_local()));
        let hidden = matches!(tree.kind, hir::UseKind::Glob)
            && tree.prefix.res.type_ns == Some(Res::Def(DefKind::Mod, namespace))
            && tcx.visibility(id.owner_id).is_public();
        local_glob |= hidden;
        let scope = if local {
            "via"
        } else if hidden {
            "glob"
        } else {
            "direct"
        };
        for res in tree.resolutions() {
            if let Some(Res::Def(_, d)) = res.type_ns
                && (d == namespace || names.contains_key(&d))
            {
                let name = if d == namespace { "x86_64" } else { names[&d].0.as_str() };
                println!("vector_import\t{}\t{scope}\t{}", location(tcx, item.span), name);
                found = true;
            }
            if let Some(Res::Def(DefKind::Fn, d)) = res.value_ns
                && let Some(name) = functions.get(&d)
            {
                println!("vector_import\t{}\t{scope}\t{}", location(tcx, item.span), name);
                found = true;
            }
        }
    }
    if !found {
        return Some(());
    }
    if local_glob {
        // MIR only describes actual references. A reduced glob must not
        // remove any downstream spelling, even through a second re-export.
        let mut members =
            tcx.module_children(namespace).iter().filter_map(|child| child.res.opt_def_id()).collect::<HashSet<_>>();
        members.insert(namespace);
        let visible = tcx.effective_visibilities(());
        let modules = tcx.hir_free_items().filter_map(|i| {
            let local = i.owner_id.def_id;
            (tcx.def_kind(local) == DefKind::Mod && visible.is_exported(local)).then_some(local)
        });
        for module in std::iter::once(hir::def_id::CRATE_DEF_ID).chain(modules) {
            if tcx
                .module_children_local(module)
                .iter()
                .any(|m| m.vis.is_public() && m.res.opt_def_id().is_some_and(|id| members.contains(&id)))
            {
                println!("vector_export");
                break;
            }
        }
    }
    super::inspect_foreign(tcx, "vector_foreign", "vector_foreign", |t| t.is_simd());
    let mut calls = Calls { tcx, functions: &functions, uses: BTreeMap::new(), controls: Default::default() };
    tcx.hir_walk_toplevel_module(&mut calls);
    calls.controls.finish(tcx);
    for (name, count) in calls.uses {
        println!("vector_use\t{name}\t{count}");
    }
    let env = ty::TypingEnv::fully_monomorphized();
    let mut names = names.into_iter().collect::<Vec<_>>();
    names.sort_by_cached_key(|(_, (name, _))| name.to_string());
    for (def, (name, t)) in names {
        let (n, lane) = t.simd_size_and_type(tcx);
        let layout = tcx.layout_of(env.as_query_input(t)).ok()?;
        let size = layout.size.bytes();
        let align = layout.align.abi.bytes();
        println!("vector_type\t{name}\t{lane}\t{n}\t{size}\t{align}\t{}", tcx.def_path_str(def));
    }
    println!("vector_types_complete");
    Some(())
}

pub fn inspect(tcx: TyCtxt<'_>) {
    record(tcx);
}
