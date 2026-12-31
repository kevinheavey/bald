//! Specialize a local trait's own default body for a concrete slice or
//! str receiver, then compare it to the explicit method in the same crate.
use super::*;
use hir::def_id::DefId;
use rustc_middle::mir::{AggregateKind, Body, Rvalue, StatementKind};
use rustc_middle::ty::TypeFoldable;
use std::collections::{BTreeMap, HashMap, HashSet};

fn receiver<'tcx>(tcx: TyCtxt<'tcx>, def: DefId) -> Option<ty::TraitRef<'tcx>> {
    let tr = tcx.impl_trait_ref(def).skip_binder();
    (tr.def_id.is_local()
        && matches!(tr.self_ty().kind(), ty::Str | ty::Slice(_))
        && tcx.parent(def) == tcx.parent(tr.def_id)
        && tcx.def_kind(tcx.parent(def)) == DefKind::Mod)
        .then_some(tr)
}

fn defaults(tcx: TyCtxt<'_>, trait_id: DefId) -> impl Iterator<Item = DefId> {
    tcx.associated_items(trait_id)
        .in_definition_order()
        .filter(move |a| tcx.def_kind(a.def_id) == DefKind::AssocFn && a.defaultness(tcx).has_value())
        .map(|a| a.def_id)
}

pub fn declaration(tcx: TyCtxt<'_>, def: DefId) {
    let Some(tr) = receiver(tcx, def) else { return };
    for item in defaults(tcx, tr.def_id) {
        if tcx.associated_items(def).in_definition_order().any(|a| a.trait_item_def_id() == Some(item)) {
            continue;
        }
        let ident = |id| tcx.def_ident_span(id).map(|s| location(tcx, s)).unwrap_or_else(|| "expanded".into());
        println!(
            "receiver_default\t{}\t{}\t{}\t{}\t{}",
            location(tcx, tcx.def_span(def)),
            ident(tr.def_id),
            ident(item),
            tcx.item_name(item),
            tcx.def_path(def).to_string_no_crate_verbose()
        );
    }
}

// Compare within one compiler invocation, with fully qualified paths and
// the same level of MIR optimization. Ignore variable names, source spans
// and debug scopes. Include control-flow edges, drops and cleanup blocks.
pub(super) fn code(body: &Body<'_>) -> Vec<String> {
    let mut out = vec![format!("{} {:?}", body.arg_count, body.spread_arg)];
    for d in &body.local_decls {
        out.push(format!("{:?} {:?}", d.mutability, d.ty));
    }
    for bb in body.basic_blocks.iter() {
        out.push(format!("block {}", bb.is_cleanup));
        for s in &bb.statements {
            out.push(format!("{:?}", s.kind));
        }
        out.push(format!("{:?}", bb.terminator().kind));
    }
    out
}

pub(super) type Children = HashMap<DefId, HashSet<DefId>>;

pub(super) fn children(tcx: TyCtxt<'_>) -> Children {
    let mut children = Children::new();
    for def in tcx.hir_body_owners().map(|i| i.to_def_id()).chain(tcx.hir_free_items().map(|i| i.owner_id.to_def_id()))
    {
        if tcx.def_kind(def) != DefKind::Use {
            children.entry(tcx.parent(def)).or_default().insert(def);
        }
    }
    children
}

#[derive(Eq, PartialEq, Ord, PartialOrd)]
enum Child {
    Closure(u32),
    Function(String),
    Repeat(u32, u128),
    LocalMacro(u32, String),
}

// A private macro_rules definition has no run-time identity or MIR.
// Match its full declaration. Its expansions are still part of the
// enclosing MIR and independently subject to the child-item checks.
fn local_macro<'tcx>(tcx: TyCtxt<'tcx>, id: DefId) -> Option<&'tcx rustc_ast::DelimArgs> {
    let hir::Node::Item(item) = tcx.hir_node_by_def_id(id.expect_local()) else { return None };
    let hir::ItemKind::Macro(_, def, hir::def::MacroKinds::BANG) = item.kind else { return None };
    if !def.macro_rules || item.span.from_expansion() || !tcx.hir_attrs(item.hir_id()).is_empty() {
        return None;
    }
    Some(&def.body)
}

fn same_macro(tcx: TyCtxt<'_>, a: DefId, b: DefId) -> bool {
    let (Some(x), Some(y)) = (local_macro(tcx, a), local_macro(tcx, b)) else { return false };
    // The emitted method occupies one line to keep subsequent caller
    // locations stable. Compare the compiler's lexed tokens and groups.
    x.delim == y.delim
        && x.tokens.len() == y.tokens.len()
        && x.tokens.iter().zip(y.tokens.iter()).all(|(a, b)| a.eq_unspanned(b))
}

// In [value; 4], rustc gives 4 its own anonymous body. Match the
// literal by ordinal and value and still compare the full repeat in
// the method MIR. Other constant expressions remain unsupported.
fn literal_count(tcx: TyCtxt<'_>, id: DefId) -> Option<u128> {
    let local = id.expect_local();
    let body = tcx.hir_body_owned_by(local);
    let ExprKind::Lit(n) = body.value.kind else { return None };
    let rustc_ast::LitKind::Int(value, _) = n.node else { return None };
    let owner = tcx.local_def_id_to_hir_id(local);
    let hir::Node::ConstArg(arg) = tcx.parent_hir_node(owner) else { return None };
    let hir::Node::Expr(e) = tcx.parent_hir_node(arg.hir_id) else { return None };
    let ExprKind::Repeat(_, count) = e.kind else { return None };
    (!e.span.from_expansion() && !body.value.span.from_expansion() && count.hir_id == arg.hir_id).then_some(value.get())
}

// A nested function is a different item in the explicit implementation.
// Reject taking its address, reifying the item type, passing it through
// another body (even a closure), and unobserved or expanded definitions.
struct Direct<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    parent: DefId,
    functions: &'a HashSet<DefId>,
    called: HashSet<DefId>,
    valid: bool,
}

impl<'tcx> Visitor<'tcx> for Direct<'_, 'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::All;
    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }
    fn visit_path(&mut self, path: &hir::Path<'tcx>, id: hir::HirId) {
        if let Res::Def(DefKind::Fn, def) = path.res
            && self.functions.contains(&def)
        {
            self.valid &= !path.span.from_expansion()
                && matches!(self.tcx.parent_hir_node(id),
                    hir::Node::Expr(hir::Expr { kind: ExprKind::Call(callee, _), .. }) if id == callee.hir_id)
                && self.tcx.hir_enclosing_body_owner(id).to_def_id() == self.parent;
            self.called.insert(def);
        }
        intravisit::walk_path(self, path)
    }
}

// Local statics (including ones nested in a module) would silently
// duplicate state. Only leaf helpers and non-nested closures qualify.
fn members(tcx: TyCtxt<'_>, children: &Children, parent: DefId) -> Option<BTreeMap<Child, DefId>> {
    let mut out = BTreeMap::new();
    let mut functions = HashSet::new();
    for &child in children.get(&parent).into_iter().flatten() {
        let index = tcx.def_key(child).disambiguated_data.disambiguator;
        let key = match tcx.def_kind(child) {
            DefKind::Closure => Child::Closure(index),
            DefKind::AnonConst => Child::Repeat(index, literal_count(tcx, child)?),
            DefKind::Macro(_) => Child::LocalMacro(index, tcx.item_name(child).to_string()),
            DefKind::Fn if tcx.generics_of(child).count() == 0 && !tcx.def_span(child).from_expansion() => {
                functions.insert(child);
                Child::Function(tcx.item_name(child).to_string())
            }
            _ => return None,
        };
        if children.contains_key(&child) || out.insert(key, child).is_some() {
            return None;
        }
    }
    if !functions.is_empty() {
        let mut check = Direct { tcx, parent, functions: &functions, called: HashSet::new(), valid: true };
        check.visit_body(tcx.hir_body_owned_by(parent.expect_local()));
        if !check.valid || check.called != functions {
            return None;
        }
    }
    Some(out)
}

pub(super) fn compare<'tcx>(
    tcx: TyCtxt<'tcx>,
    source: ty::GenericArgsRef<'tcx>,
    base: ty::GenericArgsRef<'tcx>,
    decl: DefId,
    def: DefId,
    children: &Children,
) -> bool {
    if ty::InstanceKind::Item(decl).requires_caller_location(tcx)
        != ty::InstanceKind::Item(def).requires_caller_location(tcx)
    {
        return false;
    }
    let Some(from) = members(tcx, children, decl) else { return false };
    let Some(to) = members(tcx, children, def) else { return false };
    if !from.keys().eq(to.keys()) {
        return false;
    }
    let pairs = from.iter().map(|(i, &a)| (a, to[i])).collect::<HashMap<_, _>>();
    let n = base.len();
    // Replace the original generic prefix with its concrete instantiation.
    // Method-specific generics and closure parameters follow the parent.
    // When a closure type points to its original definition, rebase just
    // that identity and the parent arguments. Keep its signature, captures
    // and kind intact.
    for (a, b) in std::iter::once((decl, def)).chain(from.iter().map(|(i, &v)| (v, to[i]))) {
        if matches!(tcx.def_kind(a), DefKind::Macro(_)) {
            if !same_macro(tcx, a, b) {
                return false;
            }
            continue;
        }
        if tcx.def_kind(a) == DefKind::AnonConst {
            // Literal counts agree in the child keys.
            continue;
        }
        let actual = ty::GenericArgs::identity_for_item(tcx, b);
        let args = if a != decl && tcx.def_kind(a) == DefKind::Fn {
            // A function item in a block does not inherit the outer
            // method's generic parameters. Check its own signature too.
            // Elided lifetimes are bound by a definition-local name.
            // Preserve their positions and sharing, dropping only names.
            let sig = |id: DefId| tcx.anonymize_bound_vars(tcx.fn_sig(id).instantiate_identity().skip_norm_wip());
            if sig(a) != sig(b) {
                return false;
            }
            actual
        } else {
            tcx.mk_args_from_iter(source.iter().chain(actual.iter().skip(n)))
        };
        if args.len() != tcx.generics_of(a).count() {
            return false;
        }
        let mut folder = ty::BottomUpFolder {
            tcx,
            lt_op: |r| r,
            ct_op: |c| c,
            ty_op: |ty: ty::Ty<'tcx>| {
                if let ty::Closure(id, captured) = ty.kind()
                    && let Some(&new) = pairs.get(id)
                    && captured.starts_with(source)
                {
                    let args = tcx.mk_args_from_iter(base.iter().chain(captured.iter().skip(source.len())));
                    ty::Ty::new_closure(tcx, new, args)
                } else if let ty::FnDef(id, args) = ty.kind()
                    && let Some(&new) = pairs.get(id)
                    && args.skip_binder().is_empty()
                {
                    ty::Ty::new_fn_def(tcx, new, *args)
                } else {
                    ty
                }
            },
        };
        let originals = std::iter::once(tcx.optimized_mir(a)).chain(tcx.promoted_mir(a).iter());
        let rewritten = std::iter::once(tcx.optimized_mir(b)).chain(tcx.promoted_mir(b).iter());
        if tcx.promoted_mir(a).len() != tcx.promoted_mir(b).len() {
            return false;
        }
        for (x, y) in originals.zip(rewritten) {
            let mut expected =
                ty::EarlyBinder::bind(tcx, x.clone()).instantiate(tcx, args).skip_norm_wip().fold_with(&mut folder);
            // MIR stores the closure constructor's identity separately
            // from its result type. Rebase that same, paired definition
            // without touching the capture operands or their order.
            for block in expected.basic_blocks_mut() {
                for stmt in &mut block.statements {
                    if let StatementKind::Assign(assign) = &mut stmt.kind
                        && let Rvalue::Aggregate(kind, _) = &mut assign.1
                        && let AggregateKind::Closure(id, captured) = &mut **kind
                        && let Some(&new) = pairs.get(id)
                    {
                        if !captured.starts_with(source) {
                            return false;
                        }
                        *id = new;
                        *captured = tcx.mk_args_from_iter(base.iter().chain(captured.iter().skip(source.len())));
                    }
                }
            }
            if code(&expected) != code(y) {
                return false;
            }
        }
    }
    true
}

pub struct Inspect;
impl Callbacks for Inspect {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        locations::inspect(tcx);
        let children = children(tcx);
        for i in tcx.hir_free_items() {
            let id = i.owner_id.to_def_id();
            if !matches!(tcx.def_kind(id), DefKind::Impl { of_trait: true }) {
                continue;
            }
            let Some(tr) = receiver(tcx, id) else { continue };
            for decl in defaults(tcx, tr.def_id) {
                let Some(item) =
                    tcx.associated_items(id).in_definition_order().find(|a| a.trait_item_def_id() == Some(decl))
                else {
                    continue;
                };
                let matched = ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!(compare(
                    tcx,
                    tr.args,
                    ty::GenericArgs::identity_for_item(tcx, id),
                    decl,
                    item.def_id,
                    &children
                )));
                println!(
                    "checked\t{}\t{}\t{matched}",
                    tcx.def_path(id).to_string_no_crate_verbose(),
                    tcx.item_name(decl)
                );
            }
        }
        println!("default-complete");
        Compilation::Stop
    }
}
