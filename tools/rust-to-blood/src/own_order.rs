//! Trees ordered by the `cmp` that a type of the crate has of its own, and hash tables of keys with an `eq`
//! and a `hash` of their own.
use crate::exprs::braces;
use crate::tr::{FnOut, R, Tr};
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use std::collections::BTreeSet;

impl<'tcx> Tr<'tcx> {
    /// Gives a type of the crate the order that its own `cmp` says. Blood's trees then find and list as Rust's.
    pub fn own_order(&mut self, t: Ty<'tcx>, span: Span) -> R<bool> {
        let tcx = self.tcx;
        // A copy of a key is the same key.
        let ty::Adt(def, args) = t.kind() else {
            return Ok(false);
        };
        if !def.did().is_local() || !args.is_empty() || !self.is_copy(t) || self.refers(t) {
            return Ok(false);
        }
        let method = tcx.get_diagnostic_item(rustc_span::sym::Ord).and_then(|of| {
            tcx.associated_items(of).in_definition_order().find(|i| i.is_fn() && i.name().as_str() == "cmp")
        });
        let Some(method) = method else {
            return Ok(false);
        };
        let found = ty::Instance::try_resolve(tcx, self.env(), method.def_id, tcx.mk_args(&[t.into()]));
        let Some(found) = found.ok().flatten() else {
            return Ok(false);
        };
        let derived = tcx.opt_parent(found.def_id()).is_none_or(|p| tcx.is_automatically_derived(p));
        if derived || !found.def_id().is_local() {
            return Ok(false);
        }
        let shown = self.ty(t, span)?;
        let name = format!("{shown}.in_order");
        if self.fns.iter().any(|f| f.name == name) {
            return Ok(true);
        }
        let cmp = self.lone_instance(found.def_id(), found.args, span)?;
        self.fns.push(FnOut {
            name: name.clone(),
            head: format!(
                "impl std.Ord for {shown} {{\nfn cmp(a: {shown}, b: {shown}) -> std.Ordering {{ {name}(a, b) }}\nfn unordered(_v: {shown}) -> bool {{ false }}\n}}\n\npub fn {name}(a: {shown}, b: {shown})"
            ),
            result: " -> Ordering".into(),
            body: braces(&[format!("{cmp}(a, b)")]),
            calls: BTreeSet::from([cmp]),
            needs: BTreeSet::new(),
        });
        Ok(true)
    }

    /// The function that a type of the crate has for a method of `Eq` or `Hash`, if it is written by hand.
    fn by_hand(&mut self, of: DefId, name: &str, args: &[ty::GenericArg<'tcx>], span: Span) -> R<Option<String>> {
        let tcx = self.tcx;
        let method = tcx.associated_items(of).in_definition_order().find(|i| i.is_fn() && i.name().as_str() == name);
        let Some(method) = method else {
            return Ok(None);
        };
        let found = ty::Instance::try_resolve(tcx, self.env(), method.def_id, tcx.mk_args(args));
        let Some(found) = found.ok().flatten() else {
            return Ok(None);
        };
        let derived = tcx.opt_parent(found.def_id()).is_none_or(|p| tcx.is_automatically_derived(p));
        if derived || !found.def_id().is_local() {
            return Ok(None);
        }
        self.lone_instance(found.def_id(), found.args, span).map(Some)
    }

    /// `rustc_hash::FxHasher`, if the crate knows it.
    fn fx_hasher(&self) -> Option<Ty<'tcx>> {
        let tcx = self.tcx;
        let hashing = tcx.crates(()).iter().find(|&&c| tcx.crate_name(c).as_str() == "rustc_hash")?;
        let found = tcx.module_children(hashing.as_def_id()).iter().find(|c| c.ident.name.as_str() == "FxHasher")?;
        Some(tcx.type_of(found.res.opt_def_id()?).instantiate_identity().skip_norm_wip())
    }

    /// Gives a key of the crate its own `eq` and `hash`. The numbers differ from Rust's, whose tables
    /// have a hasher of their own; equal keys have equal numbers with each.
    pub fn own_hash(&mut self, t: Ty<'tcx>, span: Span) -> R<bool> {
        let tcx = self.tcx;
        if !matches!(t.kind(), ty::Adt(def, _) if def.did().is_local()) || self.derived_eq(t) {
            return Ok(false);
        }
        let shown = self.ty(t, span)?;
        let name = format!("{shown}.own_hash");
        if self.fns.iter().any(|f| f.name == name) {
            return Ok(true);
        }
        let traits = (tcx.lang_items().eq_trait(), tcx.get_diagnostic_item(rustc_span::sym::Hash));
        let ((Some(eq), Some(hash)), Some(hasher)) = (traits, self.fx_hasher()) else {
            return Ok(false);
        };
        let Some(eq) = self.by_hand(eq, "eq", &[t.into(), t.into()], span)? else {
            return Ok(false);
        };
        let Some(hash) = self.by_hand(hash, "hash", &[t.into(), hasher.into()], span)? else {
            return Ok(false);
        };
        self.fns.push(FnOut {
            name: name.clone(),
            head: format!(
                "impl std.Eq for {shown} {{\nfn eq(a: {shown}, b: {shown}) -> bool {{ {eq}(a, b) }}\n}}\n\nimpl std.Hash for {shown} {{\nfn hash(a: {shown}) -> u64 {{ {name}(a) }}\n}}\n\npub fn {name}(a: {shown})"
            ),
            result: " -> u64".into(),
            body: braces(&[
                "let hasher: rs.FxHasher = rs.FxHasher.new()".into(),
                format!("{hash}(a, mut hasher)"),
                "rs.FxHasher.finish(hasher)".into(),
            ]),
            calls: BTreeSet::from([eq, hash]),
            needs: BTreeSet::new(),
        });
        Ok(true)
    }
}
