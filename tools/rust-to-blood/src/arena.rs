//! The storage of one link: `bald_arena_core` and what `bald_input_storage` builds on it.
//!
//! Both rest on raw memory. Their structs keep the fields that have a Blood form. Of the others
//! nothing can be asked but through the functions of these crates, so one that reads such a
//! field is refused there.
use crate::exprs::{Clo, Cx, Var};
use crate::host::Dropped;
use crate::tr::{R, Tr, no};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::thir::{self, ExprId, ExprKind};
use rustc_middle::ty::GenericArgsRef;
use rustc_middle::ty::consts::ConstExt;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use std::collections::HashSet;

/// The structs, with all of their fields. One without a Blood form has a `-` before its name.
const STRUCTS: &[(&str, &[(&str, &str)])] = &[
    (
        "bald_arena_core::StorageOwner",
        &[
            ("-id", "usize"),
            ("arena_counter", "std::option::Option<std::sync::Arc<bald_arena_counter::ArenaCounter>>"),
            ("inner", "std::sync::Arc<bald_arena_core::StorageOwnerInner>"),
        ],
    ),
    (
        "bald_arena_core::StorageOwnerInner",
        &[
            ("-owned", "std::sync::atomic::Atomic<*mut bald_arena_core::OwnedHeader>"),
            ("-name_hash", "bald_input_name::NameHashContext"),
            ("one_shot", "bool"),
            ("-mappings", "std::sync::atomic::Atomic<*mut bald_arena_core::Mapping>"),
        ],
    ),
    (
        "bald_input_storage::LinkStorage",
        &[("owner", "bald_arena_core::StorageOwner"), ("parse", "std::sync::Arc<bald_input_policy::ParsePolicy>")],
    ),
    (
        "bald_input_policy::ParsePolicy",
        &[
            ("gc_names", "std::sync::atomic::Atomic<bool>"),
            ("defer_debug", "std::sync::atomic::Atomic<bool>"),
            ("overlap_debug", "std::sync::atomic::Atomic<bool>"),
            ("dependent_libraries", "std::sync::atomic::Atomic<bool>"),
            ("gcc_offload", "std::sync::atomic::Atomic<bool>"),
            ("ifunc_definitions", "std::sync::atomic::Atomic<bool>"),
            ("lld", "std::sync::atomic::Atomic<bool>"),
            ("relocatable_lto", "std::sync::atomic::Atomic<bool>"),
            ("relocatable_output", "std::sync::atomic::Atomic<bool>"),
            (
                "-native_names",
                "bald_par::Once<bald_par::Mutex<std::vec::Vec<bald_input_origin::native::Registration>>>",
            ),
            ("-name_classes", "bald_par::Once<bald_input_policy::NameClassifier>"),
            ("stale_name_classes", "std::sync::atomic::Atomic<bool>"),
            (
                "-section_hints",
                "bald_par::Once<(bool, for<'a, 'b, 'c> fn(&'a bald_elf_abi::Shdr, &'b [u8], u16, &'c str, bool) -> u32)>",
            ),
            ("-name_keys", "bald_par::Mutex<bald_input_policy::NameKeys>"),
            ("-name_tables", "bald_input_policy::Published"),
        ],
    ),
    // The decoded rows are kept in the storage, at an address.
    (
        "bald_input_relocations::lazy::LazyRelocations",
        &[
            ("target", "u32"),
            ("encoding", "bald_input_relocations::lazy::LazyEncoding<'_>"),
            ("storage", "&bald_input_storage::LinkStorage"),
            ("-decoded", "std::sync::atomic::Atomic<*mut ()>"),
        ],
    ),
];

/// The functions that Blood's arena replaces, with their types.
const FUNCTIONS: &[(&str, &str)] = &[
    ("bald_arena_core::StorageOwner::with_policy", "fn() -> bald_arena_core::StorageOwner"),
    ("bald_arena_core::StorageOwner::retain", "for<'a> fn(&'a bald_arena_core::StorageOwner, T) -> &'a T"),
    ("bald_arena_core::StorageOwner::retain_no_drop", "fn(&'link bald_arena_core::StorageOwner, T) -> &'link T"),
    (
        "bald_arena_core::StorageOwner::retain_borrowed",
        "unsafe fn(&'link bald_arena_core::StorageOwner, T) -> &'link T",
    ),
    (
        "bald_arena_core::StorageOwner::retain_copy_slice",
        "fn(&'link bald_arena_core::StorageOwner, std::vec::Vec<T>) -> &'link [T]",
    ),
    (
        "bald_arena_core::StorageOwner::retain_no_drop_slice",
        "fn(&'link bald_arena_core::StorageOwner, std::vec::Vec<T>) -> &'link [T]",
    ),
    (
        "bald_input_storage::LinkStorage::with_arena",
        "fn(&'link bald_input_storage::LinkStorage, impl for<'arena> FnOnce(&mut LinkArena<'arena, 'link>) -> R) -> R",
    ),
    (
        "bald_input_storage::LinkArena::alloc",
        "for<'a> fn(&'a mut bald_input_storage::LinkArena<'arena, 'link>, usize) -> &'link mut [u8]",
    ),
    (
        "bald_input_storage::LinkArena::alloc_filled",
        "for<'a> fn(&'a mut bald_input_storage::LinkArena<'arena, 'link>, usize) -> &'link mut [u8]",
    ),
    (
        "bald_input_storage::LinkArena::aligned_copy",
        "for<'a, 'b> fn(&'a mut bald_input_storage::LinkArena<'arena, 'link>, &'b [u8]) -> &'link [u8]",
    ),
    (
        "bald_input_storage::LinkArena::boxed",
        "for<'a> fn(&'a mut bald_input_storage::LinkArena<'arena, 'link>, T) -> &'link mut T",
    ),
    (
        "bald_input_storage::LinkArena::boxed_no_drop",
        "for<'a> fn(&'a mut bald_input_storage::LinkArena<'arena, 'link>, T) -> &'link mut T",
    ),
    (
        "bald_input_storage::LinkArena::boxed_borrowed",
        "for<'a> unsafe fn(&'a mut bald_input_storage::LinkArena<'arena, 'link>, T) -> &'link mut T",
    ),
    (
        "bald_input_storage::LinkArena::slice",
        "for<'a> fn(&'a mut bald_input_storage::LinkArena<'_, 'link>, usize, T) -> &'link mut [T]",
    ),
    (
        "bald_input_storage::LinkArena::slice_with",
        "for<'a> fn(&'a mut bald_input_storage::LinkArena<'_, 'link>, usize, impl FnMut(usize) -> T) -> &'link mut [T]",
    ),
    (
        "bald_input_storage::LinkArena::slice_zeroed",
        "for<'a> fn(&'a mut bald_input_storage::LinkArena<'arena, 'link>, usize) -> &'link mut [T]",
    ),
    (
        "bald_input_storage::LinkArena::slice_sparse_prefault",
        "for<'a> fn(&'a mut bald_input_storage::LinkArena<'arena, 'link>, usize) -> &'link mut [T]",
    ),
    (
        "bald_input_storage::LinkArena::slice_parallel_prefault",
        "for<'a, 'b> fn(&'a mut bald_input_storage::LinkArena<'arena, 'link>, &'b bald_par::Par, usize) -> &'link mut [T]",
    ),
    (
        "bald_input_storage::LinkArena::copy_slice",
        "for<'a, 'b> fn(&'a mut bald_input_storage::LinkArena<'_, 'link>, &'b [T]) -> &'link mut [T]",
    ),
];

/// The service that keeps values to the end of the program.
const ARENA: &str = "std.mem.Arena";

impl<'tcx> Tr<'tcx> {
    fn storage_struct(&self, def: ty::AdtDef<'tcx>) -> Option<&'static [(&'static str, &'static str)]> {
        if !def.did().is_local() || !def.is_struct() {
            return None;
        }
        let path = self.path(def.did());
        STRUCTS.iter().find(|s| s.0 == path).map(|s| s.1)
    }

    /// Stop if these structs are no longer what the table says.
    pub fn check_storage(&self) {
        let mut crates = HashSet::new();
        let mut unseen: Vec<_> = STRUCTS.iter().map(|s| s.0).chain(FUNCTIONS.iter().map(|f| f.0)).collect();
        let changed = |path: &str, found: String, known: String| {
            assert!(found == known, "`{path}` has changed, so src/arena.rs must:\n{found}\nnot\n{known}");
        };
        for id in self.tcx.hir_crate_items(()).definitions() {
            if self.tcx.def_kind(id) == DefKind::Mod {
                crates.insert(self.path(id.to_def_id()));
            }
            if let Some(path) = self.storage_function(id.to_def_id()) {
                unseen.retain(|p| *p != path);
                let known = FUNCTIONS.iter().find(|f| f.0 == path).unwrap().1;
                let found = self.tcx.fn_sig(id).instantiate_identity().skip_norm_wip();
                changed(path, found.to_string(), known.to_owned());
            }
            if self.tcx.def_kind(id) != DefKind::Struct {
                continue;
            }
            let def = self.tcx.adt_def(id);
            let Some(known) = self.storage_struct(def) else { continue };
            let path = self.path(def.did());
            unseen.retain(|p| *p != path);
            let found: Vec<_> = def.all_fields().map(|f| format!("{}: {}", f.name, self.shown_type(f))).collect();
            let known: Vec<_> =
                known.iter().map(|(name, t)| format!("{}: {t}", name.trim_start_matches('-'))).collect();
            changed(&path, found.join("\n"), known.join("\n"));
        }
        unseen.retain(|p| crates.contains(p.split("::").next().unwrap()));
        assert!(unseen.is_empty(), "src/arena.rs must change, because these are gone: {unseen:?}");
    }

    fn shown_type(&self, f: &ty::FieldDef) -> String {
        let t = self.tcx.type_of(f.did).instantiate_identity().skip_norm_wip();
        let t = self
            .tcx
            .normalize_erasing_regions(ty::TypingEnv::post_analysis(self.tcx, f.did), ty::Unnormalized::new_wip(t));
        t.to_string()
    }

    /// Whether a field of these structs is left out in Blood.
    pub fn is_left_out(&self, f: &ty::FieldDef) -> bool {
        let Some(of) = self.tcx.opt_parent(f.did) else { return false };
        if !f.did.is_local() || self.tcx.def_kind(of) != DefKind::Struct {
            return false;
        }
        let known = self.storage_struct(self.tcx.adt_def(of));
        known.is_some_and(|k| k.iter().any(|(name, _)| name.strip_prefix('-') == Some(f.name.as_str())))
    }

    /// Whether nothing can see the end of a value, although its type has a destructor: what
    /// that would drop is refused where it is given to the storage.
    pub fn ends_unseen(&self, def: ty::AdtDef<'tcx>) -> bool {
        self.storage_struct(def).is_some()
    }

    /// Refuse a field that is left out.
    pub fn kept_field(&self, f: &ty::FieldDef, span: Span) -> R<()> {
        if self.is_left_out(f) {
            return no(span, format!("the field `{}` of `{}`", f.name, self.path(self.tcx.parent(f.did))));
        }
        Ok(())
    }

    /// The fields that a type has in Blood.
    pub fn kept_fields(&self, def: ty::AdtDef<'tcx>) -> impl Iterator<Item = &'tcx ty::FieldDef> {
        def.all_fields().filter(|f| !self.is_left_out(f))
    }

    /// The function of these crates that Blood's arena replaces.
    fn storage_function(&self, def: DefId) -> Option<&'static str> {
        if !def.is_local() || self.tcx.def_kind(def) != DefKind::AssocFn {
            return None;
        }
        let of = self.tcx.inherent_impl_of_assoc(def)?;
        let of = self.tcx.type_of(of).instantiate_identity().skip_norm_wip().ty_adt_def()?;
        let path = format!("{}::{}", self.path(of.did()), self.tcx.item_name(def));
        FUNCTIONS.iter().find(|f| f.0 == path).map(|f| f.0)
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The fields given to a struct, without those that are left out. Such a one must be given
    /// its empty default.
    pub fn given_fields<'a>(&self, adt: &'a thir::AdtExpr<'tcx>) -> R<Vec<&'a thir::FieldExpr>> {
        let variant = adt.adt_def.variant(adt.variant_index);
        let mut kept = Vec::new();
        for given in &adt.fields {
            let field = &variant.fields[given.name];
            if !self.tr.is_left_out(field) {
                kept.push(given);
                continue;
            }
            let empty = match &self.thir[self.peel(given.expr)].kind {
                ExprKind::Call { fun, args, .. } if args.is_empty() => match self.et(*fun).kind() {
                    ty::FnDef(def, _) => self.tr.tcx.item_name(*def).as_str() == "default",
                    _ => false,
                },
                _ => false,
            };
            if !empty {
                self.tr.kept_field(field, self.span(given.expr))?;
            }
        }
        Ok(kept)
    }

    /// A call that Blood's arena answers: the place of what the storage keeps, or a value.
    ///
    /// Blood gives a slice of the arena only where it is made, so it can't be made in a function.
    pub fn storage_call(
        &mut self,
        def: DefId,
        generic: GenericArgsRef<'tcx>,
        args: &[ExprId],
        span: Span,
    ) -> R<Option<String>> {
        let Some(path) = self.tr.storage_function(def) else { return Ok(None) };
        let method = path.rsplit("::").next().unwrap();
        if method == "with_policy" {
            let one_shot = self.mono(generic.const_at(0)).try_to_leaf().and_then(|b| b.try_to_bool().ok());
            let Some(one_shot) = one_shot else { return no(span, "a storage of this kind") };
            let made = self.tr.signature(def, generic).output();
            let ty::Adt(owner, _) = made.kind() else { return no(span, "a storage of this kind") };
            let inner = owner.all_fields().find(|f| f.name.as_str() == "inner").unwrap();
            let inner_type = self.tr.tcx.type_of(inner.did).instantiate_identity().skip_norm_wip();
            let owner = self.tr.ty(made, span)?;
            let shared = self.tr.ty(self.tr.shared_of(inner_type).unwrap(), span)?;
            let inner = format!("{shared} {{ one_shot: {one_shot} }}");
            let inner = self.shared_made(inner_type, Some(&inner), span)?.unwrap();
            return Ok(Some(format!("{owner} {{ arena_counter: .None, inner: {inner} }}")));
        }
        if !self.is_path_to_storage(args[0]) {
            return no(span, "a storage that is made for a call");
        }
        if method == "with_arena" {
            return self.with_arena(args[1], span).map(Some);
        }
        if self.loops.iter().any(|l| l.collects) {
            // Blood takes the values of all rounds for one, which a list can't get twice.
            return no(span, "a value that the storage keeps, made in a loop");
        }
        let of = generic.types().next().map(|t| self.mono(t));
        let bytes = self.tr.tcx.types.u8;
        let kept = match method {
            "retain" | "retain_no_drop" | "retain_borrowed" | "boxed" | "boxed_no_drop" | "boxed_borrowed" => {
                let value = self.val(args[1])?;
                self.store_one(&value, of.unwrap(), span)?
            }
            "retain_copy_slice" | "retain_no_drop_slice" => {
                let rows = self.val(args[1])?;
                self.store_rows(&rows, of.unwrap(), span)?
            }
            "copy_slice" | "aligned_copy" => {
                let from = self.val(args[1])?;
                self.store_rows(&format!("std.slice.to_vec({from})"), of.unwrap_or(bytes), span)?
            }
            "slice" => {
                let texts = self.operands(&args[1..], |cx, _, e| cx.val(e))?;
                self.store_rows(&format!("Vec.filled({}, {})", texts[0], texts[1]), of.unwrap(), span)?
            }
            "slice_with" => {
                let of = of.unwrap();
                let count = self.val(args[1])?;
                let count = self.temp("count", "u64", &count);
                let make = self.closure_of(args[2])?;
                let shown = self.tr.ty(of, span)?;
                let rows = self.temp("rows", &format!("Vec<{shown}>"), "[]");
                let at = self.fresh("i");
                let usize = self.tr.tcx.types.usize;
                let (lines, ()) = self.buffer(|cx| {
                    let row = cx.apply(&make, vec![(at.clone(), usize)], span)?;
                    let row = cx.stored(&row, of, span)?;
                    cx.push(format!("{rows}.push({row})"));
                    Ok(())
                })?;
                self.push(format!("for {at} in 0..{count} {}", crate::exprs::braces(&lines)));
                self.store_rows(&rows, of, span)?
            }
            _ => {
                // How the pages of the arena are touched first can't be observed.
                let of = of.unwrap_or(bytes);
                let count = self.val(*args.last().unwrap())?;
                let zero = self.all_zero(of, span)?;
                self.store_rows(&format!("Vec.filled({count}, {zero})"), of, span)?
            }
        };
        Ok(Some(kept))
    }

    /// Whether a variable can hold views in something, such as a list, and get more of them.
    /// One that is a view itself can only be pointed elsewhere, which Blood follows.
    pub fn can_collect(&self) -> bool {
        self.vars.keys().any(|&id| {
            let t = self.tr.tcx.typeck(id.owner.def_id).node_type_opt(id);
            t.is_none_or(|t| {
                let t = self.mono(t);
                (self.is_mutable(id) || t.ref_mutability() == Some(ty::Mutability::Mut))
                    && self.tr.holds_view(t.peel_refs())
            })
        })
    }

    /// Whether evaluating this does nothing but name a storage or its arena.
    fn is_path_to_storage(&self, e: ExprId) -> bool {
        match &self.thir[self.peel(e)].kind {
            ExprKind::VarRef { .. } | ExprKind::UpvarRef { .. } => true,
            ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } => self.is_path_to_storage(*arg),
            ExprKind::Field { lhs, .. } => self.is_path_to_storage(*lhs),
            ExprKind::Call { fun, args, .. } => match self.et(*fun).kind() {
                ty::FnDef(def, _) => {
                    self.tr.tcx.item_name(*def).as_str() == "deref" && self.is_path_to_storage(args[0])
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// `storage.with_arena(|arena| body)`: the body itself, in which only calls name the arena.
    fn with_arena(&mut self, body: ExprId, span: Span) -> R<String> {
        let clo = self.closure_of(body)?;
        let output = self.closure_sig(&clo, span)?.1;
        let Clo::Inline { def, args, env } = &clo else { return no(span, "a function that takes the arena") };
        let (thir, body) = crate::exprs::thir_of(self.tr, *def)?;
        if crate::exprs::has_return(&thir) {
            return no(span, "a `return` from the use of an arena");
        }
        let mut vars = (**env).clone();
        for param in thir.params.iter().skip(1) {
            match param.pat.as_deref().map(|p| &p.kind) {
                Some(thir::PatKind::Binding { var, subpattern: None, .. }) => {
                    vars.insert(var.0, Var::Arena);
                }
                Some(thir::PatKind::Wild) => {}
                _ => return no(span, "a pattern for the arena"),
            }
        }
        self.inside(thir, args, vars, |cx| match output.ref_mutability() {
            Some(ty::Mutability::Mut) => cx.mut_place(body),
            _ => cx.expanded(body, false, output, span),
        })
    }

    /// The place of a value that the arena keeps to the end of the program.
    fn store_one(&mut self, value: &str, of: Ty<'tcx>, span: Span) -> R<String> {
        self.may_keep(of, span)?;
        let shown = self.tr.ty(of, span)?;
        Ok(self.store(value, &shown))
    }

    fn store_rows(&mut self, rows: &str, of: Ty<'tcx>, span: Span) -> R<String> {
        self.may_keep(of, span)?;
        let shown = self.tr.ty(of, span)?;
        let kept = self.store(rows, &format!("Vec<{shown}>"));
        Ok(self.temp("rows", &format!("[{shown}]"), &format!("{kept}.view_of_mut()")))
    }

    fn may_keep(&self, of: Ty<'tcx>, span: Span) -> R<()> {
        if self.tr.dropped(of) != Dropped::Never {
            return no(span, format!("`{of}` in the storage, whose end does something"));
        }
        if self.tr.holds_cell(of, &mut Default::default()) {
            return no(span, format!("`{of}` in the storage, which can change there"));
        }
        Ok(())
    }

    fn store(&mut self, value: &str, shown: &str) -> String {
        self.needs.insert(ARENA);
        let value = value.strip_prefix("move ").unwrap_or(value);
        let kept = self.temp("kept", &format!("[{shown}]"), &format!("std.slice.new<{shown}>(1, {value})"));
        format!("{kept}[0]")
    }

    /// The value of a type whose bytes are all zero.
    fn all_zero(&mut self, t: Ty<'tcx>, span: Span) -> R<String> {
        Ok(match t.kind() {
            ty::Bool => "false".into(),
            ty::Int(_) | ty::Uint(_) | ty::Char => self.tr.scalar(t, 0),
            ty::Tuple(ts) if !ts.is_empty() => {
                format!("({})", ts.iter().map(|t| self.all_zero(t, span)).collect::<R<Vec<_>>>()?.join(", "))
            }
            ty::Array(item, n) if let Some(n) = n.try_to_target_usize(self.tr.tcx) => {
                format!("[{}; {n}]", self.all_zero(*item, span)?)
            }
            ty::Adt(def, args) if def.is_struct() && def.did().is_local() => {
                let mut fields = Vec::new();
                for (i, field) in def.all_fields().enumerate() {
                    let of = self.mono(field.ty(self.tr.tcx, args).skip_norm_wip());
                    fields.push((i, self.all_zero(of, span)?));
                }
                self.tr.construct(t, rustc_abi::VariantIdx::from_usize(0), fields, span)?
            }
            _ => return no(span, format!("`{t}` made of zeros")),
        })
    }
}
