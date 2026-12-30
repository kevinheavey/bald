//! The storage of one link: `bald_arena_core` and what `bald_input_storage` builds on it. Also a
//! few functions of other crates that use raw memory only to say something plain about a slice.
//!
//! All rest on raw memory. Their structs keep the fields that have a Blood form. Of the others
//! nothing can be asked but through the functions of these crates, so one that reads such a
//! field is refused there.
use crate::exprs::{Clo, Cx, Var, atom};
use crate::host::Dropped;
use crate::tr::{R, Tr, no};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LOCAL_CRATE};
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
    // A file that a thread makes longer, for the program that writes the main output. Its `Drop`
    // looks into it, and finds nothing.
    (
        "bald_output_reservation::Reservation",
        &[("-0", "bald_par::Mutex<std::option::Option<bald_output_reservation::Held>>")],
    ),
    // Its value takes the memory of its seed. See `seeded`.
    (
        "bald_parallel_write::SeededOnce",
        &[("once", "bald_par::OnceFlag"), ("slot", "std::cell::UnsafeCell<bald_parallel_write::SeededOnceSlot<S, T>>")],
    ),
    // Where a table has its memory can't be observed.
    (ARENA_ALLOC, &[("-storage", "bald_input_storage::LinkStorage")]),
    // Two functions look into it: one copies all of an input's records, the other gives them away.
    (
        "bald_relink_lazy_layout::Capture",
        &[("-pending", "bald_par::Once<bald_par::Mutex<std::vec::Vec<bald_relink_lazy_layout::Captured<'_>>>>")],
    ),
    // The functions that record an input add to these lists, and the end of a link takes them.
    (
        "bald_input_cache_state::CacheRecording",
        &[
            ("generation", "bald_par::Once<bald_input_cache_format::Generation>"),
            ("code_root", "bald_par::Once<bald_input_cache_format::CodeRoot>"),
            ("-pending_records", "bald_par::Mutex<bald_input_cache_records::PendingRecords<'_>>"),
            ("-notes", "bald_par::Mutex<std::vec::Vec<bald_input_note::Note<'_>>>"),
            ("-copy_hashes", "bald_par::Once<bald_input_copy_hash::Plans<'_>>"),
            ("-small_inputs", "bald_par::Once<std::option::Option<bald_input_snapshots::Snapshots<'_>>>"),
            ("misses", "bald_par::Mutex<std::vec::Vec<std::string::String>>"),
            ("output", "bald_cache_output_metadata::OutputMetadata"),
            ("invariant_error", "bald_par::Mutex<std::option::Option<bald_cache_metadata_types::CacheInvariantError>>"),
            ("finished", "std::sync::atomic::Atomic<bool>"),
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
    // Slots in the storage that each get a value on first use.
    (
        "bald_dso_definitions::records::Records",
        &[
            ("-first", "std::ptr::NonNull<T>"),
            ("-states", "std::boxed::Box<[std::sync::atomic::Atomic<u8>]>"),
            ("-addresses", "bald_dso_definitions::records::Addresses"),
            ("values", "std::marker::PhantomData<&T>"),
        ],
    ),
    // `src/built_rows.rs` builds them at each look.
    (
        "bald_input_facts::member::LazyRowSource",
        &[
            ("records", "&[[u8; 24]]"),
            ("strtab", "&[u8]"),
            ("meta", "&[bald_input_facts::member::GsymMeta]"),
            ("storage", "&bald_input_storage::LinkStorage"),
            ("-rows", "bald_par::Once<&[bald_input_facts::member::LazySym<'_>]>"),
        ],
    ),
    // A slice with a short length. It is the slice itself in Blood.
    // What was found out about the names of a table, by the table's address. See `classified`.
    ("bald_version_script::MemoSlots", &[("-0", "std::option::Option<memmap2::MmapRaw>")]),
    (SHORT_BYTES, &[("-start", "std::ptr::NonNull<u8>"), ("-len", "u32"), ("life", "std::marker::PhantomData<&[u8]>")]),
];

pub const ARENA_ALLOC: &str = "bald_input_storage::ArenaAlloc";
const CLASSIFY: &str = "bald_version_script::VersionScript::classify_global";
const SHORT_BYTES: &str = "bald_global_name::ShortBytes";

/// The functions that are replaced here, with their types. Blood's arena keeps the values of most.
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
    (
        "bald_global_name::ShortBytes::try_new",
        "fn(&'link [u8]) -> std::option::Option<bald_global_name::ShortBytes<'link>>",
    ),
    (
        "bald_dso_definitions::records::Records::new",
        "fn(&'link bald_input_storage::LinkStorage, usize) -> bald_dso_definitions::records::Records<'link, T>",
    ),
    (
        "bald_dso_definitions::records::Records::get",
        "for<'a> fn(&'a bald_dso_definitions::records::Records<'link, T>, usize, impl FnOnce() -> T) -> &'a &'link T",
    ),
    ("bald_global_name::ShortBytes::new", "fn(&'link [u8]) -> bald_global_name::ShortBytes<'link>"),
    ("bald_global_name::ShortBytes::len", "fn(bald_global_name::ShortBytes<'link>) -> u32"),
    ("bald_global_name::ShortBytes::is_empty", "fn(bald_global_name::ShortBytes<'link>) -> bool"),
    ("bald_global_name::ShortBytes::get", "fn(bald_global_name::ShortBytes<'link>) -> &'link [u8]"),
    // It calls the search for this CPU through a pointer.
    ("bald_input_name::nul_len", "for<'a> fn(&'a [u8]) -> usize"),
    // It finds the header's index by its address, only to look up the length of its name.
    (
        "bald_input_types::ObjectFile::section_name",
        "for<'a, 'b> fn(&'a bald_input_types::ObjectFile<'link>, &'b bald_elf_abi::Shdr) -> &'link [u8]",
    ),
    // It finds the symbol's index by its address, only to look up what is known of its name.
    (
        "bald_macho_input::MachoObject::parsed_index",
        "for<'a, 'b> fn(&'a bald_macho_input::MachoObject<'link>, &'b bald_macho_types::Nlist64) -> std::option::Option<usize>",
    ),
    (
        "bald_version_script::MemoSlots::slots",
        "for<'a> fn(&'a bald_version_script::MemoSlots) -> &'a [std::sync::atomic::Atomic<u32>]",
    ),
    (
        CLASSIFY,
        "for<'a, 'b> fn(&'a bald_version_script::VersionScript, &'b [impl GlobalName], usize) -> std::option::Option<bald_version_script::ExportVersion>",
    ),
];

/// The service that keeps values to the end of the program.
pub const ARENA: &str = "std.mem.Arena";

impl<'tcx> Tr<'tcx> {
    /// The path of an item with its crate, which rustc leaves out for the crate it compiles.
    pub fn full_path(&self, def: DefId) -> String {
        let path = self.path(def);
        let of = path.split("::").next().unwrap();
        let known = STRUCTS.iter().map(|s| s.0).chain(FUNCTIONS.iter().map(|f| f.0));
        if known.map(|p| p.split("::").next().unwrap()).any(|c| c == of) {
            return path;
        }
        format!("{}::{path}", self.tcx.crate_name(LOCAL_CRATE))
    }

    fn storage_struct(&self, def: ty::AdtDef<'tcx>) -> Option<&'static [(&'static str, &'static str)]> {
        if !def.did().is_local() || !def.is_struct() {
            return None;
        }
        let path = self.full_path(def.did());
        STRUCTS.iter().find(|s| s.0 == path).map(|s| s.1)
    }

    /// Stop if these structs are no longer what the table says.
    pub fn check_storage(&self) {
        let own = format!("{}::", self.tcx.crate_name(LOCAL_CRATE));
        let mut crates = HashSet::from([own.trim_end_matches(':').to_owned()]);
        let mut unseen: Vec<_> = STRUCTS.iter().map(|s| s.0).chain(FUNCTIONS.iter().map(|f| f.0)).collect();
        let changed = |path: &str, found: String, known: String| {
            let known = known.replace(&own, "");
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
            let path = self.full_path(def.did());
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
        self.in_table(f) || self.has_closed_lock(f)
    }

    /// Whether `STRUCTS` leaves this field of a struct out.
    fn in_table(&self, f: &ty::FieldDef) -> bool {
        let known = self.storage_struct(self.tcx.adt_def(self.tcx.parent(f.did)));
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

    /// Whether this is a slice in Blood.
    pub fn is_short_bytes(&self, t: Ty<'tcx>) -> bool {
        t.ty_adt_def().is_some_and(|def| def.did().is_local() && self.full_path(def.did()) == SHORT_BYTES)
    }

    /// Whether this only says that a table has its memory in the arena.
    pub fn is_arena_alloc(&self, t: Ty<'tcx>) -> bool {
        t.ty_adt_def().is_some_and(|def| def.did().is_local() && self.full_path(def.did()) == ARENA_ALLOC)
    }

    /// The function of these crates that is replaced here.
    pub fn storage_function(&self, def: DefId) -> Option<&'static str> {
        if !def.is_local() {
            return None;
        }
        if self.tcx.def_kind(def) == DefKind::Fn {
            let path = self.full_path(def);
            return FUNCTIONS.iter().find(|f| f.0 == path).map(|f| f.0);
        }
        if self.tcx.def_kind(def) != DefKind::AssocFn {
            return None;
        }
        let of = self.tcx.inherent_impl_of_assoc(def)?;
        let of = self.tcx.type_of(of).instantiate_identity().skip_norm_wip().ty_adt_def()?;
        let path = format!("{}::{}", self.full_path(of.did()), self.tcx.item_name(def));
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
            self.measured(adt.adt_def, field, given.expr)?;
            if !self.tr.is_left_out(field) {
                kept.push(given);
                continue;
            }
            if !self.is_empty_value(given.expr, self.tr.in_table(field)) {
                self.tr.kept_field(field, self.span(given.expr))?;
            }
        }
        Ok(kept)
    }

    /// The allocator of a new table, which Blood has no need of. It must be made for the table.
    pub fn arena_alloc(&mut self, e: ExprId) -> R<()> {
        if let ExprKind::Call { fun, args, .. } = &self.thir[self.peel(e)].kind
            && let ty::FnDef(def, _) = self.et(*fun).kind()
            && self.tr.tcx.item_name(*def).as_str() == "new"
            && self.tr.is_arena_alloc(self.et(e))
            && self.is_path_to_storage(args[0])
        {
            return Ok(());
        }
        no(self.span(e), "an allocator from elsewhere")
    }

    /// `section_name` relies on it that the lengths of an object are those of its names. The parser
    /// measures them, and other objects take all from one of its objects, or have none.
    fn measured(&self, of: ty::AdtDef<'tcx>, field: &ty::FieldDef, value: ExprId) -> R<()> {
        if field.name.as_str() != "sec_name_lens" || self.tr.full_path(of.did()) != "bald_input_types::ObjectFile" {
            return Ok(());
        }
        let mut inner = self.peel(value);
        while let ExprKind::Borrow { arg, .. }
        | ExprKind::Deref { arg }
        | ExprKind::PointerCoercion { source: arg, .. } = &self.thir[inner].kind
        {
            inner = self.peel(*arg);
        }
        let none = matches!(&self.thir[inner].kind, ExprKind::Array { fields } if fields.is_empty());
        let from = self.tr.tcx.sess.source_map().span_to_diagnostic_string(self.span(value));
        if none || from.contains("/bald-input-parse/src/") {
            return Ok(());
        }
        no(self.span(value), "lengths of section names that the parser did not measure")
    }

    /// `VersionScript::classify_global` without its memo, which is found by the address of the table: what the
    /// function does where there is none. That is a call of the closure that it begins with.
    fn classified(&mut self, body: ExprId, span: Span) -> R<String> {
        let thir = self.thir.clone();
        let gap = "a `classify_global` that doesn't begin with how it classifies a name";
        let ExprKind::Block { block } = &thir[self.peel(body)].kind else { return no(span, gap) };
        let Some(&first) = thir[*block].stmts.first() else { return no(span, gap) };
        let thir::StmtKind::Let { pattern, initializer: Some(init), .. } = &thir[first].kind else {
            return no(span, gap);
        };
        let named = matches!(&pattern.kind, thir::PatKind::Binding { name, .. } if name.as_str() == "classify");
        if !named || !matches!(thir[self.peel(*init)].kind, ExprKind::Closure(_)) {
            return no(span, gap);
        }
        let clo = self.closure_of(*init)?;
        self.apply(&clo, Vec::new(), span)
    }

    /// A call of a function that says something about a slice.
    fn slice_call(&mut self, path: &str, args: &[ExprId], span: Span) -> R<Option<String>> {
        let (of, method) = path.rsplit_once("::").unwrap();
        if of != SHORT_BYTES && !matches!(method, "nul_len" | "section_name" | "parsed_index") {
            return Ok(None);
        }
        let texts = self.operands(args, |cx, _, e| cx.val(e))?;
        Ok(Some(match method {
            "parsed_index" => self.temp("parsed", "Option<u64>", ".None"),
            "nul_len" => format!("rs.nul_len({})", texts[0]),
            "section_name" => format!("rs.c_str({}.shstrtab, {}.sh_name)", atom(&texts[0]), atom(&texts[1])),
            "get" => texts[0].clone(),
            "len" => format!("{}.len().to_u32()", atom(&texts[0])),
            "is_empty" => format!("{}.is_empty()", atom(&texts[0])),
            "new" | "try_new" => {
                let bytes = self.temp("bytes", "[u8]", &texts[0]);
                let long = format!("{bytes}.len() > {}", u32::MAX);
                if method == "new" {
                    self.push(format!("if {long} {{ rs.panic<()>(\"byte slice longer than 4 GiB\") }}"));
                    bytes
                } else {
                    format!("if {long} {{ .None }} else {{ .Some({bytes}) }}")
                }
            }
            _ => return no(span, "this function"),
        }))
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
        self.tr.translated.insert(def.expect_local());
        if path == CLASSIFY {
            return self.expand_call(def, generic, args, span, |cx, body| cx.classified(body, span)).map(Some);
        }
        if let Some(text) = self.slice_call(path, args, span)? {
            return Ok(Some(text));
        }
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
        if method == "new" {
            // Only the slots, which nothing here can look into.
            let count = self.val(args[1])?;
            self.push(format!("let _ = {count}"));
            let made = self.mono(self.tr.signature(def, generic).output());
            let ghost = self.zero(made, span)?;
            return Ok(Some(ghost));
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
            "get" => {
                // The closure gives the same record for an index each time, and there is one for each
                // symbol, whose lookup in it stops at the same index as that of the slot.
                let of = of.unwrap();
                if !of.ty_adt_def().is_some_and(|def| self.tr.path(def.did()).rsplit("::").next() == Some("DsoSym")) {
                    return no(span, format!("a slot of a `{of}`, which may get another value than before"));
                }
                let make = self.closure_of(args[2])?;
                let value = self.apply(&make, Vec::new(), span)?;
                self.store_one(&value, of, span)?
            }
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

    pub fn store_rows(&mut self, rows: &str, of: Ty<'tcx>, span: Span) -> R<String> {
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
