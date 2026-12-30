//! Items, types, names and constants: everything that belongs to the crate
//! rather than to one function body.
use rustc_hir::def::{CtorKind, DefKind};
use rustc_middle::mir::ConstValue;
use rustc_middle::mir::interpret::ConstAllocation;
use rustc_middle::ty::consts::ConstExt;
use rustc_middle::ty::{self, GenericArgsRef, Ty, TyCtxt, TypeVisitableExt};
use rustc_span::def_id::{DefId, LocalDefId};
use rustc_span::{DUMMY_SP, Span};
use std::cell::{OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::rc::Rc;

pub type R<T> = Result<T, (Span, String)>;

pub fn no<T>(span: Span, message: impl Into<String>) -> R<T> {
    Err((span, message.into()))
}

/// Blood's keywords, and names that a local must not hide.
const RESERVED: &[&str] = &[
    "all",
    "as",
    "assert",
    "break",
    "bundle",
    "catch",
    "clone",
    "const",
    "continue",
    "copy",
    "defer",
    "dyn",
    "else",
    "ensures",
    "enum",
    "errdefer",
    "extern",
    "fail",
    "fails",
    "false",
    "fn",
    "for",
    "fork",
    "from",
    "if",
    "impl",
    "in",
    "is",
    "layer",
    "let",
    "linear",
    "loop",
    "match",
    "move",
    "mut",
    "namespace",
    "needs",
    "priv",
    "provide",
    "pub",
    "quote",
    "race",
    "race_ok",
    "recur",
    "region",
    "requires",
    "return",
    "rs",
    "scope",
    "self",
    "service",
    "std",
    "struct",
    "test",
    "trait",
    "true",
    "try",
    "type",
    "unsafe",
    "view",
    "where",
    "while",
    "with",
    "cli",
    "bind",
    "ws",
    "dbg",
    "unordered",
];

pub fn safe(name: &str) -> String {
    let name = name.trim_start_matches("r#").trim_start_matches('_');
    let name = if name.is_empty() || name.starts_with(|c: char| c.is_ascii_digit()) {
        format!("x{name}")
    } else {
        name.to_owned()
    };
    if RESERVED.contains(&name.as_str()) { format!("{name}_") } else { name }
}

#[derive(Clone)]
pub struct FnOut {
    pub name: String,
    pub head: String,
    pub result: String,
    pub body: String,
    pub calls: BTreeSet<String>,
    pub needs: BTreeSet<&'static str>,
}

#[derive(Clone)]
pub struct Tr<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub package: String,
    pub errors: Vec<(Span, String)>,
    /// Whether each `slice::Iter` in a type is new, so that it is the slice.
    pub iters_unread: bool,
    /// What a choice between two iterators is just now.
    pub side: Option<crate::two_ways::Side>,
    /// What `RefCell`s hold that are cells in Blood.
    pub ref_cells: OnceCell<std::collections::HashSet<Ty<'tcx>>>,
    /// The functions that can be in what refers to a trait.
    pub object_functions: RefCell<HashMap<DefId, Vec<crate::object_functions::Beside<'tcx>>>>,
    pub function_holders: OnceCell<Vec<crate::object_functions::Beside<'tcx>>>,
    /// Functions and closures whose body was translated at least once.
    pub translated: HashSet<LocalDefId>,
    /// The functions whose body is part of each instance.
    pub bodies: HashMap<String, Vec<LocalDefId>>,
    /// The function that each Blood function was written for.
    written_for: Vec<(String, DefId)>,
    /// The dependencies that are modules here.
    merged: Vec<String>,
    /// The enum of what errors hold, once it is used, and its variants.
    pub cause_name: String,
    pub causes: BTreeMap<String, (String, bool)>,
    /// Functions refused, and those that call them.
    pub failed: BTreeSet<String>,
    /// Names of the crate's plain functions.
    pub functions: HashSet<String>,
    base: HashMap<DefId, String>,
    /// Functions that exist only where they are called.
    expanded: Vec<String>,
    /// The same functions.
    pub left_out: Vec<DefId>,
    copies: HashMap<DefId, bool>,
    /// See `moves_lent`.
    pub moved: HashMap<DefId, bool>,
    /// See `lends_once`.
    pub once_lent: HashMap<DefId, bool>,
    /// Those of them that refer to a shared map.
    pub map_lent: HashSet<DefId>,
    /// Whether a function shares out work.
    pub sharing: std::cell::RefCell<HashMap<DefId, bool>>,
    pub pointed: Rc<OnceCell<HashSet<DefId>>>,
    /// See `unset`.
    pub mentions: Option<Rc<crate::unset::Mentions>>,
    /// Whether a field has a lock or cell without a Blood form in it.
    pub closed: std::cell::RefCell<HashMap<DefId, bool>>,
    /// The functions that cells and lists of structs keep.
    pub stored: Rc<OnceCell<Vec<Ty<'tcx>>>>,
    taken: HashSet<String>,
    pub instances: HashMap<(DefId, GenericArgsRef<'tcx>), String>,
    queue: VecDeque<(LocalDefId, GenericArgsRef<'tcx>, String)>,
    types: HashMap<(DefId, GenericArgsRef<'tcx>), R<String>>,
    pub type_text: BTreeMap<String, String>,
    pub objects: crate::dynamic::Objects<'tcx>,
    pub any: crate::any::Kinds<'tcx>,
    pub constants: BTreeMap<String, String>,
    pub constant_names: HashMap<DefId, Option<String>>,
    pub constant_types: HashMap<String, String>,
    /// Those that are written in each function that needs them: a function can't return a list in a list.
    pub spelled_out: HashMap<String, String>,
    /// Whether what a failed assertion says is being written.
    pub failing: bool,
    helpers: HashMap<String, String>,
    /// The keys of helpers that the function in work began.
    begun: Vec<String>,
    /// The types that are keys of a hash table.
    pub hashed: HashSet<String>,
    /// The keys that are being looked into.
    pub hashing: HashSet<String>,
    /// The structs with a `Hash` written out, by their names or by the key each stands for.
    pub table_keys: HashMap<String, String>,
    pub fns: Vec<FnOut>,
    /// Calls inside a `catch_unwind`, and where that is.
    pub trapped: Vec<(Span, BTreeSet<String>)>,
    /// The function that is being written, and its Blood name.
    pub writing: Option<(DefId, String)>,
    /// Blocking sections: where, in which function, and what is called there.
    pub blocked: Vec<(Span, String, BTreeSet<String>)>,
    /// What the locks hold that are cells here, what those hold that could be, and those of the
    /// type that was last found to be linear.
    pub cells: Vec<Ty<'tcx>>,
    pub wanted: Vec<Ty<'tcx>>,
    pub linear: std::cell::RefCell<Vec<Ty<'tcx>>>,
    /// The functions that threads of a scope run.
    pub quiet: Vec<(Span, String)>,
    /// Those of them that only read files at given places.
    pub reads_at: HashSet<String>,
}

impl<'tcx> Tr<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>, package: String, merged: Vec<String>, cells: Vec<Ty<'tcx>>) -> Self {
        let mut tr = Tr {
            tcx,
            package,
            errors: Vec::new(),
            iters_unread: false,
            side: None,
            ref_cells: Default::default(),
            object_functions: Default::default(),
            function_holders: Default::default(),
            translated: HashSet::new(),
            bodies: HashMap::new(),
            written_for: Vec::new(),
            merged,
            cause_name: String::new(),
            causes: BTreeMap::new(),
            failed: BTreeSet::new(),
            functions: HashSet::new(),
            base: HashMap::new(),
            expanded: Vec::new(),
            left_out: Vec::new(),
            copies: HashMap::new(),
            moved: HashMap::new(),
            once_lent: HashMap::new(),
            map_lent: Default::default(),
            pointed: Rc::default(),
            closed: Default::default(),
            mentions: None,
            stored: Rc::default(),
            taken: HashSet::new(),
            instances: HashMap::new(),
            queue: VecDeque::new(),
            types: HashMap::new(),
            type_text: BTreeMap::new(),
            any: Default::default(),
            objects: Default::default(),
            constants: BTreeMap::new(),
            constant_names: HashMap::new(),
            constant_types: HashMap::new(),
            spelled_out: HashMap::new(),
            failing: false,
            helpers: HashMap::new(),
            begun: Vec::new(),
            hashed: HashSet::new(),
            hashing: HashSet::new(),
            table_keys: HashMap::new(),
            fns: Vec::new(),
            trapped: Vec::new(),
            sharing: Default::default(),
            writing: None,
            blocked: Vec::new(),
            cells,
            wanted: Vec::new(),
            linear: Default::default(),
            quiet: Vec::new(),
            reads_at: HashSet::new(),
        };
        for id in tcx.hir_crate_items(()).definitions() {
            if tcx.def_kind(id) == DefKind::Fn {
                tr.functions.insert(tcx.item_name(id.to_def_id()).to_string());
            }
        }
        tr.name_items();
        tr
    }

    /// The path of an item, the same with and without `no_std`.
    pub fn path(&self, id: DefId) -> String {
        let mut path = self.tcx.def_path_str(id);
        // `bytemuck` exports `core` again, which can be the way that rustc shows.
        if let Some(rest) = path.strip_prefix("bytemuck::core::") {
            path = format!("std::{rest}");
        }
        match path.split_once("::") {
            Some(("core" | "alloc", rest)) if !id.is_local() => format!("std::{rest}"),
            _ => path,
        }
    }

    pub fn env(&self) -> ty::TypingEnv<'tcx> {
        ty::TypingEnv::fully_monomorphized()
    }

    /// An item keeps its own name unless another one has it; then both get
    /// their module's name in front.
    fn name_items(&mut self) {
        let mut by_name: BTreeMap<String, Vec<DefId>> = BTreeMap::new();
        for id in self.tcx.hir_crate_items(()).definitions() {
            let named = matches!(
                self.tcx.def_kind(id),
                DefKind::Fn | DefKind::Struct | DefKind::Enum | DefKind::Const | DefKind::Static { .. }
            );
            // `#[test]` adds a constant with the name of its function.
            let marker = rustc_attr_ir::find_attr!(self.tcx, id, rustc_attr_ir::AttributeKind::RustcTestMarker(_));
            if let (true, Some(name)) = (named && !marker, self.tcx.opt_item_name(id.to_def_id())) {
                by_name.entry(name.to_string()).or_default().push(id.to_def_id());
            }
        }
        // What this writes without a path means Blood's own.
        self.taken.extend(["Ordering", "Option", "Result", "Vec", "Box"].map(String::from));
        for (name, ids) in by_name {
            let shared = ids.len() > 1;
            for id in ids {
                let mut full = safe(&name);
                let path = self.path(id);
                if shared && path.contains("::") {
                    let modules: Vec<_> =
                        path.split("::").filter(|p| !p.starts_with('{') && !p.contains(['<', '>'])).collect();
                    let modules = modules[..modules.len() - 1].join("_");
                    let upper = name.starts_with(|c: char| c.is_ascii_uppercase());
                    full = match self.tcx.def_kind(id) {
                        DefKind::Struct | DefKind::Enum => format!("{}{full}", camel(&modules)),
                        _ if upper => format!("{}_{full}", modules.to_uppercase()),
                        _ => format!("{}_{full}", safe(&modules)),
                    };
                }
                let full = self.unique(full);
                self.base.insert(id, full);
            }
        }
    }

    pub fn unique(&mut self, name: String) -> String {
        let mut full = name.clone();
        let mut n = 2;
        while !self.taken.insert(full.clone()) {
            full = format!("{name}_{n}");
            n += 1;
        }
        full
    }

    pub fn root(&mut self, id: LocalDefId) -> String {
        self.instance(id.to_def_id(), ty::List::empty())
    }

    /// Every function without type or const parameters is translated, used or not.
    pub fn public_roots(&mut self) {
        for id in self.tcx.hir_crate_items(()).definitions() {
            if !matches!(self.tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn)
                || !self.tcx.is_mir_available(id.to_def_id())
                || self.is_merged(id)
            {
                continue;
            }
            let generics = self.tcx.generics_of(id);
            if generics.requires_monomorphization(self.tcx) {
                continue;
            }
            if self.tcx.def_kind(id) == DefKind::AssocFn {
                let parent = self.tcx.local_parent(id);
                if !matches!(self.tcx.def_kind(parent), DefKind::Impl { .. })
                    || self.tcx.is_automatically_derived(parent.to_def_id())
                {
                    continue;
                }
            }
            if self.generated_main(id)
                || self.tcx.item_name(id.to_def_id()).as_str() == crate::merge::UNCLEAR
                || self.storage_function(id.to_def_id()).is_some()
            {
                continue;
            }
            let args = ty::GenericArgs::for_item(self.tcx, id.to_def_id(), |_, _| self.tcx.lifetimes.re_erased.into());
            // One with such a type has no Blood form of its own. It is written
            // out where it is called.
            let sig = self.signature(id.to_def_id(), args);
            let made = self.lends(sig.output()) || self.carries(sig.output());
            let made = made || self.lends_once(id.to_def_id());
            if self.expands(&sig) || made || self.copies_text(id.to_def_id()) || self.moves_lent(id.to_def_id()) {
                let path = self.path(id.to_def_id());
                self.expanded.push(path);
                self.left_out.push(id.to_def_id());
                continue;
            }
            self.instance(id.to_def_id(), args);
        }
    }

    fn generated_main(&self, id: LocalDefId) -> bool {
        self.path(id.to_def_id()) == "main"
    }

    pub fn signature(&self, def: DefId, args: GenericArgsRef<'tcx>) -> ty::FnSig<'tcx> {
        let sig = self.tcx.fn_sig(def).instantiate(self.tcx, args).skip_norm_wip();
        let sig = self.tcx.instantiate_bound_regions_with_erased(sig);
        self.messages(self.tcx.normalize_erasing_regions(self.env(), ty::Unnormalized::new_wip(sig)))
    }

    pub fn instance(&mut self, def: DefId, args: GenericArgsRef<'tcx>) -> String {
        let args = self.tcx.erase_and_anonymize_regions(args);
        if let Some(name) = self.instances.get(&(def, args)) {
            return name.clone();
        }
        let name = self.instance_name(def, args);
        let name = self.unique(name);
        self.instances.insert((def, args), name.clone());
        self.queue.push_back((def.expect_local(), args, name.clone()));
        name
    }

    /// The function that was given a name.
    pub fn instance_def(&self, name: &str) -> Option<DefId> {
        self.instances.iter().find(|i| i.1 == name).map(|i| i.0.0)
    }

    fn instance_name(&mut self, def: DefId, args: GenericArgsRef<'tcx>) -> String {
        let tcx = self.tcx;
        let mut own = 0;
        let mut name = if let Some(base) = self.base.get(&def) {
            // The base name itself is reserved for the one instance of a plain function.
            if !tcx.generics_of(def).requires_monomorphization(tcx) {
                let base = base.clone();
                self.taken.remove(&base);
                return base;
            }
            base.clone()
        } else {
            let method = safe(tcx.item_name(def).as_str());
            let parent = tcx.parent(def);
            own = tcx.generics_of(def).parent_count;
            let self_ty = match tcx.def_kind(parent) {
                DefKind::Impl { .. } => tcx.type_of(parent).instantiate(tcx, args).skip_norm_wip(),
                _ => args.type_at(0),
            };
            let self_ty = tcx.normalize_erasing_regions(self.env(), ty::Unnormalized::new_wip(self_ty));
            match self.adt_name(self_ty) {
                Some(name) => format!("{name}.{method}"),
                None => format!("{}_{method}", self.short(self_ty)),
            }
        };
        for arg in args.iter().skip(own) {
            if let Some(t) = arg.as_type() {
                name.push('_');
                name.push_str(&self.short(t));
            } else if let Some(c) = arg.as_const() {
                name.push_str(&format!("_{}", self.const_word(c)));
            }
        }
        if name.len() > 60 { name[..name.floor_char_boundary(60)].trim_end_matches('_').to_owned() } else { name }
    }

    fn const_word(&self, c: ty::Const<'tcx>) -> String {
        c.try_to_leaf().map_or("c".to_owned(), |v| v.to_bits_unchecked().to_string())
    }

    fn adt_name(&mut self, t: Ty<'tcx>) -> Option<String> {
        match t.kind() {
            ty::Adt(def, _) if def.did().is_local() => {
                self.ty(t, DUMMY_SP).ok().map(|n| Self::bare_name(&n).to_owned())
            }
            ty::Ref(_, t, _) => self.adt_name(*t),
            _ => None,
        }
    }

    /// A type as part of a name.
    pub fn short(&mut self, t: Ty<'tcx>) -> String {
        match t.kind() {
            ty::Ref(_, t, _) => self.short(*t),
            ty::Slice(t) => format!("{}s", self.short(*t)),
            ty::Array(t, n) => format!("{}x{}", self.short(*t), self.const_word(*n)),
            ty::Adt(def, args) => {
                let name = self.adt_name(t).unwrap_or_else(|| self.tcx.item_name(def.did()).to_string()).to_lowercase();
                match args.types().next() {
                    Some(arg) if !def.did().is_local() => format!("{name}_{}", self.short(arg)),
                    _ => name,
                }
            }
            _ if self.is_callable(t) => "f".to_owned(),
            ty::Tuple(ts) if ts.is_empty() => "unit".to_owned(),
            ty::Tuple(ts) => ts.iter().map(|t| self.short(t)).collect::<Vec<_>>().join("_"),
            _ => t.to_string().chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect(),
        }
    }

    /// The Rust type, if Blood has another type for a part of it: a `char` is a `u32` there, a path a list,
    /// and a duration a number.
    pub fn marks(&self, t: Ty<'tcx>) -> String {
        const SAME: [&str; 10] =
            ["Vec", "String", "Option", "Result", "Box", "Arc", "Rc", "BTreeMap", "BTreeSet", "HashMap"];
        let differs = |t: Ty<'tcx>| {
            let own = |def: ty::AdtDef<'tcx>| def.did().is_local() || SAME.iter().any(|name| self.adt_is(t, name));
            t.is_char() || self.named(t).is_some() || matches!(t.kind(), ty::Adt(def, _) if !own(*def))
        };
        if t.walk().any(|part| part.as_type().is_some_and(differs)) {
            format!(" {}", self.tcx.erase_and_anonymize_regions(t))
        } else {
            String::new()
        }
    }

    pub fn is_copy(&self, t: Ty<'tcx>) -> bool {
        self.tcx.type_is_copy_modulo_regions(self.env(), t)
    }

    /// Whether `&t` is passed and stored as `t` itself.
    pub fn by_value(&self, t: Ty<'tcx>) -> bool {
        if self.is_object(t) {
            return true;
        }
        if matches!(t.kind(), ty::Str | ty::Slice(_) | ty::Dynamic(..))
            || !self.is_copy(t)
            || self.owns_text(t)
            || !t.is_freeze(self.tcx, self.env())
        {
            return false;
        }
        // Blood makes no view of an array from a slice, so the records of file formats fit too.
        let most = if matches!(t.kind(), ty::Array(item, _) if item.is_scalar()) { 64 } else { 32 };
        self.tcx.layout_of(self.env().as_query_input(t)).is_ok_and(|l| l.size.bytes() <= most)
    }

    /// Whether this is a `Vec` or slice of `&mut [T]`.
    pub fn is_rows(&self, t: Ty<'tcx>) -> bool {
        let item = match t.kind() {
            ty::Adt(_, args) if self.adt_is(t, "Vec") => args.type_at(0),
            ty::Slice(item) => *item,
            _ => return false,
        };
        matches!(item.kind(), ty::Ref(_, of, ty::Mutability::Mut) if of.is_slice())
    }

    pub fn adt_is(&self, t: Ty<'tcx>, name: &str) -> bool {
        matches!(t.kind(), ty::Adt(def, _) if !def.did().is_local() && self.tcx.item_name(def.did()).as_str() == name)
    }

    /// A type that is an iterator and has no Blood value of its own.
    /// Whether a function takes or returns an iterator, or returns a closure.
    pub fn expands(&self, sig: &ty::FnSig<'tcx>) -> bool {
        sig.inputs().iter().chain([&sig.output()]).any(|&t| self.is_iterator(t) && !self.stored_iterator(t))
            || sig.inputs().iter().any(|t| self.keeps_iterator(t.peel_refs()))
            || self.holds_pipe(sig.output())
            || self.lends_table(sig)
            || matches!(sig.output().kind(), ty::Closure(..) | ty::FnDef(..))
            || sig.inputs().iter().any(|&t| {
                self.closure_lends(t)
                    || self.closure_gives_view(t) && self.refers(sig.output())
                    || self.closure_takes_lent(t)
                    || self.closure_moves(t)
                    || self.closure_changes_view(t)
                    || moves_view(t)
                    || self.takes_function(t)
            })
    }

    /// Whether this is a closure that gives away what it captures. Blood lets no closure do that.
    fn closure_moves(&self, t: Ty<'tcx>) -> bool {
        let ty::Closure(_, args) = t.kind() else { return false };
        args.as_closure().kind_ty().to_opt_closure_kind() == Some(ty::ClosureKind::FnOnce)
    }

    /// Whether this is a closure or function that returns a `&mut`.
    fn closure_lends(&self, t: Ty<'tcx>) -> bool {
        match t.peel_refs().kind() {
            ty::Closure(_, args) => self.lends(args.as_closure().sig().output().skip_binder()),
            ty::FnDef(def, args) if self.tcx.is_mir_available(*def) => {
                self.lends(self.signature(*def, args.no_bound_vars().unwrap()).output())
            }
            ty::Dynamic(..) => self.dyn_signature(self.called_type(t)).is_some_and(|f| self.lends(f.1)),
            _ => false,
        }
    }

    /// Whether Blood takes a returned view for one of a tuple that is passed by value.
    /// Such a view cannot leave the turn of a loop that made the tuple.
    pub fn binds_view(&self, sig: &ty::FnSig<'tcx>) -> bool {
        let output = sig.output();
        (output.is_ref() && output.peel_refs().is_str())
            && sig.inputs().iter().any(|t| matches!(t.kind(), ty::Tuple(ts) if !ts.is_empty()) && !self.holds_view(*t))
    }

    /// Whether Blood takes a returned view for one of a variable that a closure captures, or a list of what
    /// a closure gives for views of the closure.
    pub fn captures_beside(&self, sig: &ty::FnSig<'tcx>) -> bool {
        let views = |t: Ty<'tcx>| t.is_ref() || self.holds_view(t);
        views(sig.output())
            && sig.inputs().iter().any(|t| {
                // What it captures is not known.
                if self.dyn_signature(self.called_type(*t)).is_some() {
                    return true;
                }
                let ty::Closure(_, args) = t.peel_refs().kind() else { return false };
                let given = args.as_closure().sig().output().skip_binder();
                let lists = |a: ty::GenericArg<'tcx>| {
                    a.as_type().is_some_and(|t| self.adt_is(t, "Vec") && crate::models::generic_first(t) == given)
                };
                if views(given) && sig.output().walk().any(lists) {
                    return true;
                }
                let mut held = args.as_closure().upvar_tys().iter();
                held.any(|t| !views(t.builtin_deref(true).unwrap_or(t)))
            })
    }

    /// Whether a function returns text that it got from bytes. Blood has to copy
    /// that text, and a view of the copy can't leave the function.
    pub fn copies_text(&mut self, def: DefId) -> bool {
        let Some(id) = def.as_local() else { return false };
        if let Some(&known) = self.copies.get(&def) {
            return known;
        }
        self.copies.insert(def, false);
        if !matches!(self.tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn) {
            return false;
        }
        let output = self.tcx.fn_sig(def).instantiate_identity().skip_norm_wip().skip_binder().output();
        let env = ty::TypingEnv::post_analysis(self.tcx, def);
        let known = self.tcx.try_normalize_erasing_regions(env, ty::Unnormalized::new_wip(output));
        let output = known.unwrap_or(output);
        let text = output.walk().any(|a| a.as_type().is_some_and(|t| t.is_ref() && t.peel_refs().is_str()));
        let part = |t: Ty<'tcx>| t.peel_refs().builtin_index().unwrap_or(t.peel_refs());
        let fields = output.walk().filter_map(|a| a.as_type()).filter_map(|t| match t.kind() {
            ty::Adt(def, args) if def.did().is_local() => Some((*def, *args)),
            _ => None,
        });
        let tcx = self.tcx;
        let fields: Vec<_> = (fields.flat_map(|(def, args)| def.all_fields().map(move |f| f.ty(tcx, args))))
            .map(|t| ty::GenericArg::from(t.skip_norm_wip()))
            .collect();
        let lent: Vec<Ty<'tcx>> = (output.walk().chain(fields))
            .filter_map(|a| a.as_type().filter(|t| t.is_ref() && !t.peel_refs().is_str()).map(part))
            .collect();
        let deep = text || self.keeps_view_of_text(output, &mut HashSet::new());
        if !deep && lent.is_empty() {
            return false;
        }
        if self.tcx.hir_maybe_body_owned_by(id).is_none() {
            return false;
        }
        let Ok((thir, body)) = self.tcx.thir_body(id) else { return false };
        if ends_in_list(&thir.borrow(), body) {
            self.copies.insert(def, true);
            return true;
        }
        let mut bodies = vec![thir];
        let mut at = 0;
        while at < bodies.len() {
            let inner: Vec<_> = (bodies[at].borrow().exprs.iter())
                .filter_map(|e| match &e.kind {
                    rustc_middle::thir::ExprKind::Closure(c) => Some(c.closure_id),
                    _ => None,
                })
                .collect();
            bodies.extend(inner.into_iter().filter_map(|id| Some(self.tcx.thir_body(id).ok()?.0)));
            at += 1;
        }
        let bodies: Vec<_> = bodies.iter().map(|b| b.borrow()).collect();
        // A closure that only points a variable at `&[]`, as an iterator does at its end, gives none away.
        let ended: HashSet<_> = (bodies.iter().skip(1))
            .flat_map(|b| b.exprs.iter().map(move |e| (b, e)))
            .filter_map(|(b, e)| {
                let rustc_middle::thir::ExprKind::Assign { rhs, .. } = e.kind else { return None };
                Some(&raw const b[crate::exprs::inner(b, rhs)])
            })
            .collect();
        // One that is lent a struct with views, and changes it, can't give a part of them.
        let inputs = self.tcx.fn_sig(def).instantiate_identity().skip_norm_wip().skip_binder().inputs();
        let beside = self.stores_views(inputs);
        // Blood lets no view of a constant leave a function, nor one of `&[]` unless that can be `b""`.
        let constant = bodies.iter().flat_map(|b| b.exprs.iter()).any(|e| match &e.kind {
            // Its value is worked out at each use.
            rustc_middle::thir::ExprKind::StaticRef { .. } if self.lazy_of(e.ty).is_some() => true,
            rustc_middle::thir::ExprKind::NamedConst { .. } | rustc_middle::thir::ExprKind::StaticRef { .. } => {
                let t = e.ty.builtin_deref(true).unwrap_or(e.ty);
                !t.is_scalar() && lent.contains(&part(t))
            }
            rustc_middle::thir::ExprKind::Array { fields } => {
                fields.is_empty()
                    && !ended.contains(&(&raw const *e))
                    && (part(e.ty) != tcx.types.u8 || beside)
                    && lent.contains(&part(e.ty))
            }
            // So are the groups of `as_chunks`.
            rustc_middle::thir::ExprKind::Call { ty, .. }
                if matches!(ty.kind(), ty::FnDef(def, _) if !def.is_local()
                    && self.tcx.item_name(*def).as_str() == "as_chunks") =>
            {
                lent.iter().any(|t| t.is_array())
            }
            // What a range of a tree finds are copies in Blood.
            rustc_middle::thir::ExprKind::Call { ty, .. }
                if matches!(ty.kind(), ty::FnDef(def, _) if self.path(*def).starts_with("std::collections::BTree")
                    && self.tcx.item_name(*def).as_str() == "range") =>
            {
                e.ty.walk().any(|a| a.as_type().is_some_and(|t| lent.contains(&t)))
            }
            rustc_middle::thir::ExprKind::Call { ty, .. } => {
                let empty = |t: Ty<'tcx>| t.peel_refs().builtin_index().is_some_and(|i| i != tcx.types.u8);
                e.ty.is_ref()
                    && empty(e.ty)
                    && matches!(ty.kind(), ty::FnDef(def, _) if {
                        let path = self.path(*def);
                        path == "std::default::Default::default" || path.ends_with("::unwrap_or_default")
                    })
            }
            _ => false,
        });
        if constant {
            self.copies.insert(def, true);
            return true;
        }
        let called: Vec<DefId> = (bodies.iter().flat_map(|b| b.exprs.iter()))
            .filter_map(|e| match &e.kind {
                rustc_middle::thir::ExprKind::Call { ty, .. } => match ty.kind() {
                    // A `deref` that a crate wrote may be such a function.
                    ty::FnDef(def, args)
                        if self.tcx.trait_of_assoc(*def).is_some() && self.tcx.item_name(*def).as_str() == "deref" =>
                    {
                        let args = args.no_bound_vars()?;
                        let found = ty::Instance::try_resolve(self.tcx, env, *def, args).ok().flatten();
                        Some(found.map_or(*def, |i| i.def_id()))
                    }
                    ty::FnDef(def, _) => Some(*def),
                    _ => None,
                },
                _ => None,
            })
            .collect();
        let copies = called.into_iter().any(|d| {
            if d.is_local() {
                self.copies_text(d)
            } else {
                // The bytes of values are a copy too.
                !lent.is_empty() && self.path(d).starts_with("bytemuck::")
                    || deep
                        && matches!(
                            self.path(d).as_str(),
                            "std::str::from_utf8" | "std::ffi::OsStr::to_str" | "std::path::Path::to_str"
                        )
            }
        });
        self.copies.insert(def, copies);
        copies
    }

    /// Whether there is a `&str` in it at any depth.
    fn keeps_view_of_text(&self, t: Ty<'tcx>, seen: &mut HashSet<Ty<'tcx>>) -> bool {
        t.walk().filter_map(|a| a.as_type()).any(|t| match t.kind() {
            ty::Ref(_, of, _) => of.is_str(),
            ty::Adt(def, args) if def.did().is_local() && seen.insert(t) => {
                def.all_fields().any(|f| self.keeps_view_of_text(f.ty(self.tcx, args).skip_norm_wip(), seen))
            }
            _ => false,
        })
    }

    /// Whether a function can put the views in its arguments into something of its caller's.
    pub fn stores_views(&self, inputs: &[Ty<'tcx>]) -> bool {
        inputs.iter().any(|t| match t.kind() {
            ty::Ref(_, of, ty::Mutability::Mut) => {
                self.holds_view(*of) || self.lent_fields(*of).iter().any(|f| self.holds_view(f.2.peel_refs()))
            }
            ty::Tuple(parts) => self.stores_views(parts),
            _ => false,
        })
    }

    /// Whether a function may return this argument with its views, so that Blood must have it given.
    pub fn gives_back(&self, t: Ty<'tcx>, output: Ty<'tcx>) -> bool {
        t == output && !t.is_ref() && self.is_copy(t) && self.holds_view(t)
    }

    /// `vec::IntoIter` has a Blood type, for the crates that keep one in an enum.
    pub fn stored_iterator(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Adt(def, _)
            if matches!(self.path(def.did()).as_str(), "std::vec::IntoIter" | "std::fs::ReadDir"))
    }

    /// An iterator over a slice, which only has a Blood type inside another value: `slice::Iter`, or one
    /// that gives copies of the items.
    pub fn kept_iter(&self, t: Ty<'tcx>) -> bool {
        self.kept_items(t).is_some()
    }

    /// The type of the items in the slice.
    fn kept_items(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let ty::Adt(def, args) = t.kind() else { return None };
        let first = args.types().next();
        match self.path(def.did()).as_str() {
            "std::slice::Iter" => first,
            "std::array::IntoIter" | "std::iter::Empty" => first.filter(|t| self.is_copy(*t)),
            "std::iter::Copied" => {
                let ty::Adt(def, args) = first?.kind() else { return None };
                (self.path(def.did()) == "std::slice::Iter").then(|| args.types().next()).flatten()
            }
            _ => None,
        }
    }

    /// Whether only a `slice::Iter` in it keeps a type of the crate from being `Copy`. It is in Blood,
    /// which else ties a clone to what was cloned.
    pub fn copies_iter(&self, t: Ty<'tcx>) -> bool {
        let ty::Adt(def, args) = t.kind() else { return false };
        if !def.did().is_local() || def.is_union() || self.is_copy(t) || self.owns_text(t) {
            return false;
        }
        let types = def.all_fields().map(|f| self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args)));
        let types: Vec<_> = types.collect();
        types.iter().any(|t| self.kept_iter(*t)) && types.iter().all(|t| self.kept_iter(*t) || self.is_copy(*t))
    }

    pub fn lends(&self, t: Ty<'tcx>) -> bool {
        t.walk().any(|a| a.as_type().is_some_and(|t| t.ref_mutability() == Some(ty::Mutability::Mut)))
    }

    pub fn is_iterator(&self, t: Ty<'tcx>) -> bool {
        let t = if let ty::Ref(_, inner, ty::Mutability::Mut) = t.kind() { *inner } else { t };
        match t.kind() {
            ty::Dynamic(..) => self.dyn_item(t).is_some(),
            ty::Adt(def, _) if self.is_rayon(def.did().krate) => self.is_parallel(t),
            _ if self.is_runs(t) || self.two_ways(t).is_some() => true,
            ty::Adt(def, _) if !def.did().is_local() => {
                let path = self.path(def.did());
                let known = path.contains("::iter::")
                    || path.starts_with("std::slice::") && !path.ends_with("::EscapeAscii")
                    || path.starts_with("std::str::")
                    || path.starts_with("std::vec::") && !path.ends_with("::Vec")
                    || path.starts_with("std::array::")
                    || path.contains("::hash_map::")
                    || path.contains("::btree_map::")
                    || path.contains("::btree_set::")
                    || path.contains("::hash_set::")
                    || path.contains("::hash_table::")
                    || path.contains("::vec_deque::")
                    || path.starts_with("std::option::") && !path.ends_with("::Option")
                    || crate::host::is_host_iterator(&path)
                    || path == "aho_corasick::FindOverlappingIter"
                    || path == "std::ops::RangeFrom"
                    || matches!(
                        path.as_str(),
                        "anyhow::Chain" | "std::path::Components" | "std::path::Ancestors" | "std::fs::ReadDir"
                    )
                    || matches!(path.as_str(), "std::char::ToUppercase" | "std::char::ToLowercase")
                    || path.starts_with("memchr::") && !path.ends_with("Finder");
                path.contains("::iter::")
                    || known
                        && !path.ends_with("Map")
                        && !path.ends_with("Set")
                        && !path.ends_with("Entry")
                        && !path.ends_with("Utf8Error")
                        && !path.ends_with("VecDeque")
                        && !path.ends_with("TryFromSliceError")
                        && !path.ends_with("TryReserveError")
                        && !path.ends_with("ParseBoolError")
            }
            ty::Adt(..) => self.keeps_iterator(t),
            _ => false,
        }
    }

    /// Whether this is a reference that Blood has as a `view T`.
    pub fn is_viewed(&mut self, t: Ty<'tcx>, span: Span) -> bool {
        t.is_ref() && !self.is_callable(t) && self.ty(t, span).is_ok_and(|shown| shown.starts_with("view "))
    }

    pub fn ty(&mut self, t: Ty<'tcx>, span: Span) -> R<String> {
        Ok(match t.kind() {
            ty::Bool => "bool".into(),
            ty::Char => "u32".into(),
            ty::Int(ty::IntTy::Isize) => "i64".into(),
            ty::Uint(ty::UintTy::Usize) => "u64".into(),
            ty::Uint(ty::UintTy::U128) => "rs.U128".into(),
            ty::Int(ty::IntTy::I128) => "rs.I128".into(),
            ty::Int(_) | ty::Uint(_) => t.to_string(),
            ty::Float(ty::FloatTy::F32 | ty::FloatTy::F64) => t.to_string(),
            ty::Str => "str".into(),
            ty::Never => "()".into(),
            ty::Tuple(ts) => {
                let ts = (ts.iter())
                    .map(|t| if self.is_function_ref(t) { Ok("()".into()) } else { self.ty(t, span) })
                    .collect::<R<Vec<_>>>()?;
                if ts.len() == 1 {
                    return no(span, "a tuple of one element");
                }
                format!("({})", ts.join(", "))
            }
            ty::Array(t, n) => {
                let Some(n) = n.try_to_target_usize(self.tcx) else { return no(span, "array length") };
                format!("[{}; {n}]", self.ty(*t, span)?)
            }
            ty::Adt(..) if let (Some(side), Some((_, item))) = (self.side, self.two_ways(t)) => match side {
                crate::two_ways::Side::Single => format!("Option<{}>", self.ty(item, span)?),
                crate::two_ways::Side::Count => "u64".into(),
            },
            ty::Adt(..) if let Some(slice) = self.unread_slice(t) => format!("Option<{}>", self.ty(slice, span)?),
            ty::Slice(of) if self.is_rows(t) => {
                format!("[Vec<{}>]", self.ty(of.peel_refs().builtin_index().unwrap(), span)?)
            }
            ty::Slice(t) => format!("[{}]", self.ty(*t, span)?),
            ty::Adt(..) if self.named(t) == Some(crate::paths::Named::BStr) || self.is_short_bytes(t) => "[u8]".into(),
            ty::Adt(..) if self.named(t) == Some(crate::paths::Named::PathBuf) => "rs.PathBuf".into(),
            ty::Adt(..) if self.named(t) == Some(crate::paths::Named::OsString) => "Vec<u8>".into(),
            ty::Ref(_, t, ty::Mutability::Not) => match t.kind() {
                ty::Str => "view str".into(),
                ty::Dynamic(..) if self.is_dyn_error(*t) => self.ty(*t, span)?,
                ty::Slice(_) => self.ty(*t, span)?,
                ty::Adt(..) if self.is_unsized_name(*t) || self.adt_is(*t, "CStr") => "[u8]".into(),
                ty::Ref(_, _, ty::Mutability::Not) => self.ty(*t, span)?,
                // Nothing changes behind a shared reference.
                ty::Ref(_, of, ty::Mutability::Mut) => {
                    self.ty(Ty::new_imm_ref(self.tcx, self.tcx.lifetimes.re_erased, *of), span)?
                }
                _ if self.by_value(*t) => self.ty(*t, span)?,
                _ => format!("view {}", self.ty(*t, span)?),
            },
            ty::Ref(_, t, ty::Mutability::Mut) => return no(span, format!("`&mut {t}` as a value")),
            ty::Dynamic(..) if self.is_object(t) => self.object_name(t),
            ty::Dynamic(..) if self.is_any(t) => self.any_name(),
            ty::Dynamic(..) if self.is_dyn_error(t) => format!("[rs.Link<{}>]", self.cause()),
            ty::Adt(..) if self.is_anyhow(t) => format!("rs.Error<{}>", self.cause()),
            ty::Adt(..) if let Some(inner) = self.seeded_of(t) => self.once_type(t, inner, span)?,
            ty::Adt(def, args) if def.did().is_local() => self.local_adt(*def, args)?,
            ty::Adt(def, args) => self.std_adt(t, *def, args, span)?,
            ty::FnPtr(..) => self.fn_pointer_type(t, span)?,
            _ => return no(span, format!("type `{t}`")),
        })
    }

    fn std_adt(&mut self, t: Ty<'tcx>, def: ty::AdtDef<'tcx>, args: GenericArgsRef<'tcx>, span: Span) -> R<String> {
        if let Some(shown) = self.writer_type(t, span)? {
            return Ok(shown);
        }
        let path = self.path(def.did());
        let one = |tr: &mut Self| tr.ty(args.type_at(0), span);
        if let Some(text) = self.shared_type(t, &path, args, span)? {
            return Ok(text);
        }
        Ok(match path.as_str() {
            "std::option::Option" if self.maybe_signature(t).is_some() => "Option<()>".into(),
            "std::option::Option" => format!("Option<{}>", one(self)?),
            "std::result::Result" => format!("Result<{}, {}>", one(self)?, self.ty(args.type_at(1), span)?),
            "std::ops::ControlFlow" => format!("rs.ControlFlow<{}, {}>", one(self)?, self.ty(args.type_at(1), span)?),
            "std::string::String" => "str".into(),
            // Only this list refers to them, so it owns them.
            "std::vec::Vec" if self.is_rows(t) => {
                let item = args.type_at(0).peel_refs().builtin_index().unwrap();
                format!("Vec<Vec<{}>>", self.ty(item, span)?)
            }
            "std::vec::Vec" => format!("Vec<{}>", one(self)?),
            "std::collections::VecDeque" => format!("std.VecDeque<{}>", one(self)?),
            "std::boxed::Box" if self.is_keeper(t) => "()".into(),
            "std::boxed::Box" if self.is_stored_function(t) => self.stored_type(t),
            "std::boxed::Box" => match args.type_at(0).kind() {
                ty::Str => "str".into(),
                ty::Slice(t) => format!("Vec<{}>", self.ty(*t, span)?),
                _ => format!("Box<{}>", one(self)?),
            },
            "std::ops::Range" => format!("rs.Range<{}>", one(self)?),
            "std::ops::RangeInclusive" => format!("rs.RangeInclusive<{}>", one(self)?),
            "std::cmp::Ordering" => "Ordering".into(),
            "std::cell::Cell" if self.owning_cell(t) => format!("rs.RefCell<{}>", one(self)?),
            "std::cell::Cell" => format!("std.cell.Cell<{}>", one(self)?),
            // Arithmetic wraps in all the code.
            "std::num::NonZero" | "std::num::Wrapping" => one(self)?,
            "std::marker::PhantomData" => "()".into(),
            "std::fmt::Error" => "rs.FmtError".into(),
            "std::fmt::Formatter" => "rs.Formatter".into(),
            "std::slice::EscapeAscii" => "str".into(),
            "std::num::ParseIntError" => "rs.ParseIntError".into(),
            "std::num::TryFromIntError" => "rs.TryFromIntError".into(),
            "std::collections::TryReserveError" => "rs.TryReserveError".into(),
            "bytemuck::PodCastError" => "rs.PodCastError".into(),
            "rustc_hash::FxHasher" => "rs.FxHasher".into(),
            path if path.starts_with("twox_hash::") && path.ends_with("::OneshotWithSecretError") => "()".into(),
            "std::str::Utf8Error" => "rs.Utf8Error".into(),
            "std::string::FromUtf8Error" => "rs.FromUtf8Error".into(),
            "std::string::FromUtf16Error" => "rs.FromUtf16Error".into(),
            "std::char::DecodeUtf16Error" => "rs.DecodeUtf16Error".into(),
            "std::vec::IntoIter" => format!("rs.IntoIter<{}>", one(self)?),
            _ if let Some(item) = self.kept_items(t) => format!("rs.SliceIter<{}>", self.ty(item, span)?),
            "std::cell::RefCell" if let Some(inner) = self.ref_cell(t) => self.ref_cell_type(t, inner, span)?,
            "std::cell::RefCell" => one(self)?,
            // Only a list that is iterated over gives one, and that has joined them all.
            "std::thread::ScopedJoinHandle" => self.ty(args.types().next().unwrap(), span)?,
            "std::sync::Arc" | "std::rc::Rc" if args.type_at(0).is_str() => "str".into(),
            // Shared items never change, so a copy means the same.
            "std::sync::Arc" | "std::rc::Rc" if args.type_at(0).is_slice() => {
                format!("Vec<{}>", self.ty(args.type_at(0).builtin_index().unwrap(), span)?)
            }
            "std::sync::Arc" | "std::rc::Rc" if self.is_keeper(t) => "()".into(),
            _ if self.is_weak(t) => "()".into(),
            // It would not be dropped either without this.
            "std::mem::ManuallyDrop" if self.dropped(args.type_at(0)) == crate::host::Dropped::Never => {
                self.ty(args.type_at(0), span)?
            }
            "std::sync::Arc" | "std::rc::Rc" if self.is_shared_bytes(t) => "Vec<u8>".into(),
            "std::ffi::FromBytesUntilNulError" => "rs.FromBytesUntilNulError".into(),
            "std::array::TryFromSliceError" => "rs.TryFromSliceError".into(),
            "std::sync::Condvar" | "std::sync::mpmc::RecvError" => "()".into(),
            "std::sync::mpsc::Receiver" => self.receiver_type(),
            // What it is printed as.
            "std::panic::Location" => "str".into(),
            "std::time::Instant" | "std::time::Duration" | "std::mem::Discriminant" => "u64".into(),
            "std::borrow::Cow" => match args.types().next().unwrap() {
                inner if inner.is_str() => "rs.CowStr".into(),
                inner if self.named(inner) == Some(crate::paths::Named::Path) => "rs.Cow<rs.PathBuf>".into(),
                inner if self.is_unsized_name(inner) => "rs.Cow<Vec<u8>>".into(),
                inner => match inner.builtin_index() {
                    Some(item) if inner.is_slice() => format!("rs.Cow<Vec<{}>>", self.ty(item, span)?),
                    _ => return no(span, format!("type `{t}`")),
                },
            },
            "std::convert::Infallible" => "rs.Infallible".into(),
            "std::cmp::Reverse" => format!("std.Reverse<{}>", one(self)?),
            _ if let Some(shown) = self.collection_type(t, span)? => shown,
            _ if let Some(shown) = self.table_type(t, span)? => shown,
            _ if let Some(shown) = self.rayon_type(&path) => shown.into(),
            _ => match self.file_type(&path).or_else(|| crate::host::host_type(&path)) {
                Some(name) => name.into(),
                None => return no(span, format!("type `{t}`")),
            },
        })
    }

    fn local_adt(&mut self, def: ty::AdtDef<'tcx>, args: GenericArgsRef<'tcx>) -> R<String> {
        let args = self.tcx.erase_and_anonymize_regions(args);
        if let Some(name) = self.types.get(&(def.did(), args)) {
            return name.clone();
        }
        let made = self.new_adt(def, args);
        if made.is_err() {
            self.types.insert((def.did(), args), made.clone());
        }
        made
    }

    fn new_adt(&mut self, def: ty::AdtDef<'tcx>, args: GenericArgsRef<'tcx>) -> R<String> {
        let tcx = self.tcx;
        if def.is_union() {
            return no(tcx.def_span(def.did()), "a union");
        }
        let mut name = self.base[&def.did()].clone();
        let mut suffix = String::new();
        for arg in args.iter() {
            if let Some(t) = arg.as_type() {
                suffix.push_str(&format!("_{}", self.short(t)));
            } else if let Some(c) = arg.as_const() {
                suffix.push_str(&format!("_{}", self.const_word(c)));
            }
        }
        if !suffix.is_empty() {
            name = self.unique(format!("{name}{suffix}"));
        }
        self.types.insert((def.did(), args), Ok(name.clone()));
        let item_span = tcx.def_span(def.did());
        let mut derives = Vec::new();
        let this = Ty::new_adt(tcx, def, args);
        if self.is_copy(this) && !self.owns_text(this) || self.copies_iter(this) {
            derives.push("Copy");
        }
        if self.derived_eq(this) {
            derives.push("Eq");
            if self.derived_ord(this) {
                derives.push("Ord");
            }
        }
        let mut text = String::new();
        if !derives.is_empty() {
            text.push_str(&format!("@derive({})\n", derives.join(", ")));
        }
        let lent = self.lent_fields(this);
        for (field, _) in self.function_places(this).iter().rev() {
            text.insert_str(0, &format!("// `{}`, a function, is passed beside this.\n", &field[1..]));
        }
        for (_, field, _) in &lent {
            text.insert_str(0, &format!("// `{field}`, a `&mut`, is passed beside this.\n"));
        }
        let fields = |tr: &mut Self, variant: &ty::VariantDef, sep: &str| -> R<String> {
            let mut out = Vec::new();
            let beside = tr.lent_variant(def).is_some_and(|at| def.variant(at).def_id == variant.def_id);
            for (i, field) in variant.fields.iter().enumerate() {
                if tr.is_perhaps_field(this, i) {
                    out.push(format!("{}: bool", field_name(field)));
                    continue;
                }
                if beside && lent.iter().any(|l| l.0 == i) || tr.is_left_out(field) {
                    continue;
                }
                let t = field.ty(tcx, args);
                let t = tcx.normalize_erasing_regions(tr.env(), t);
                if def.is_struct() && tr.field_function(t).is_some() {
                    continue;
                }
                let shown = if tr.owned_text(def, field) {
                    "str".into()
                } else if tr.owned_list(def, field) {
                    format!(
                        "Vec<{}>",
                        tr.ty(t.builtin_deref(true).unwrap().builtin_index().unwrap(), tcx.def_span(field.did))?
                    )
                } else {
                    tr.ty(t, tcx.def_span(field.did))?
                };
                out.push(format!("{}: {shown}", field_name(field)));
            }
            Ok(out.join(sep))
        };
        if def.is_enum() {
            let open: Option<Vec<_>> = self.open_parts(this).map(|p| p.into_iter().flatten().collect());
            let names = |n: usize| (0..n).map(|i| format!("T{i}")).collect::<Vec<_>>();
            let shown = match &open {
                Some(parts) => format!("{name}<{}>", names(parts.len()).join(", ")),
                None => name.clone(),
            };
            text.push_str(&format!("pub enum {shown} {{\n"));
            let mut at = 0;
            for variant in def.variants() {
                let variant_name = variant_name(variant);
                match variant.ctor_kind() {
                    Some(CtorKind::Const) => text.push_str(&format!("{variant_name}\n")),
                    Some(CtorKind::Fn) => {
                        let list = fields(self, variant, "\u{1}")?;
                        let mut types: Vec<_> =
                            list.split('\u{1}').map(|f| f.split_once(": ").unwrap().1.to_owned()).collect();
                        if open.is_some() {
                            types = names(at + types.len()).split_off(at);
                        }
                        text.push_str(&format!("{variant_name}({})\n", types.join(", ")));
                    }
                    None if open.is_some() => {
                        let given = variant.fields.iter().enumerate();
                        let list: Vec<_> = given.map(|(i, f)| format!("{}: T{}", field_name(f), at + i)).collect();
                        text.push_str(&format!("{variant_name} {{ {} }}\n", list.join(", ")));
                    }
                    None => text.push_str(&format!("{variant_name} {{ {} }}\n", fields(self, variant, ", ")?)),
                }
                at += variant.fields.len();
            }
            if def.variants().is_empty() {
                return no(item_span, "an enum without variants");
            }
            if let Some(parts) = open {
                // A part that has the enum in it would need a type without an end.
                let whole = (def.did(), args);
                self.types.insert(whole, no(item_span, "an enum with a cell, which holds itself"));
                let parts = parts.into_iter().map(|t| self.ty(t, item_span)).collect::<R<Vec<_>>>()?;
                text.push_str("}\n");
                self.type_text.insert(name.clone(), text);
                let shown = format!("{name}<{}>", parts.join(", "));
                self.types.insert(whole, Ok(shown.clone()));
                return Ok(shown);
            }
        } else {
            text.push_str(&format!("pub struct {name} {{\n"));
            let list = fields(self, def.non_enum_variant(), "\n")?;
            text.push_str(&list);
            if !list.is_empty() {
                text.push('\n');
            }
        }
        text.push_str("}\n");
        self.type_text.insert(name.clone(), text);
        Ok(name)
    }

    /// The local implementation of a trait for `t`, if there is one.
    pub fn trait_impl(&self, t: Ty<'tcx>, lang: Option<DefId>, other: Option<Ty<'tcx>>) -> Option<DefId> {
        let trait_id = lang?;
        let tcx = self.tcx;
        let method = tcx.associated_items(trait_id).in_definition_order().find(|i| i.is_fn())?.def_id;
        let mut list: Vec<ty::GenericArg<'tcx>> = vec![t.into()];
        list.extend(other.map(ty::GenericArg::from));
        let args = tcx.mk_args(&list);
        let found = ty::Instance::try_resolve(tcx, self.env(), method, args).ok()??;
        let parent = tcx.opt_parent(found.def_id())?;
        matches!(tcx.def_kind(parent), DefKind::Impl { .. }).then_some(parent)
    }

    /// Whether Blood's `==` on this type means what Rust's does.
    pub fn derived_eq(&self, t: Ty<'tcx>) -> bool {
        self.same_parts(t) && !self.keeps_text(t) && !self.lacks(t, false)
    }

    /// Whether Rust's `==` on this type compares each part.
    pub fn same_parts(&self, t: Ty<'tcx>) -> bool {
        self.structural(t, self.tcx.lang_items().eq_trait(), true)
    }

    /// Whether both have a derived `==`, and it is the one between them: a type of the crate can
    /// also be compared with another type.
    pub fn derived_both(&self, a: Ty<'tcx>, b: Ty<'tcx>) -> bool {
        let own = |t: Ty<'tcx>| t.walk().filter_map(|p| p.as_type()?.ty_adt_def()).filter(|d| d.did().is_local());
        own(a).eq(own(b)) && self.derived_eq(a) && self.derived_eq(b)
    }

    pub fn derived_ord(&self, t: Ty<'tcx>) -> bool {
        self.structural(t, self.tcx.get_diagnostic_item(rustc_span::sym::Ord), false)
            && !self.keeps_text(t)
            && !self.lacks(t, true)
    }

    /// Whether Blood has no `==`, or no order, for a part of `t`.
    fn lacks(&self, t: Ty<'tcx>, order: bool) -> bool {
        match t.kind() {
            ty::Slice(_) | ty::Array(..) if order => true,
            ty::Ref(_, t, _) | ty::Slice(t) | ty::Array(t, _) => self.lacks(*t, order),
            ty::Tuple(ts) => ts.len() > 4 || ts.iter().any(|t| self.lacks(t, order)),
            ty::Adt(def, args) if def.did().is_local() => def.all_fields().any(|f| {
                let field = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                !self.holds(field, *def) && self.lacks(field, order)
            }),
            // A boxed slice is a vector.
            ty::Adt(_, args) if self.adt_is(t, "Box") => {
                let of = args.type_at(0);
                self.lacks(of.builtin_index().unwrap_or(of), order)
            }
            ty::Adt(..) if self.boxed_once(t).is_some() => true,
            ty::Adt(_, args) => args.types().any(|t| self.lacks(t, order)),
            _ => false,
        }
    }

    /// Whether a value of this type, itself no reference, has a `&str` or `&[T]` in it.
    pub fn holds_view(&self, t: Ty<'tcx>) -> bool {
        self.holds_view_(t, &mut HashSet::new())
    }

    /// Types can hold each other: one in `seen` adds nothing.
    fn holds_view_(&self, t: Ty<'tcx>, seen: &mut HashSet<Ty<'tcx>>) -> bool {
        !t.is_ref()
            && self.maybe_signature(t).is_none()
            && match t.kind() {
                ty::Tuple(ts) => ts.iter().any(|t| t.is_ref() && !self.is_callable(t) || self.holds_view_(t, seen)),
                ty::Array(t, _) => t.is_ref() || self.holds_view_(*t, seen),
                ty::Adt(def, args) if def.did().is_local() => {
                    seen.insert(t)
                        && self.kept_fields(*def).any(|f| {
                            let field = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                            let lent = field.ref_mutability() == Some(ty::Mutability::Mut)
                                || self.field_function(field).is_some();
                            !self.holds(field, *def)
                                && !lent
                                && !self.owned_list(*def, f)
                                && (field.is_ref() || self.holds_view_(field, seen))
                        })
                }
                // A tree holds copies, and a writer to a lent file its number.
                ty::Adt(_, args) => {
                    self.kept_iter(t)
                        || !self.is_tree(t)
                            && !self.is_writer(t)
                            && args.types().any(|t| t.is_ref() || self.holds_view_(t, seen))
                }
                _ => false,
            }
    }

    /// Whether a type of the crate in `t` has a `&str` in it. Blood can't derive `==` for that.
    fn keeps_text(&self, t: Ty<'tcx>) -> bool {
        self.keeps_text_(t, &mut HashSet::new())
    }

    fn keeps_text_(&self, t: Ty<'tcx>, seen: &mut HashSet<Ty<'tcx>>) -> bool {
        match t.kind() {
            ty::Ref(_, t, _) | ty::Slice(t) | ty::Array(t, _) => self.keeps_text_(*t, seen),
            ty::Tuple(ts) => ts.iter().any(|t| self.keeps_text_(t, seen)),
            ty::Adt(def, args) if def.did().is_local() => {
                seen.insert(t)
                    && def.all_fields().any(|f| {
                        let field = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                        self.keeps_text_(field, seen)
                            || field.walk().any(|a| a.as_type().is_some_and(|t| t.is_ref() && t.peel_refs().is_str()))
                    })
            }
            ty::Adt(_, args) => args.types().any(|t| self.keeps_text_(t, seen)),
            _ => false,
        }
    }

    fn structural(&self, t: Ty<'tcx>, tr: Option<DefId>, two: bool) -> bool {
        self.structural_(t, tr, two, &mut Vec::new())
    }

    fn structural_(&self, t: Ty<'tcx>, tr: Option<DefId>, two: bool, around: &mut Vec<Ty<'tcx>>) -> bool {
        match t.kind() {
            ty::Bool | ty::Char | ty::Str | ty::Uint(_) | ty::Int(_) => true,
            ty::Ref(_, t, _) | ty::Slice(t) | ty::Array(t, _) => self.structural_(*t, tr, two, around),
            ty::Tuple(ts) => ts.iter().all(|t| self.structural_(t, tr, two, around)),
            ty::Adt(def, args) if def.did().is_local() => {
                let Some(found) = self.trait_impl(t, tr, two.then_some(t)) else { return false };
                // A type that holds itself is as good as the rest of it.
                if around.contains(&t) {
                    return two;
                }
                around.push(t);
                let good = self.tcx.is_automatically_derived(found)
                    && !self.carries(t)
                    && def.all_fields().all(|f| {
                        let field = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                        (two || !self.holds(field, *def)) && self.structural_(field, tr, two, around)
                    });
                around.pop();
                good
            }
            ty::Adt(..) if self.shared_of(t).is_some() => self.structural_(self.shared_of(t).unwrap(), tr, two, around),
            ty::Adt(def, args) => {
                let path = self.path(def.did());
                match path.as_str() {
                    "std::string::String" | "std::cmp::Ordering" => two || path.ends_with("Ordering"),
                    "std::path::PathBuf" | "std::ffi::OsString" | "std::ffi::OsStr" | "std::io::ErrorKind" => two,
                    "bstr::BString" | "bstr::BStr" | "bytemuck::PodCastError" => two,
                    "std::option::Option"
                    | "std::result::Result"
                    | "std::ops::ControlFlow"
                    | "std::vec::Vec"
                    | "std::boxed::Box"
                    | "std::num::NonZero"
                    | "std::ops::Range" => args
                        .types()
                        .filter(|t| !self.adt_is(*t, "Global"))
                        .all(|t| self.structural_(t, tr, two, around)),
                    "std::collections::BTreeMap" | "std::collections::BTreeSet" => {
                        two && args
                            .types()
                            .filter(|t| !self.adt_is(*t, "Global"))
                            .all(|t| self.structural_(t, tr, two, around))
                    }
                    "std::marker::PhantomData" | "std::num::ParseIntError" => true,
                    "std::env::VarError" => two,
                    "std::time::SystemTime" | "std::time::Duration" | "std::time::Instant" => true,
                    "std::mem::Discriminant" => two,
                    _ => false,
                }
            }
            _ => false,
        }
    }

    pub fn holds(&self, t: Ty<'tcx>, def: ty::AdtDef<'tcx>) -> bool {
        t.walk().any(|a| a.as_type().is_some_and(|t| matches!(t.kind(), ty::Adt(d, _) if *d == def)))
    }

    /// A generated function, made once for each key.
    pub fn helper(&mut self, key: String, name: String, make: impl FnOnce(&mut Self, &str) -> R<FnOut>) -> R<String> {
        if let Some(name) = self.helpers.get(&key) {
            return Ok(name.clone());
        }
        let name = self.unique(name);
        self.helpers.insert(key, name.clone());
        let made = make(self, &name).inspect_err(|_| {
            self.failed.insert(name.clone());
        })?;
        self.fns.push(made);
        Ok(name)
    }

    /// How a parameter is passed, and its type.
    pub fn param_type(&mut self, t: Ty<'tcx>, span: Span) -> R<(&'static str, String)> {
        if self.carries(t) && self.lent_fields(t).is_empty() && !self.all_beside(t) {
            let what =
                if self.carries_lent(t) { "a struct in it that has a `&mut` field" } else { "a function deep in it" };
            return no(span, format!("a parameter with {what}"));
        }
        self.param_shape(t, span)
    }

    /// The same for one of a function that is called by its name, with all that goes beside it.
    pub fn param_shape(&mut self, t: Ty<'tcx>, span: Span) -> R<(&'static str, String)> {
        Ok(match t.kind() {
            // Blood refuses a change of such a parameter, so none is lost.
            ty::Ref(_, inner, ty::Mutability::Mut) if inner.ref_mutability() == Some(ty::Mutability::Not) => {
                return self.param_type(*inner, span);
            }
            ty::Ref(_, inner, ty::Mutability::Mut) if self.is_object(*inner) => {
                return no(span, format!("`{t}`, which changes a value of a type that is not known"));
            }
            ty::Ref(_, inner, ty::Mutability::Mut) => ("mut ", self.ty(*inner, span)?),
            ty::Ref(..) => {
                let text = self.ty(t, span)?;
                let text =
                    if text == "view str" { text } else { text.strip_prefix("view ").unwrap_or(&text).to_owned() };
                ("", text)
            }
            _ if self.is_copy(t) => ("", self.ty(t, span)?),
            _ => ("move ", self.ty(t, span)?),
        })
    }

    /// Whether the `i`th argument is a struct of `Copy` values and some references, that is not `Copy` just
    /// because nobody said so, and the function neither changes it nor lets a reference out of it.
    /// Giving it away is then no different from lending it, and Blood ties less to it.
    pub fn is_lent_whole(&self, def: DefId, sig: &ty::FnSig<'tcx>, i: usize) -> bool {
        let t = sig.inputs()[i];
        if self.is_lent_list(def, sig, i) {
            return true;
        }
        let ty::Adt(of, args) = t.kind() else { return false };
        let copied =
            |f: &ty::FieldDef| self.is_copy(self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args)));
        if !of.is_struct()
            || !of.did().is_local()
            || self.dropped(t) != crate::host::Dropped::Never
            || !self.refers(t)
            || self.refers(sig.output())
            || self.stores_views(sig.inputs())
            || !of.all_fields().all(copied)
        {
            return false;
        }
        let Some(body) = def.as_local().and_then(|def| self.tcx.hir_maybe_body_owned_by(def)) else { return false };
        let mut changed = false;
        body.params[i].pat.walk_always(|p| {
            changed |= matches!(p.kind, rustc_hir::PatKind::Binding(mode, ..) if mode.1.is_mut());
        });
        !changed
    }

    fn fn_pointer_type(&mut self, pointer: Ty<'tcx>, span: Span) -> R<String> {
        let sig = self.tcx.instantiate_bound_regions_with_erased(pointer.fn_sig(self.tcx));
        if sig.inputs().iter().chain([&sig.output()]).any(|&t| self.is_iterator(t)) || self.carries(sig.output()) {
            return no(span, format!("type `{pointer}`"));
        }
        let mut inputs = Vec::new();
        for (i, &t) in sig.inputs().iter().enumerate() {
            let (mode, mut shown) = self.param_type(t, span)?;
            let looks = self.pointer_looks(pointer, i);
            if looks {
                shown = "str".into();
            }
            if !self.function_places(t).is_empty() {
                return no(span, format!("type `{pointer}`"));
            }
            let mode = if looks || self.pointer_moves(sig.inputs(), t) { "move " } else { mode };
            inputs.push(format!("{mode}{shown}"));
            for (_, _, of) in self.lent_fields(t) {
                let (mode, shown) = self.beside_type(t, of, span)?;
                inputs.push(format!("{mode}{shown}"));
            }
        }
        Ok(format!("fn({}) -> {}", inputs.join(", "), self.given_type(sig.output(), span)?))
    }

    /// What a function value gives. Blood lets it give no view of a range in its argument, which is copied.
    pub fn given_type(&mut self, output: Ty<'tcx>, span: Span) -> R<String> {
        self.ty(if self.gives_range(output) { output.peel_refs() } else { output }, span)
    }

    pub fn gives_range(&self, output: Ty<'tcx>) -> bool {
        output.is_ref() && self.adt_is(output.peel_refs(), "Range")
    }

    pub fn known_helper(&self, key: &str) -> Option<String> {
        self.helpers.get(key).cloned()
    }

    /// Name a helper before its body is written, so that it can call itself.
    pub fn reserve_helper(&mut self, key: String, name: String) -> String {
        let name = self.unique(name);
        self.helpers.insert(key.clone(), name.clone());
        self.begun.push(key);
        name
    }

    pub fn run(&mut self) {
        while let Some((def, args, name)) = self.next() {
            let known = self.fns.len();
            let before = std::mem::take(&mut self.translated);
            let made = crate::exprs::function(self, def, args, &name);
            let bodies = std::mem::replace(&mut self.translated, before);
            self.translated.extend(&bodies);
            self.bodies.insert(name.clone(), bodies.into_iter().collect());
            match made {
                Ok(done) => self.fns.push(done),
                Err(error) => {
                    self.refused_locks(&error.1);
                    self.errors.push(error);
                    self.failed.insert(name);
                    // A helper that was not finished is begun again where it is needed next.
                    for key in std::mem::take(&mut self.begun) {
                        if self.fns.iter().all(|f| f.name != self.helpers[&key]) {
                            self.helpers.remove(&key);
                        }
                    }
                }
            }
            self.begun.clear();
            self.written_for.extend(self.fns.iter().skip(known).map(|f| (f.name.clone(), def.to_def_id())));
        }
        self.write_objects();
        self.drop_failed();
    }

    /// Whether a function waits to be translated.
    pub fn is_asked(&self) -> bool {
        !self.queue.is_empty()
    }

    /// The next function to translate; what the methods of a `dyn` stand for comes last.
    fn next(&mut self) -> Option<(LocalDefId, GenericArgsRef<'tcx>, String)> {
        while self.queue.is_empty() && self.fill_objects() {}
        self.queue.pop_front()
    }

    /// Functions that need a caller from another crate, and all that call them.
    pub fn uncall(&mut self, names: &[String]) {
        for name in names {
            for id in self.bodies.get(name).into_iter().flatten() {
                self.translated.remove(id);
            }
            self.failed.insert(name.clone());
        }
        self.fns.retain(|f| !names.contains(&f.name));
    }

    /// What calls a refused function goes too, so that the rest still builds.
    pub fn drop_failed(&mut self) {
        loop {
            let failed: Vec<String> = (self.fns.iter())
                .filter(|f| f.calls.iter().any(|c| self.failed.contains(c)))
                .map(|f| f.name.clone())
                .collect();
            if failed.is_empty() {
                break;
            }
            self.failed.extend(failed);
            self.fns.retain(|f| !self.failed.contains(&f.name));
        }
    }

    /// Whether an item is from a dependency, of which only what is used counts.
    pub fn is_merged(&self, id: LocalDefId) -> bool {
        match self.tcx.def_path(id.to_def_id()).data.first().map(|d| d.data) {
            Some(rustc_hir::definitions::DefPathData::TypeNs(name)) => self.merged.iter().any(|m| m == name.as_str()),
            _ => false,
        }
    }

    /// Where the functions of dependencies are that this crate's own functions
    /// lead to. One whose only caller is refused is not among them.
    pub fn reached(&self) -> std::collections::BTreeSet<String> {
        let calls: HashMap<&str, _> = self.fns.iter().map(|f| (f.name.as_str(), &f.calls)).collect();
        let own = |name: &str| self.bodies.get(name).is_some_and(|ids| ids.iter().any(|&id| !self.is_merged(id)));
        let mut left: Vec<&str> = calls.keys().copied().filter(|name| own(name)).collect();
        let mut led: HashSet<&str> = left.iter().copied().collect();
        while let Some(name) = left.pop() {
            let next = calls[name].iter().map(String::as_str);
            left.extend(next.filter(|&n| calls.contains_key(n) && led.insert(n)));
        }
        (led.into_iter().filter_map(|name| self.bodies.get(name)).flatten())
            .filter_map(|&id| self.merged_place(id))
            .collect()
    }

    /// The file and line of a function of a dependency.
    pub fn merged_place(&self, id: LocalDefId) -> Option<String> {
        if !self.is_merged(id) || !matches!(self.tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn) {
            return None;
        }
        let at = self.tcx.sess.source_map().span_to_diagnostic_string(self.tcx.def_span(id).shrink_to_lo());
        Some(at.rsplitn(4, ':').last().unwrap().to_owned())
    }

    /// By Blood function: the place and name of the function that it was written for.
    pub fn origins(&self) -> Vec<String> {
        (self.written_for.iter())
            .map(|(name, def)| {
                let at = self.tcx.sess.source_map().span_to_diagnostic_string(self.tcx.def_span(*def));
                format!("{name}\t{at}\t{}", self.tcx.def_path_str(*def))
            })
            .collect()
    }

    /// Refuse the functions that nothing translated, and count them: a generic
    /// one, or one that is written out where it is called, needs a call.
    pub fn report_uncalled(&mut self) -> usize {
        let before = self.errors.len();
        for id in self.tcx.hir_crate_items(()).definitions() {
            if !matches!(self.tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn)
                || self.translated.contains(&id)
                || self.is_merged(id)
                || !self.tcx.is_mir_available(id.to_def_id())
                || self.tcx.is_automatically_derived(self.tcx.local_parent(id).to_def_id())
                || self.generated_main(id)
            {
                continue;
            }
            // The compiler has run a private `const fn` that no translated function calls.
            if self.tcx.is_const_fn(id.to_def_id()) && !self.tcx.effective_visibilities(()).is_reachable(id) {
                continue;
            }
            let message = "a function that depends on its call, and that nothing in this crate calls";
            self.errors.push((self.tcx.def_span(id), message.into()));
        }
        self.errors.len() - before
    }

    /// The value of a constant as a Blood literal.
    pub fn valtree(&mut self, value: ty::Value<'tcx>, span: Span) -> R<String> {
        let t = value.ty;
        match t.kind() {
            ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) => {
                let bits = value.valtree.to_leaf().to_bits_unchecked();
                return Ok(self.scalar(t, bits));
            }
            ty::Str => {
                let bytes: Vec<u8> = value.to_branch().iter().map(|b| b.to_leaf().to_u8()).collect();
                return Ok(quote(std::str::from_utf8(&bytes).map_err(|_| (span, "string constant".to_owned()))?));
            }
            ty::Float(ty::FloatTy::F64) => {
                return Ok(format!("std.f64.from_bits(0x{:x})", value.valtree.to_leaf().to_bits_unchecked()));
            }
            ty::Float(ty::FloatTy::F32) => {
                return Ok(format!("std.f32.from_bits(0x{:x})", value.valtree.to_leaf().to_bits_unchecked()));
            }
            ty::Float(_) | ty::RawPtr(..) | ty::FnPtr(..) => return no(span, format!("a constant with a `{t}`")),
            ty::Pat(inner, _) => {
                return self.valtree(ty::Value { ty: *inner, valtree: value.valtree }, span);
            }
            ty::Ref(_, inner, _) => {
                if let Some(text) = self.lent_bytes(*inner, value.valtree) {
                    return Ok(text);
                }
                return self.valtree(ty::Value { ty: *inner, valtree: value.valtree }, span);
            }
            _ => {}
        }
        if let Some(text) = self.constant_time(value, span)? {
            return Ok(text);
        }
        let parts: Vec<ty::Value<'tcx>> = value.to_branch().iter().map(|c| c.to_value()).collect();
        Ok(match t.kind() {
            ty::Array(..) | ty::Slice(_) => {
                format!("[{}]", parts.into_iter().map(|p| self.valtree(p, span)).collect::<R<Vec<_>>>()?.join(", "))
            }
            ty::Tuple(ts) if ts.is_empty() => "()".into(),
            ty::Tuple(_) => {
                format!("({})", parts.into_iter().map(|p| self.valtree(p, span)).collect::<R<Vec<_>>>()?.join(", "))
            }
            // Its field has a type of its own.
            ty::Adt(..) if self.adt_is(t, "NonZero") => {
                let bits = parts[0].to_branch()[0].to_value().valtree.to_leaf().to_bits_unchecked();
                self.scalar(t.walk().nth(1).unwrap().expect_ty(), bits)
            }
            ty::Adt(def, _) => {
                let (index, parts) = if def.is_enum() {
                    (parts[0].valtree.to_leaf().to_u32() as usize, &parts[1..])
                } else {
                    (0, &parts[..])
                };
                let texts = parts.iter().map(|p| self.valtree(*p, span)).collect::<R<Vec<_>>>()?;
                self.construct(
                    t,
                    rustc_abi::VariantIdx::from_usize(index),
                    texts.into_iter().enumerate().collect(),
                    span,
                )?
            }
            _ => return no(span, format!("constant of type `{t}`")),
        })
    }

    pub fn scalar(&self, t: Ty<'tcx>, bits: u128) -> String {
        match t.kind() {
            ty::Bool => (bits != 0).to_string(),
            ty::Char => format!("{bits}u32"),
            ty::Uint(ty::UintTy::Usize) => format!("{bits}u64"),
            ty::Uint(ty::UintTy::U128) => format!("rs.U128 {{ hi: {}, lo: {} }}", bits >> 64, bits as u64),
            ty::Int(ty::IntTy::I128) => {
                let hi = (bits >> 64) as i64;
                format!(
                    "rs.I128 {{ hi: {}, lo: {} }}",
                    if hi == i64::MIN { "std.i64.MIN".into() } else { hi.to_string() },
                    bits as u64
                )
            }
            ty::Uint(_) => format!("{bits}{t}"),
            ty::Int(int) => {
                let width = int.bit_width().unwrap_or(64);
                let value = ((bits << (128 - width)) as i128) >> (128 - width);
                let t = if width == 64 { "i64".to_owned() } else { t.to_string() };
                // The least value has no positive counterpart to negate.
                if value == -(1i128 << (width - 1)) { format!("std.{t}.MIN") } else { format!("{value}{t}") }
            }
            _ => bits.to_string(),
        }
    }

    /// A struct, tuple struct or enum value from the texts of its fields.
    pub fn construct(
        &mut self,
        t: Ty<'tcx>,
        index: rustc_abi::VariantIdx,
        mut fields: Vec<(usize, String)>,
        span: Span,
    ) -> R<String> {
        let ty::Adt(def, _) = t.kind() else { return no(span, "constructor") };
        let path = self.path(def.did());
        let variant = def.variant(index);
        let mut values = fields.clone();
        values.sort_by_key(|f| f.0);
        if path == "std::num::NonZero" {
            return Ok(values.remove(0).1);
        }
        if path == "std::marker::PhantomData" {
            return Ok("()".into());
        }
        if path == "std::cmp::Reverse" {
            return Ok(format!("{} {{ value: {} }}", self.ty(t, span)?, values.remove(0).1));
        }
        for (i, value) in &mut fields {
            let field = &variant.fields[rustc_abi::FieldIdx::from_usize(*i)];
            if !value.starts_with('"') && self.owned_text(*def, field) {
                *value = format!("rs.own_text({value})");
            } else if self.owned_list(*def, field) {
                *value = format!("std.slice.to_vec({value})");
            }
        }
        let mut values = fields.clone();
        values.sort_by_key(|f| f.0);
        if let Some(inner) = self.cow_of(t)
            && variant.name.as_str() == "Borrowed"
        {
            values[0].1 = self.lent_copy(inner, &values[0].1);
        }
        let name = self.ty(t, span)?;
        if def.is_enum() {
            let name =
                if path == "std::option::Option" || path == "std::result::Result" { String::new() } else { name };
            let head = format!("{name}.{}", variant_name(variant));
            return Ok(match variant.ctor_kind() {
                Some(CtorKind::Const) => head,
                Some(CtorKind::Fn) => {
                    format!("{head}({})", values.into_iter().map(|v| v.1).collect::<Vec<_>>().join(", "))
                }
                None => format!("{head} {{ {} }}", self.fields(variant, fields)),
            });
        }
        if !def.did().is_local()
            && !path.starts_with("std::ops::Range")
            && !matches!(path.as_str(), "std::fmt::Error" | "std::string::String")
        {
            return no(span, format!("a constructor of `{path}`"));
        }
        if fields.is_empty() {
            Ok(format!("{name} {{}}"))
        } else {
            Ok(format!("{name} {{ {} }}", self.fields(variant, fields)))
        }
    }

    fn fields(&self, variant: &ty::VariantDef, fields: Vec<(usize, String)>) -> String {
        fields
            .into_iter()
            .map(|(i, v)| format!("{}: {v}", field_name(&variant.fields[rustc_abi::FieldIdx::from_usize(i)])))
            .collect::<Vec<_>>()
            .join(", ")
    }

    /// The value of a constant number, spelled out.
    pub fn value_of(&mut self, def: DefId, args: GenericArgsRef<'tcx>, t: Ty<'tcx>, span: Span) -> Option<R<String>> {
        let args = self.tcx.erase_and_anonymize_regions(args);
        let instance = ty::Instance::try_resolve(self.tcx, self.env(), def, args).ok()??;
        let id = rustc_middle::mir::interpret::GlobalId { instance, promoted: None };
        let tree = self.tcx.const_eval_global_id_for_typeck(self.env(), id, span).ok()?.ok()?;
        Some(self.valtree(ty::Value { ty: t, valtree: tree }, span))
    }

    /// The value of a static that is computed, also with enums, if it has no parts but numbers.
    pub fn plain_static(&mut self, bytes: ConstAllocation<'tcx>, t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let alloc_id = self.tcx.reserve_and_set_memory_alloc(bytes);
        let whole = ConstValue::Indirect { alloc_id, offset: rustc_abi::Size::ZERO };
        self.known_value(whole, t, span)
    }

    fn known_value(&mut self, value: ConstValue, t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let number = match t.kind() {
            ty::Adt(_, args) if self.adt_is(t, "NonZero") => args.type_at(0),
            _ => t,
        };
        if matches!(number.kind(), ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_)) {
            return Ok(value.try_to_scalar_int().map(|n| self.scalar(number, n.to_bits_unchecked())));
        }
        if !matches!(t.kind(), ty::Adt(def, _) if !def.is_union()) && !matches!(t.kind(), ty::Tuple(_) | ty::Array(..))
        {
            return Ok(None);
        }
        let Some(parts) = self.tcx.try_destructure_mir_constant_for_user_output(value, t) else { return Ok(None) };
        let mut texts = Vec::new();
        for &(part, of) in parts.fields {
            let Some(text) = self.known_value(part, of, span)? else { return Ok(None) };
            texts.push(text);
        }
        Ok(Some(match t.kind() {
            ty::Array(..) => format!("[{}]", texts.join(", ")),
            ty::Tuple(_) => format!("({})", texts.join(", ")),
            _ => {
                let variant = parts.variant.unwrap_or(rustc_abi::FIRST_VARIANT);
                self.construct(t, variant, texts.into_iter().enumerate().collect(), span)?
            }
        }))
    }

    /// Whether a struct refers to a list of other than bytes.
    fn lists_in_fields(&self, t: Ty<'tcx>) -> bool {
        let ty::Adt(def, args) = t.kind() else { return false };
        let list = |t: Ty<'tcx>| matches!(t.kind(), ty::Slice(item) if *item != self.tcx.types.u8);
        def.is_struct()
            && def.did().is_local()
            && def.all_fields().any(|f| {
                let of = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                of.is_ref() && list(of.peel_refs())
            })
    }

    /// A named constant: a Blood `const` for a plain item, a literal otherwise.
    /// `None` if its type has no constant form, so that its body is used instead.
    pub fn constant(&mut self, def: DefId, args: GenericArgsRef<'tcx>, t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let plain = def.is_local() && !args.has_non_region_param() && self.base.contains_key(&def);
        if plain && let Some(known) = self.constant_names.get(&def) {
            return Ok(known.clone());
        }
        let tcx = self.tcx;
        let args = tcx.erase_and_anonymize_regions(args);
        let instance = match ty::Instance::try_resolve(tcx, self.env(), def, args) {
            Ok(Some(instance)) => instance,
            _ => return no(span, "an unresolved constant"),
        };
        let id = rustc_middle::mir::interpret::GlobalId { instance, promoted: None };
        // rustc reads no longer list as a value, and says so in an error.
        let bytes = t.is_ref() && matches!(t.peel_refs().kind(), ty::Str | ty::Slice(_));
        if bytes
            && (t.peel_refs().is_str() || t.peel_refs().builtin_index() == Some(tcx.types.u8))
            && let Ok(known) = tcx.const_eval_global_id(self.env(), id, span)
            && let Some(len) = known.try_get_slice_bytes_for_diagnostics(tcx).map(<[u8]>::len)
            && len > 50_000
        {
            return no(span, format!("a constant with a list of {len} items"));
        }
        if let ty::Array(_, len) = t.peel_refs().kind()
            && let Some(len) = len.try_to_target_usize(tcx).filter(|&n| n > 50_000)
        {
            return no(span, format!("a constant with a list of {len} items"));
        }
        let value = match tcx.const_eval_global_id_for_typeck(self.env(), id, span) {
            Ok(Ok(tree)) => Some(ty::Value { ty: t, valtree: tree }),
            _ => None,
        };
        let text = match value {
            Some(value) => self.valtree(value, span)?,
            None => {
                if plain {
                    self.constant_names.insert(def, None);
                }
                return Ok(None);
            }
        };
        // A text of its own: Blood lets no view of a constant one leave a function.
        if !plain || t.is_ref() && t.peel_refs().is_str() {
            return Ok(Some(text));
        }
        let name = self.base[&def].clone();
        let shown = match t.kind() {
            // A slice constant needs its length to be stored as an array.
            ty::Ref(_, inner, _) if inner.is_slice() => {
                let ty::Slice(item) = inner.kind() else { unreachable!() };
                let len = value.unwrap().to_branch().len();
                format!("[{}; {len}]", self.ty(*item, span)?)
            }
            // Blood keeps no view in a constant.
            ty::Ref(_, inner, _) if inner.is_array() => self.ty(*inner, span)?,
            _ => self.ty(t, span)?,
        };
        let texts = t.peel_refs().walk().any(|a| a.as_type().is_some_and(|t| t.is_ref() || self.holds_view(t)));
        let made = if texts {
            // One with lists in the items of a list can't leave the function that stands for it.
            let lists = |t: Ty<'tcx>| {
                let ty::Adt(def, args) = t.kind() else { return false };
                def.is_struct()
                    && def.all_fields().any(|f| {
                        let of = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                        of.is_ref() && matches!(of.peel_refs().kind(), ty::Slice(item) if item.is_ref())
                    })
            };
            if t.builtin_index().is_some_and(lists) {
                return no(span, "a constant list of structs with lists of references");
            }
            let nested = t.peel_refs().builtin_index().is_some_and(|item| {
                item.walk()
                    .filter_map(|a| a.as_type())
                    .any(|t| t.is_ref() && t.peel_refs().builtin_index().is_some_and(|of| of != self.tcx.types.u8))
                    || self.lists_in_fields(item)
            });
            // Blood has no constant with texts inside.
            let name = self.unique(format!("{}_const", safe(&name.to_lowercase())));
            if nested {
                self.spelled_out.insert(format!("{name}()"), unsuffixed(&text));
            } else {
                let made = format!("\nfn {name}() -> {shown} {{\n{}\n}}\n", unsuffixed(&text));
                self.constants.insert(name.clone(), made);
            }
            format!("{name}()")
        } else {
            self.constants.insert(name.clone(), format!("pub const {name}: {shown} = {}\n", unsuffixed(&text)));
            name
        };
        self.constant_names.insert(def, Some(made.clone()));
        self.constant_types.insert(made.clone(), shown);
        let name = made;
        Ok(Some(name))
    }

    /// Who needs a service: a function that uses one, and its callers.
    fn spread_needs(&mut self) {
        let index: HashMap<String, usize> = self.fns.iter().enumerate().map(|(i, f)| (f.name.clone(), i)).collect();
        loop {
            let mut changed = false;
            for i in 0..self.fns.len() {
                let more: BTreeSet<_> = self.fns[i]
                    .calls
                    .iter()
                    .filter_map(|c| index.get(c))
                    .flat_map(|&j| self.fns[j].needs.iter().copied())
                    .collect();
                for need in more {
                    changed |= self.fns[i].needs.insert(need);
                }
            }
            if !changed {
                return;
            }
        }
    }

    pub fn finish(&mut self) -> String {
        self.spread_needs();
        let mut text =
            format!("// Translated from Rust by tools/rust-to-blood. Do not edit.\nnamespace {}\n\n", self.package);
        if !self.expanded.is_empty() {
            text.push_str("// Written out where they are called, as Blood has no type for a parameter or result:\n");
            for path in &self.expanded {
                text.push_str(&format!("// {path}\n"));
            }
            text.push('\n');
        }
        for constant in self.constants.values() {
            text.push_str(constant);
        }
        if let Some(def) = self.cause_text() {
            text.push('\n');
            text.push_str(&def);
        }
        if let Some(def) = self.any_text() {
            text.push('\n');
            text.push_str(&def);
        }
        for (name, def) in &self.type_text {
            text.push('\n');
            let own = format!("{name}.key_text");
            let hash =
                if self.hashed.contains(name) && !self.fns.iter().any(|f| f.name == own) { "Eq, Hash" } else { "Eq" };
            text.push_str(&def.replacen("Eq", hash, 1));
        }
        for f in &self.fns {
            let needs = needs(&f.needs);
            text.push_str(&format!("\n{}{}{needs} {}\n", f.head, f.result, f.body));
        }
        indent(&text)
    }

    /// Whether something runs in a child process, for which the package must be allowed to call C.
    pub fn runs_children(&self) -> bool {
        self.fns.iter().any(|f| f.needs.contains("std.test.TrapChild"))
    }

    pub fn main(&self, tests: &[(String, String)], benches: &[(String, String)]) -> String {
        let mut text =
            format!("// Runs one test or benchmark by name.\nnamespace {}\n\npub fn main() -> u8 {{\n", self.package);
        let child = if self.runs_children() { ", std.test.TrapChild" } else { "" };
        let libc = if self.uses("std.os.Libc") { ", std.os.Libc" } else { "" };
        let mode = if self.uses("rs.Mode") { ", rs.Mode" } else { "" };
        let place = if self.uses(crate::place::PLACE) { ", rs.Place" } else { "" };
        let libm = if self.uses(crate::libm::LIBM) { ", rs.Libm" } else { "" };
        let threads = if self.uses("std.sys.Threads") { ", std.sys.Threads.Live" } else { "" };
        let arena = if self.uses("std.mem.Arena") { ", std.mem.Arena" } else { "" };
        let tasks = if self.uses("std.tasks.Tasks") { ", std.tasks.PoolTasks" } else { "" };
        text.push_str(&format!(
            "provide {{ std.sys.Host{threads}{tasks}{child}{libc}{mode}{place}{libm}{arena} }} {{\nlet args = std.os.args()\nif args.len() == 0 {{ return 2 }}\nmatch args[0] {{\n",
        ));
        for (path, function) in tests.iter().chain(benches) {
            // A test that returns an error fails, as with a panic.
            let gives = self.fns.iter().any(|f| f.name == *function && f.result.contains("Result<"));
            let call =
                if gives { format!("if {function}() is .Err(_) {{ return 1 }}") } else { format!("{function}()") };
            text.push_str(&format!("{} => {call}\n", quote(path)));
        }
        text.push_str("_ => { return 2 }\n}\n}\n0\n}\n");
        indent(&text)
    }
}

pub fn needs(needs: &BTreeSet<&'static str>) -> String {
    if needs.is_empty() {
        String::new()
    } else {
        format!(" needs {{ {} }}", needs.iter().copied().collect::<Vec<_>>().join(", "))
    }
}

fn camel(path: &str) -> String {
    path.split('_').filter(|p| !p.is_empty()).map(|p| p[..1].to_uppercase() + &p[1..]).collect()
}

pub fn field_name(field: &ty::FieldDef) -> String {
    let name = field.name.to_string();
    if name.starts_with(|c: char| c.is_ascii_digit()) { format!("f{name}") } else { safe(&name) }
}

pub fn variant_name(variant: &ty::VariantDef) -> String {
    variant.name.to_string()
}

/// A Blood string literal.
pub fn quote(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '$' => out.push_str("$$"),
            '\0' => out.push_str("\\0"),
            c if (c as u32) < 32 || c as u32 == 127 => out.push_str(&format!("\\x{:02x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// A number without its type, where the place already gives one.
pub fn unsuffixed(text: &str) -> String {
    let digits = text.strip_prefix('-').unwrap_or(text);
    let end = digits.find(|c: char| !c.is_ascii_digit()).unwrap_or(digits.len());
    let suffix = &digits[end..];
    let int = matches!(suffix, "u8" | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64");
    if end > 0 && int { text[..text.len() - suffix.len()].to_owned() } else { text.to_owned() }
}

/// Indent by bracket depth. String literals never span lines.
fn indent(text: &str) -> String {
    let mut out = String::new();
    let mut depth = 0usize;
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() {
            out.push('\n');
            continue;
        }
        let (mut low, mut level) = (0isize, 0isize);
        let mut quoted = false;
        let mut chars = line.chars();
        let mut previous = ' ';
        while let Some(c) = chars.next() {
            match c {
                '\\' if quoted => {
                    chars.next();
                }
                '"' => quoted = !quoted,
                '/' if !quoted && previous == '/' => break,
                '{' | '(' | '[' if !quoted => level += 1,
                '}' | ')' | ']' if !quoted => {
                    level -= 1;
                    low = low.min(level);
                }
                _ => {}
            }
            previous = c;
        }
        let shown = depth.saturating_add_signed(low);
        out.push_str(&"    ".repeat(shown));
        out.push_str(line);
        out.push('\n');
        depth = depth.saturating_add_signed(level);
    }
    out
}

/// `&mut &[T]` or `&mut &str`: Blood lends no variable that is itself a view, to point it elsewhere.
fn moves_view(t: Ty<'_>) -> bool {
    let ty::Ref(_, of, ty::Mutability::Mut) = t.kind() else { return false };
    of.is_ref() && matches!(of.peel_refs().kind(), ty::Slice(_) | ty::Str)
}

/// Whether a body, or an arm at its end, gives a view of a list that is written there.
fn ends_in_list(thir: &rustc_middle::thir::Thir<'_>, e: rustc_middle::thir::ExprId) -> bool {
    use rustc_middle::thir::ExprKind;
    let of = crate::exprs::inner(thir, e);
    match &thir[of].kind {
        ExprKind::Array { fields } => thir[e].ty.is_ref() && !fields.is_empty(),
        ExprKind::Block { block } => thir[*block].expr.is_some_and(|e| ends_in_list(thir, e)),
        ExprKind::If { then, else_opt, .. } => {
            ends_in_list(thir, *then) || else_opt.is_some_and(|e| ends_in_list(thir, e))
        }
        ExprKind::Match { arms, .. } => arms.iter().any(|&arm| ends_in_list(thir, thir[arm].body)),
        _ => false,
    }
}
