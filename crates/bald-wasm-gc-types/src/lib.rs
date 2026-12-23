#![forbid(unsafe_code)]
use bald_wasm_definitions::definitions::Definitions;
use bald_wasm_inputs::inputs::ArchivePool;
use bald_wasm_options::Options;
use std::collections::{BTreeMap, BTreeSet};

pub struct LiveInputs<'ctx, 'a> {
    pub active: Vec<bool>,
    pub archive_pool: Option<ArchivePool>,
    pub definition_stubs: hashbrown::HashSet<(usize, usize)>,
    pub defs: Definitions<'a>,
    pub diagnostics: &'ctx bald_args_diagnostics::Diagnostics,
    pub libraries: Vec<bald_wasm_dso::dso::Library>,
    pub objects: Vec<bald_wasm_object::object::Object<'a>>,
    pub opts: &'ctx Options,
    pub roots: Vec<String>,
    pub storage: &'a bald_input_storage::LinkStorage,
    pub suppressed_exports: hashbrown::HashSet<String>,
    pub timer: &'ctx mut bald_timing::Timer,
    /// Where wasm-ld first meets each name IR refers to (see
    /// `bald_wasm_archive_resolve::archive_resolve::Resolved`).
    pub ir_references: &'ctx hashbrown::HashMap<String, usize>,
    /// Each stub library's file, symbols and their dependencies, as listed.
    pub stub_requirements: &'ctx [(String, String, Vec<String>)],
}

/// Selected inputs and bindings carried through garbage collection.
pub struct SelectionState<'a, O = Vec<bald_wasm_object::object::Object<'a>>, A = Vec<bool>> {
    pub linker_names: BTreeSet<String>,
    pub active: A,
    pub address_limit: u64,
    pub archive_pool: Option<ArchivePool>,
    pub defs: Definitions<'a>,
    pub dtors: Option<(usize, usize)>,
    pub exports: BTreeMap<String, (usize, usize)>,
    pub libraries: Vec<bald_wasm_dso::dso::Library>,
    pub memory64: bool,
    pub objects: O,
    pub pointer_type: u8,
    pub resolution_cache: bald_wasm_values::values::ResolutionCache,
    pub runtime_exports: BTreeSet<bald_wasm_options::RuntimeExport>,
    pub section_bounds: hashbrown::HashMap<String, &'a str>,
    pub signature_stubs: hashbrown::HashSet<(usize, usize)>,
    /// Names whose first-seen signature variant lost: as in wasm-ld, whose
    /// symbol table then holds the stub, nothing exports or imports them.
    pub suppressed_exports: hashbrown::HashSet<String>,
    pub heap_referenced: bool,
    pub synthetic_object: usize,
    pub table64: bool,
    pub want_ctors: bool,
}

pub type NumberedSelection<'a> = SelectionState<'a, bald_wasm_object::numbering::Numbered<'a>, ()>;

impl<'a> SelectionState<'a> {
    pub fn number(self, types: &mut bald_wasm_types::types::Types) -> anyhow::Result<NumberedSelection<'a>> {
        let objects = bald_wasm_object::numbering::Numbered::intern(self.objects, self.active, types)?;
        Ok(SelectionState {
            linker_names: self.linker_names,
            active: (),
            address_limit: self.address_limit,
            archive_pool: self.archive_pool,
            defs: self.defs,
            dtors: self.dtors,
            exports: self.exports,
            libraries: self.libraries,
            memory64: self.memory64,
            objects,
            pointer_type: self.pointer_type,
            resolution_cache: self.resolution_cache,
            runtime_exports: self.runtime_exports,
            section_bounds: self.section_bounds,
            signature_stubs: self.signature_stubs,
            suppressed_exports: self.suppressed_exports,
            heap_referenced: self.heap_referenced,
            synthetic_object: self.synthetic_object,
            table64: self.table64,
            want_ctors: self.want_ctors,
        })
    }
}

/// A selection after reachability and type collection.
pub struct Live<'a> {
    pub selection: NumberedSelection<'a>,
    pub constructors: Vec<(u32, (usize, usize))>,
    pub live_code: bald_wasm_values::reachable::Reachable,
    pub live_data: bald_wasm_values::reachable::Reachable,
    pub live_globals: BTreeSet<(usize, usize)>,
    pub live_symbols: bald_wasm_values::reachable::Reachable,
    pub live_tags: BTreeSet<(usize, usize)>,
    pub tls_type: u32,
    /// With cooperative threading, the type of `__wasm_get_tls_base`;
    /// `__wasm_set_tls_base` has `tls_type`.
    pub get_tls_base_type: Option<u32>,
    pub types: bald_wasm_types::types::TypeGroups,
    pub void_type: u32,
}

/// Selected inputs and the work queue to mark live.
pub struct Prepared<'ctx, 'a> {
    pub selection: SelectionState<'a>,
    pub queue: Vec<(usize, usize)>,
    pub opts: &'ctx bald_wasm_options::Options,
    pub diagnostics: &'ctx bald_args_diagnostics::Diagnostics,
    pub timer: &'ctx mut bald_timing::Timer,
}
