#![forbid(unsafe_code)]
use bald_ragged_table::RaggedTable;
use bald_wasm_definitions::definitions::Definitions;
use bald_wasm_inputs::inputs::ArchivePool;
use bald_wasm_object::object::{Import, Object};
use bald_wasm_options::Options;
use std::collections::{BTreeMap, BTreeSet};

/// Immutable liveness after all archive, wrapper and synthetic objects were appended.
pub struct Activity(Vec<bool>);
impl Activity {
    pub fn for_objects(objects: &[Object<'_>], mask: Vec<bool>) -> Option<Self> {
        (objects.len() == mask.len()).then_some(Self(mask))
    }
    pub fn into_mask(self) -> Vec<bool> {
        self.0
    }
}
impl std::ops::Deref for Activity {
    type Target = [bool];
    fn deref(&self) -> &[bool] {
        &self.0
    }
}

/// Resolved input data carried through memory placement and symbol assignment.
pub struct ResolvedInputs<'a> {
    pub active: Activity,
    pub address_limit: u64,
    pub archive_pool: Option<ArchivePool>,
    pub defs: Definitions<'a>,
    pub global_imports: Vec<Import<'a>>,
    pub imports: Vec<(Import<'a>, u32)>,
    pub live_tags: BTreeSet<(usize, usize)>,
    pub resolution_cache: bald_wasm_values::values::ResolutionCache,
    pub symbols: Vec<(usize, usize)>,
    pub synthetic_globals: Vec<(bald_wasm_options::SyntheticGlobal, bool)>,
    pub synthetic_object: usize,
    pub tag_imports: Vec<(Import<'a>, u32)>,
    pub values: bald_wasm_values::values::SymbolValues,
    pub weak_functions: Vec<bald_wasm_object::object::Stub>,
}

pub struct MemoryInputs<'ctx, 'a> {
    pub resolved: ResolvedInputs<'a>,
    pub heap_referenced: bool,
    /// Whether the module has `__wasm_init_tls`.
    pub init_tls: bool,
    pub live_code: bald_wasm_values::reachable::Reachable,
    pub live_data: bald_wasm_values::reachable::Reachable,
    pub live_globals: BTreeSet<(usize, usize)>,
    pub memory64: bool,
    pub objects: &'ctx Vec<Object<'a>>,
    pub opts: &'ctx Options,
    pub section_bounds: hashbrown::HashMap<String, &'a str>,
}

/// State carried from memory placement through value assignment into image layout.
pub struct MemoryState<'ctx, 'a> {
    pub resolved: ResolvedInputs<'a>,
    pub commons: BTreeMap<(usize, usize), (u64, u64)>,
    pub data: Vec<(usize, usize)>,
    pub data_addrs: RaggedTable<Option<u64>>,
    pub data_end: u64,
    pub element_ids: hashbrown::HashMap<(usize, usize), u32>,
    pub function_ids: RaggedTable<Option<u32>>,
    pub functions: Vec<(usize, usize)>,
    pub init_flag: Option<u64>,
    pub memory_type: bald_wasm_memory_policy::MemoryType,
    pub live_globals: Vec<(usize, usize)>,
    pub passive_data: Vec<(usize, usize)>,
    pub passive_elements: Vec<(usize, usize, &'ctx bald_wasm_const_expr::Element)>,
    pub passive_ids: hashbrown::HashMap<(usize, usize), u32>,
    pub retained_dwarf: Vec<bool>,
    pub stack_top: u64,
    pub strings: bald_wasm_strings::strings::Strings,
    pub tls: TlsLayout,
}

/// Memory state after assigning synthetic function and symbol values.
pub struct Memory<'ctx, 'a> {
    pub memory: MemoryState<'ctx, 'a>,
    pub provisional: ProvisionalFunctions,
}

/// These indices are valid only before synthetic functions move to the prefix.
pub struct ProvisionalFunctions {
    pub ctors_id: u32,
    pub tls_id: Option<u32>,
    pub weak_start: u32,
}

/// The finalized function index space shared by the type, code and output sections.
/// Synthetic function indices are present only for functions actually emitted.
pub struct FinalFunctions {
    pub ctors_id: Option<u32>,
    pub tls_id: Option<u32>,
    /// Leading entries in the input function list placed before the weak stubs.
    pub signature_prefix: usize,
    pub weak_start: u32,
    pub data_relocs_id: Option<u32>,
    pub initializer: Option<Initializer>,
    pub global_relocs_id: Option<u32>,
    pub start_id: Option<u32>,
    /// Defined functions, including linker-generated bodies but excluding imports.
    pub function_count: u32,
}

impl FinalFunctions {
    pub fn init_memory_id(&self) -> Option<u32> {
        self.initializer.map(|init| init.id)
    }

    /// The void functions after the stubs, including the combined start function.
    pub fn runtime_void_count(&self) -> u32 {
        u32::from(self.data_relocs_id.is_some())
            + u32::from(self.initializer.is_some())
            + u32::from(self.global_relocs_id.is_some())
            + u32::from(self.start_id.is_some())
    }
}

/// Placed memory and the inputs needed to assign its symbol values.
pub struct LaidOut<'ctx, 'a> {
    pub memory: MemoryState<'ctx, 'a>,
    pub init_tls: bool,
    pub opts: &'ctx bald_wasm_options::Options,
    pub objects: &'ctx Vec<bald_wasm_object::object::Object<'a>>,
    pub section_bounds: hashbrown::HashMap<String, &'a str>,
    pub data_start: u64,
    pub stack_bottom: u64,
    pub heap_base: u64,
}

/// The fallback base still defines __tls_base when there is no TLS.
#[derive(Clone, Copy)]
pub enum TlsLayout {
    Absent { data_start: u64 },
    Block { base: u64, size: u64, alignment_power: u32 },
}
impl TlsLayout {
    pub fn present(self) -> bool {
        matches!(self, Self::Block { .. })
    }
    pub fn bounds(self) -> (u64, u64) {
        match self {
            Self::Absent { data_start } => (data_start, 0),
            Self::Block { base, size, .. } => (base, size),
        }
    }
    pub fn alignment(self) -> Option<u32> {
        match self {
            Self::Absent { .. } => None,
            Self::Block { alignment_power, .. } => Some(alignment_power),
        }
    }
}

/// A shared initializer owns its flag address, including address zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Initialization {
    Shared { flag: u64 },
    Cooperative { clear_bss: bool },
    ImportedBss,
}

#[derive(Clone, Copy)]
pub struct Initializer {
    pub id: u32,
    pub action: Initialization,
}

pub fn reserve_ctors(opts: &Options) -> bool {
    !opts.module.gc.enabled() && !opts.relocatable()
}

#[test]
fn post_resolution_activity_includes_generated_objects() {
    let objects = [Object::default(), Object::default(), Object::default()];
    assert!(Activity::for_objects(&objects, vec![true; 2]).is_none());
    assert!(Activity::for_objects(&objects, vec![true; 4]).is_none());
    let mask = Activity::for_objects(&objects, vec![true, false, true]).unwrap();
    assert!(mask[2]);
    assert_eq!(mask.into_mask(), [true, false, true]);
}
