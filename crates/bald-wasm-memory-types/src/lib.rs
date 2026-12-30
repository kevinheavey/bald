#![forbid(unsafe_code)]
use bald_ragged_table::RaggedTable;
use bald_wasm_binary::Ref;
use bald_wasm_definitions::definitions::Definitions;
use bald_wasm_inputs::inputs::ArchivePool;
use bald_wasm_object::object::{Import, Object};
use bald_wasm_options::{LinkerSymbol, Options};
use bald_wasm_values::values::SymbolValues;
use std::collections::{BTreeMap, BTreeSet};

/// Resolved input data carried through memory placement and symbol assignment.
pub struct ResolvedInputs<'a> {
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
    /// Missing functions that share another's stub, with its position.
    pub stub_aliases: Vec<(&'a str, u32)>,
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
    pub inputs: bald_wasm_object::numbering::Activity<'ctx, 'a>,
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
    pub native: NativeFunctions,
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

impl ProvisionalFunctions {
    /// Give symbols the numbers that their functions have in `new`. Imports stay, and `stubs` functions stand for missing ones.
    pub fn move_symbols(
        &self,
        new: &FinalFunctions,
        stubs: u32,
        objects: &[Object<'_>],
        symbols: &[Ref],
        ids: &RaggedTable<Option<u32>>,
        values: &mut SymbolValues,
    ) {
        for &r in symbols {
            let o = &objects[r.0];
            let s = &o.symbols[r.1];
            if s.kind != 0 {
                continue;
            }
            let Some(&old) = values.get(&r) else {
                continue;
            };
            let number = if s.undefined() {
                self.moved(new, stubs, s.name, old)
            } else {
                ids[r.0][s.index as usize - o.imports.len()].map(u64::from)
            };
            if let Some(number) = number {
                values.insert(r, number);
            }
        }
    }

    /// Where a function of the linker's own went that symbol `name` has under number `old`. None if it didn't move.
    fn moved(&self, new: &FinalFunctions, stubs: u32, name: &str, old: u64) -> Option<u64> {
        let stub = u64::from(self.weak_start);
        if old == u64::from(self.ctors_id) && name == "__wasm_call_ctors" {
            new.ctors_id.map(u64::from)
        } else if self.tls_id.is_some_and(|id| old == u64::from(id)) && name == "__wasm_init_tls" {
            new.tls_id.map(u64::from)
        } else if stub <= old && old < stub + u64::from(stubs) {
            Some(old - stub + u64::from(new.weak_start))
        } else {
            None
        }
    }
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

/// What precedes the input's functions in the function index space.
pub struct FunctionPrefix {
    pub imported: u32,
    pub ctors: bool,
    pub tls: bool,
    /// See [`FinalFunctions::signature_prefix`].
    pub signature_stubs: usize,
    pub weak_stubs: u32,
    pub data_relocs: bool,
    pub action: Option<Initialization>,
    pub global_relocs: bool,
}

impl FinalFunctions {
    /// Number all functions but the wrappers of commands, and say whether that moved any. So far, the input's functions
    /// follow the imports, and the constructors if those are `reserved`.
    pub fn number(prefix: FunctionPrefix, reserved: bool, native: &mut NativeFunctions) -> (Self, bool) {
        let FunctionPrefix { imported, ctors, tls, signature_stubs, weak_stubs, data_relocs, action, global_relocs } =
            prefix;
        let tls_id = imported + u32::from(ctors);
        let signature_start = tls_id + u32::from(tls);
        let weak_start = signature_start + signature_stubs as u32;
        // LLD creates the data relocator before memory initialization; the global
        // relocator and combined start function follow both.
        let data_relocs_id = weak_start + weak_stubs;
        let init_memory_id = data_relocs_id + u32::from(data_relocs);
        let global_relocs_id = init_memory_id + u32::from(action.is_some());
        let start_id = global_relocs_id + u32::from(global_relocs);
        // __wasm_start calls both __wasm_apply_global_relocs and __wasm_init_memory.
        let start = global_relocs && action.is_some();
        let rest = start_id + u32::from(start);
        let moved = signature_stubs != 0 || rest != imported + u32::from(reserved);
        if moved {
            native.renumber(|index| {
                if index < signature_stubs {
                    signature_start + index as u32
                } else {
                    rest + (index - signature_stubs) as u32
                }
            });
        }
        let functions = Self {
            ctors_id: ctors.then_some(imported),
            tls_id: tls.then_some(tls_id),
            signature_prefix: signature_stubs,
            weak_start,
            data_relocs_id: data_relocs.then_some(data_relocs_id),
            initializer: action.map(|action| Initializer { id: init_memory_id, action }),
            global_relocs_id: global_relocs.then_some(global_relocs_id),
            start_id: start.then_some(start_id),
            function_count: rest - imported + (native.chunks().len() - signature_stubs) as u32,
        };
        (functions, moved)
    }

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

/// The edges of memory, which the linker's own names stand for.
pub struct Edges {
    /// Where the data starts.
    pub data_start: u64,
    pub data_end: u64,
    pub stack_bottom: u64,
    pub stack_top: u64,
    pub heap_base: u64,
    /// Where the initial memory ends.
    pub heap_end: u64,
    pub first_page_end: u64,
    /// The last address. One past it is 0.
    pub address_limit: u64,
}
impl Edges {
    /// The address that a name stands for. That of read-only data depends on the data.
    pub fn of(&self, name: LinkerSymbol) -> Option<u64> {
        match name {
            LinkerSymbol::HeapBase => Some(self.heap_base & self.address_limit),
            LinkerSymbol::HeapEnd => Some(self.heap_end & self.address_limit),
            LinkerSymbol::DataEnd => Some(self.data_end & self.address_limit),
            LinkerSymbol::GlobalBase | LinkerSymbol::DsoHandle => Some(self.data_start),
            LinkerSymbol::StackLow => Some(self.stack_bottom),
            LinkerSymbol::StackHigh => Some(self.stack_top),
            LinkerSymbol::FirstPageEnd => Some(self.first_page_end),
            LinkerSymbol::RodataStart | LinkerSymbol::RodataEnd => None,
        }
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

/// Dense live order and sparse reverse lookup share a single owner. Reordering
/// may move a chunk but cannot insert a dead one or clear its index.
pub struct NativeFunctions {
    chunks: Vec<(usize, usize)>,
    ids: RaggedTable<Option<u32>>,
}
impl NativeFunctions {
    pub fn new(chunks: Vec<(usize, usize)>, lengths: impl IntoIterator<Item = usize>, start: u32) -> Self {
        let mut native = Self { chunks, ids: RaggedTable::filled(lengths, None) };
        native.renumber(|index| start + index as u32);
        native
    }

    pub fn chunks(&self) -> &[(usize, usize)] {
        &self.chunks
    }

    pub fn ids(&self) -> &RaggedTable<Option<u32>> {
        &self.ids
    }

    /// Move the functions that are `first` to the front, and count them.
    pub fn prioritize(&mut self, first: impl Fn(&(usize, usize)) -> bool) -> usize {
        self.chunks.sort_by_key(|r| !first(r));
        self.chunks.partition_point(first)
    }

    pub fn renumber(&mut self, index_of: impl Fn(usize) -> u32) {
        for (index, &(oi, ci)) in self.chunks.iter().enumerate() {
            self.ids[oi][ci] = Some(index_of(index));
        }
    }
}

#[test]
fn synthetic_prefix_renumbers_only_live_functions() {
    let mut native = NativeFunctions::new(vec![(0, 0), (0, 2), (1, 1)], [3, 2], 4);
    assert_eq!(native.ids()[0], [Some(4), None, Some(5)]);
    let prefix = native.prioritize(|&(oi, _)| oi == 1);
    native.renumber(|i| if i < prefix { 5 } else { 9 + i as u32 });
    assert_eq!(native.chunks(), &[(1, 1), (0, 0), (0, 2)]);
    assert_eq!(native.ids()[0], [Some(10), None, Some(11)]);
    assert_eq!(native.ids()[1], [None, Some(5)]);
}
