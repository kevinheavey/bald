#![forbid(unsafe_code)]
pub mod gc;
pub mod saved;
pub mod thin_outputs;
pub mod trace;
use bald_wasm_binary::build_id;
use bald_wasm_output_kind::{OutputKind, Threading};
use bald_wasm_unresolved::{Action, Policy};
use std::borrow::Cow;
use std::collections::{BTreeSet, HashSet};
use std::path::PathBuf;

pub fn names_stdout(path: &std::path::Path) -> bool {
    bald_special_output::names_stdout(path)
}
#[derive(Clone, Debug)]
pub struct ModuleOptions {
    pub output: PathBuf,
    pub kind: OutputKind,
    pub entry: Option<Cow<'static, str>>,
    pub optimize: u8,
    pub gc: gc::GarbageCollection,
    pub merge_data_segments: bool,
    pub table_base: u64,
    pub stack_size: u64,
    pub stack_first: bool,
    pub global_base: Option<u64>,
}
impl Default for ModuleOptions {
    fn default() -> Self {
        Self {
            output: "a.out.wasm".into(),
            kind: OutputKind::Executable,
            entry: OutputKind::Executable.default_entry().map(Cow::Borrowed),
            optimize: 1,
            gc: gc::GarbageCollection::Collect { report: false },
            merge_data_segments: true,
            table_base: 1,
            stack_size: 65536,
            // As in current wasm-ld, the stack sits below static data.
            stack_first: true,
            global_base: None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Diagnostics {
    pub error_limit: usize,
    pub demangle: bool,
    pub check_features: bool,
    pub check_shared_signatures: bool,
    pub fatal_warnings: bool,
    pub no_warnings: bool,
}
impl Default for Diagnostics {
    fn default() -> Self {
        Self {
            error_limit: 20,
            demangle: true,
            check_features: true,
            check_shared_signatures: true,
            fatal_warnings: false,
            no_warnings: false,
        }
    }
}

/// Only a report write may hold a strong reference alongside the link.
/// Cloning options never keeps a finished transaction open.
#[derive(Clone, Debug)]
pub struct ReportWriter(std::sync::Weak<bald_output_io::OutputTransaction>);
#[derive(Default)]
pub struct ReportBatch(std::sync::Arc<bald_output_io::OutputTransaction>);

impl ReportBatch {
    pub fn writer(&self) -> ReportWriter {
        ReportWriter(std::sync::Arc::downgrade(&self.0))
    }

    pub fn finish(self) -> anyhow::Result<bald_output_io::OutputTransaction> {
        std::sync::Arc::try_unwrap(self.0).map_err(|_| anyhow::anyhow!("report write still active"))
    }
}

#[derive(Clone, Debug, Default)]
pub struct Options {
    pub module: ModuleOptions,
    pub diagnostics: Diagnostics,
    pub input_trace: Option<std::sync::Arc<trace::Trace>>,
    /// Link-owned dependency-keyed relocation results for structural relinks.
    pub replan: Option<std::sync::Arc<bald_relink_reuse::Session>>,
    pub reproduce: Option<PathBuf>,
    pub dependency_file: Option<PathBuf>,
    pub report_writer: Option<ReportWriter>,
    pub thin_outputs: Option<std::sync::Arc<thin_outputs::ThinOutputs>>,
    pub command_line: Vec<String>,
    pub aux_files: Vec<PathBuf>,
    /// FNV-1a over the contents the parser read from `aux_files`, folded
    /// into the relink key: the cache records those files' identities
    /// later, so an edit in between must not pass as what this link read.
    pub aux_hash: u64,
    /// Candidates a `-l` search tried before the one it found: creating one
    /// would change the link.
    pub library_misses: Vec<PathBuf>,
    pub verbose: bool,
    pub trace: bool,
    pub time: bool,
    /// `--stats`: say how a relink reused the previous output, or why not.
    pub stats: bool,
    /// `--cache=0|PATH`, which `bald_env::cache` prefers to `BALD_CACHE`.
    pub cache: Option<String>,
    /// Wait for incremental cache recording before returning.
    pub no_fork: bool,
    /// Positions of process-control flags, which do not affect link outputs.
    pub relink_ignored_args: Vec<usize>,
    /// Record where each object's chunks went, for a later patch. Set by
    /// the link, not by an option.
    pub record_patch: bool,
    /// `--incremental`: pad function bodies so a later patch can grow them.
    pub incremental: bool,
    pub time_trace: bald_args_common::side_output::SideOutput,
    pub map: Option<PathBuf>,
    pub print_map: bool,
    pub trace_symbols: HashSet<String>,
    pub why_extract: Option<PathBuf>,
    pub build_id: Option<build_id::BuildId>,
    pub emit_relocs: bool,
    pub symbolic: bool,
    pub wrap: bald_wasm_names::wrapping::WrapNames,
    pub features: Option<BTreeSet<String>>,
    pub extra_features: BTreeSet<String>,
    pub allow_multiple_definition: bool,
    pub no_inhibit_exec: bool,
    pub keep_sections: HashSet<String>,
    pub soname: Option<String>,
    pub runtime_paths: Vec<String>,
    pub lto_library: Option<PathBuf>,
    pub lto_backend: Option<PathBuf>,
    pub lto_adapter: bald_llvm_lto_adapter::adapter::Options,
    /// Private LLVM stage paths, published with the image after a successful link.
    pub saved_lto: Option<std::sync::Arc<saved::Saved>>,
    pub lto_optimization: Option<u8>,
    pub lto_threads: bald_lld_lto_options::wasm::Jobs,
    pub lto_object: Option<PathBuf>,
    pub lto_cache: Option<PathBuf>,
    pub llvm_args: Vec<String>,
    pub memory64: Option<bool>,
    pub threading: Threading,
    pub memory: bald_wasm_memory_policy::MemoryConfig,
    pub sections: bald_wasm_output_kind::link::Sections,
    pub inputs: Vec<(PathBuf, bool)>,
    /// The argument tokens (address, length) the parser took as direct path
    /// inputs, for the relink key that lets those paths change.
    pub direct_inputs: Vec<(usize, usize)>,
    pub lazy_inputs: HashSet<usize>,
    /// Inputs named in a static link mode (`-Bstatic`, or a non-PIC link).
    pub static_inputs: HashSet<usize>,
    pub exports: Vec<String>,
    pub undefined: Vec<String>,
    pub export_dynamic: bool,
    pub export_all: bool,
    pub export_if_defined: Vec<String>,
    pub memory_interface: bald_wasm_output_kind::memory::Interface<Box<str>>,
    pub table: bald_wasm_output_kind::table::Policy,
    pub unresolved: Policy,
    pub allowed_undefined: HashSet<String>,
    pub threads: Option<usize>,
}
impl Options {
    #[inline]
    pub fn with_resolved_wraps(&self, wraps: &bald_wasm_names::wrapping::ResolvedWraps) -> Cow<'_, Self> {
        if self.wrap.names() == wraps.names() {
            return Cow::Borrowed(self);
        }
        let mut effective = self.clone();
        effective.wrap.replace_with_resolved(wraps);
        Cow::Owned(effective)
    }

    /// Width passed to LLVM, with zero selecting the backend default strategy.
    pub fn lto_workers(&self, pool_width: usize) -> usize {
        self.lto_threads
            .workers(self.threads.unwrap_or(pool_width), || std::thread::available_parallelism().map_or(1, usize::from))
    }

    /// Resolve a requested trace lazily; default names retain the output's extension.
    pub fn time_trace_file(&self) -> Option<Cow<'_, std::path::Path>> {
        self.time_trace.trace_path(&self.module.output)
    }

    pub fn write_report(&self, par: &bald_par::Par, path: &std::path::Path, bytes: &[u8]) -> anyhow::Result<()> {
        if let Some(writer) = &self.report_writer {
            let transaction = writer.0.upgrade().ok_or_else(|| anyhow::anyhow!("WebAssembly reports are closed"))?;
            return bald_output_io::write_artifact(par, path, bytes, &transaction);
        }
        let transaction = bald_output_io::OutputTransaction::default();
        bald_output_io::write_artifact(par, path, bytes, &transaction)?;
        remove_superseded(transaction.commit(par)?);
        Ok(())
    }

    pub fn trace_line(&self, line: String) {
        if let Some(trace) = &self.input_trace {
            trace.push(line);
        } else {
            trace::print_line(&line);
        }
    }
    pub fn trace_weak_definition(&self, name: &str, weak: bool) {
        if weak && self.trace_symbols.contains(name) {
            self.trace_line(format!("<internal>: definition of undefined_weak:{name}"));
        }
    }
    pub fn keep_custom(&self, name: &str) -> bool {
        !matches!(name, ".llvmbc" | ".llvmcmd") && !(self.sections.strips_debug() && name.starts_with(".debug_"))
    }
    pub fn keep_metadata(&self, name: &str) -> bool {
        !self.sections.strips_all() || self.keep_sections.contains(name)
    }
    /// Whether the image keeps room in the file for a re-placing patch
    /// (`bald_wasm_room`): an `--incremental` executable with no map.
    pub fn reserves_room(&self) -> bool {
        self.incremental && !self.relocatable() && !self.emit_relocs && !self.pic() && self.map.is_none()
    }

    /// Whether it keeps room in memory too, after its data: only where the
    /// stack comes first (it would follow the data otherwise) and the
    /// memory's size is not given.
    pub fn reserves_memory_room(&self) -> bool {
        self.reserves_room()
            && self.module.stack_first
            && self.memory.initial.is_none()
            && !matches!(self.memory.maximum, bald_wasm_memory_policy::Maximum::Bytes(_))
    }

    /// Where an image's room for new data stops: below the largest memory the
    /// command line may ask for (4 GiB, or 16 GiB for wasm64), less the
    /// initial heap after it, so that the room never fails a link.
    pub fn room_limit(&self, memory64: bool) -> u64 {
        let bytes: u64 = if memory64 { 1 << 34 } else { 1 << 32 };
        (bytes - 1).saturating_sub(self.memory.heap)
    }

    pub fn memory_type(&self, heap_base: u64, memory64: bool) -> anyhow::Result<bald_wasm_memory_policy::MemoryType> {
        self.memory.limits(heap_base, memory64, self.shared_memory(), self.pic()).map_err(|errors| {
            let messages = errors.diagnostics().into_iter().map(|error| error.to_string());
            anyhow::anyhow!(
                bald_wasm_output_kind::limit_errors(messages, self.diagnostics.error_limit)
                    .collect::<Vec<_>>()
                    .join("\n")
            )
        })
    }

    /// The arguments of `argv` that named direct inputs, in order.
    pub fn direct_input_args<'a>(&self, argv: &[&'a str]) -> Vec<&'a str> {
        let direct: std::collections::HashSet<_> = self.direct_inputs.iter().copied().collect();
        argv.iter().copied().filter(|arg| direct.contains(&(arg.as_ptr() as usize, arg.len()))).collect()
    }

    pub fn relink_args<'a>(&self, argv: &'a [&'a str]) -> Cow<'a, [&'a str]> {
        if self.relink_ignored_args.is_empty() {
            return Cow::Borrowed(argv);
        }
        let mut ignored = self.relink_ignored_args.iter().copied().peekable();
        Cow::Owned(
            argv.iter()
                .copied()
                .enumerate()
                .filter_map(|(index, arg)| if ignored.next_if_eq(&index).is_some() { None } else { Some(arg) })
                .collect(),
        )
    }

    pub fn relocatable(&self) -> bool {
        self.module.kind.relocatable()
    }
    /// `--shared`, alone or with `-r`.
    pub fn shared(&self) -> bool {
        self.module.kind.shared()
    }
    pub fn pie(&self) -> bool {
        self.module.kind == OutputKind::Pie
    }
    pub fn pic(&self) -> bool {
        self.module.kind.pic()
    }
    pub fn shared_memory(&self) -> bool {
        self.threading == Threading::SharedMemory
    }
    /// `--cooperative-threading`: TLS as with shared memory, through
    /// `__wasm_get_tls_base`/`__wasm_set_tls_base` and in unshared memory.
    pub fn cooperative_threading(&self) -> bool {
        self.threading == Threading::Cooperative
    }
    /// `--unresolved-symbols=report-all`, the default.
    pub fn reports_unresolved(&self) -> bool {
        matches!(self.unresolved.action, Action::Warn | Action::Error)
    }
    pub fn warns_unresolved(&self) -> bool {
        self.unresolved.action == Action::Warn
    }
    pub fn errors_unresolved(&self) -> bool {
        self.unresolved.action == Action::Error
    }
    /// `--unresolved-symbols=ignore-all`, or `--allow-undefined`.
    pub fn ignore_undefined(&self) -> bool {
        self.unresolved.action == Action::Ignore
    }
    /// `--unresolved-symbols=import-dynamic`.
    pub fn import_dynamic(&self) -> bool {
        self.unresolved.action == Action::ImportDynamic
    }
    /// wasm-ld looks up the command destructor dispatcher only when input
    /// code, -u and explicit exports leave constructor dispatch to the linker.
    pub fn command_dtors(&self, ctors_used: bool) -> bool {
        let mut named = self.exports.iter().chain(&self.export_if_defined).chain(&self.undefined);
        !self.relocatable()
            && !self.shared()
            && !ctors_used
            && self.module.entry.as_deref() != Some("__wasm_call_ctors")
            && !named.any(|name| name == "__wasm_call_ctors")
    }
    /// As in wasm-ld, shared memory and cooperative threading give each
    /// thread its own TLS block, which `__wasm_init_tls` initializes.
    pub fn multithreaded(&self) -> bool {
        match self.threading {
            Threading::Single => false,
            Threading::SharedMemory | Threading::Cooperative => true,
        }
    }
    /// The linker's stack pointer: with cooperative threading, the
    /// immutable value each thread's stack pointer starts from.
    pub fn stack_pointer(&self) -> SyntheticGlobal {
        if self.cooperative_threading() { SyntheticGlobal::InitStackPointer } else { SyntheticGlobal::StackPointer }
    }
    pub fn stack_pointer_name(&self) -> &'static str {
        self.stack_pointer().name()
    }
    /// The linker's TLS base global: with cooperative threading, the main
    /// thread's TLS block, which code reaches through `__wasm_get_tls_base`.
    pub fn tls_base(&self) -> SyntheticGlobal {
        if self.cooperative_threading() { SyntheticGlobal::InitTlsBase } else { SyntheticGlobal::TlsBase }
    }
    pub fn tls_base_name(&self) -> &'static str {
        self.tls_base().name()
    }
    /// Whether `__wasm_apply_global_relocs` sets `__tls_base`. PIC TLS
    /// without shared memory is in the module's own data, at
    /// `__memory_base` plus the TLS block's offset, so bald-wasm-imports
    /// makes that synthetic global mutable.
    pub fn startup_tls_base(&self, synthetic_globals: &[(SyntheticGlobal, bool)]) -> bool {
        self.pic()
            && !self.shared_memory()
            && (synthetic_globals.iter()).any(|&(global, mutable)| mutable && global == SyntheticGlobal::TlsBase)
    }
    /// Whether the module can have `__wasm_apply_data_relocs`: PIC output and
    /// dynamic imports. As in current wasm-ld, image layout drops it when it
    /// would apply no relocation.
    pub fn apply_data_relocs(&self) -> bool {
        self.pic() || self.import_dynamic()
    }
}

/// Runtime exports follow lexical name order, including the two non-global cases.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RuntimeExport {
    Global(SyntheticGlobal),
    InitTls,
    IndirectTable,
}

impl RuntimeExport {
    pub fn name(self) -> &'static str {
        match self {
            Self::Global(global) => global.name(),
            Self::InitTls => "__wasm_init_tls",
            Self::IndirectTable => "__indirect_function_table",
        }
    }
}
impl std::borrow::Borrow<str> for RuntimeExport {
    fn borrow(&self) -> &str {
        self.name()
    }
}
impl Ord for RuntimeExport {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.name().cmp(other.name())
    }
}
impl PartialOrd for RuntimeExport {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// A global the linker defines itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SyntheticGlobal {
    StackPointer,
    /// Cooperative threading's immutable initial stack pointer.
    InitStackPointer,
    TlsBase,
    /// Cooperative threading's main-thread TLS block.
    InitTlsBase,
    TlsSize,
    TlsAlign,
    MemoryBase,
    TableBase,
}

impl SyntheticGlobal {
    pub const fn name(self) -> &'static str {
        match self {
            Self::StackPointer => "__stack_pointer",
            Self::InitStackPointer => "__init_stack_pointer",
            Self::TlsBase => "__tls_base",
            Self::InitTlsBase => "__init_tls_base",
            Self::TlsSize => "__tls_size",
            Self::TlsAlign => "__tls_align",
            Self::MemoryBase => "__memory_base",
            Self::TableBase => "__table_base",
        }
    }
    /// The synthetic global a symbol name refers to, if any.
    pub fn of(name: &str) -> Option<Self> {
        Some(match name {
            "__stack_pointer" => Self::StackPointer,
            "__init_stack_pointer" => Self::InitStackPointer,
            "__tls_base" => Self::TlsBase,
            "__init_tls_base" => Self::InitTlsBase,
            "__tls_size" => Self::TlsSize,
            "__tls_align" => Self::TlsAlign,
            "__memory_base" => Self::MemoryBase,
            "__table_base" => Self::TableBase,
            _ => return None,
        })
    }
}

/// The ABI definitions a relocatable output's symbol table lists before
/// every input's, in this order; an output's `abi_exports` sets bit `n` for
/// the `n`th when an explicit export or the entry requests it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AbiSymbol {
    CallCtors,
    StackPointer,
    TlsBase,
    TlsSize,
    TlsAlign,
    InitTls,
}

impl AbiSymbol {
    pub const ALL: [Self; 6] =
        [Self::CallCtors, Self::StackPointer, Self::TlsBase, Self::TlsSize, Self::TlsAlign, Self::InitTls];

    pub const fn bit(self) -> u8 {
        1 << self as u8
    }
    pub fn name(self, opts: &Options) -> &'static str {
        match self {
            Self::CallCtors => "__wasm_call_ctors",
            Self::StackPointer => opts.stack_pointer_name(),
            Self::TlsBase => opts.tls_base_name(),
            Self::TlsSize => SyntheticGlobal::TlsSize.name(),
            Self::TlsAlign => SyntheticGlobal::TlsAlign.name(),
            Self::InitTls => "__wasm_init_tls",
        }
    }
    /// Whether the output has this definition at all.
    pub fn present(self, opts: &Options) -> bool {
        match self {
            Self::CallCtors => true,
            Self::StackPointer => !opts.pic(),
            Self::TlsBase | Self::TlsSize | Self::TlsAlign | Self::InitTls => opts.multithreaded(),
        }
    }
    /// The definition an exported `name` is, if it is one.
    pub fn of(name: &str, opts: &Options) -> Option<Self> {
        Self::ALL.into_iter().find(|abi| abi.name(opts) == name)
    }
}

/// The shared-memory TLS synthetics garbage collection drops, which
/// `--print-gc-sections` reports as wasm-ld names them.
#[derive(Clone, Debug, Default)]
pub struct CollectedTls {
    /// `__wasm_init_tls`.
    pub init_tls: bool,
    pub globals: Vec<SyntheticGlobal>,
}

/// A function the linker writes itself, which a command module may export
/// through a wrapper.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SyntheticFunction {
    InitTls,
    ApplyDataRelocs,
}

impl SyntheticFunction {
    pub const fn name(self) -> &'static str {
        match self {
            Self::InitTls => "__wasm_init_tls",
            Self::ApplyDataRelocs => "__wasm_apply_data_relocs",
        }
    }
    pub fn of(name: &str) -> Option<Self> {
        match name {
            "__wasm_init_tls" => Some(Self::InitTls),
            "__wasm_apply_data_relocs" => Some(Self::ApplyDataRelocs),
            _ => None,
        }
    }
}

/// A data address the linker defines for code to refer to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinkerSymbol {
    HeapBase,
    HeapEnd,
    DataEnd,
    GlobalBase,
    StackLow,
    StackHigh,
    DsoHandle,
    FirstPageEnd,
    RodataStart,
    RodataEnd,
}

impl LinkerSymbol {
    pub const fn name(self) -> &'static str {
        match self {
            Self::HeapBase => "__heap_base",
            Self::HeapEnd => "__heap_end",
            Self::DataEnd => "__data_end",
            Self::GlobalBase => "__global_base",
            Self::StackLow => "__stack_low",
            Self::StackHigh => "__stack_high",
            Self::DsoHandle => "__dso_handle",
            Self::FirstPageEnd => "__wasm_first_page_end",
            Self::RodataStart => "__rodata_start",
            Self::RodataEnd => "__rodata_end",
        }
    }
    pub fn of(name: &str) -> Option<Self> {
        Some(match name {
            "__heap_base" => Self::HeapBase,
            "__heap_end" => Self::HeapEnd,
            "__data_end" => Self::DataEnd,
            "__global_base" => Self::GlobalBase,
            "__stack_low" => Self::StackLow,
            "__stack_high" => Self::StackHigh,
            "__dso_handle" => Self::DsoHandle,
            "__wasm_first_page_end" => Self::FirstPageEnd,
            "__rodata_start" => Self::RodataStart,
            "__rodata_end" => Self::RodataEnd,
            _ => return None,
        })
    }
}

/// Delete the outputs a committed link renamed aside, once it succeeded.
pub fn remove_superseded(committed: bald_output_io::CommittedOutputs) {
    for path in committed.take_superseded() {
        let _cleanup_result = std::fs::remove_file(path);
    }
}
