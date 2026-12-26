use super::{
    CompileOptions, LTO_SYMBOL_DEFINITION_MASK, LTO_SYMBOL_DEFINITION_UNDEFINED, LTO_SYMBOL_DEFINITION_WEAKUNDEF, Last,
    Module, ModuleMetadata, ModuleSymbolKind, NativeSymbols, Path, Result, Select, Session, adapter,
};

/// One native bitcode input for a link. Metadata is loaded on first use and
/// follows the input from archive discovery through native code generation.
pub struct NativeInput<'input> {
    bytes: &'input [u8],
    metadata: std::cell::OnceCell<ModuleMetadata>,
    linker_options: std::cell::OnceCell<Vec<u8>>,
    /// The input's path, which ThinLTO index files are named after.
    name: Option<String>,
    identifier: Option<String>,
}

impl<'input> NativeInput<'input> {
    pub fn new(bytes: &'input [u8]) -> Self {
        Self {
            bytes,
            metadata: std::cell::OnceCell::new(),
            linker_options: std::cell::OnceCell::new(),
            name: None,
            identifier: None,
        }
    }

    pub fn named(bytes: &'input [u8], name: String) -> Self {
        Self { name: Some(name), ..Self::new(bytes) }
    }

    /// Keep compiler identity separate from the path shown in diagnostics.
    pub fn with_identifier(mut self, identifier: Option<String>) -> Self {
        self.identifier = identifier;
        self
    }

    pub fn name(&self) -> Option<&str> {
        self.name.as_deref()
    }

    pub fn bytes(&self) -> &'input [u8] {
        self.bytes
    }

    pub fn metadata(&self, session: &Session) -> Result<&ModuleMetadata> {
        if self.metadata.get().is_none() {
            let mut metadata = Module::parse_metadata(&session.lib, self.bytes)?.metadata();
            order_references(&mut metadata.symbols, self.bytes);
            // Metadata access is single-threaded, just like the owning session.
            let _ = self.metadata.set(metadata);
        }
        Ok(self.metadata.get().unwrap())
    }

    /// A minimized ThinLTO index input has a linker symbol table but no
    /// ordinary function records for libLTO's full-module reader.
    pub fn minimized_metadata(&self) -> Option<&ModuleMetadata> {
        use bald_llvm_irsymtab::SymbolKind;
        let triple = bald_llvm_irsymtab::target_triple(self.bytes)?.to_vec();
        let linker_options = bald_llvm_irsymtab::coff_linker_options(self.bytes)?.to_vec();
        let symbols = bald_llvm_irsymtab::linker_symbols(self.bytes)?
            .into_iter()
            .map(|(name, kind)| {
                let flags = match kind {
                    SymbolKind::Defined => 0x100,
                    SymbolKind::Common => 0x200,
                    SymbolKind::WeakDefined => 0x300,
                    SymbolKind::Undefined => LTO_SYMBOL_DEFINITION_UNDEFINED,
                    SymbolKind::WeakUndefined => LTO_SYMBOL_DEFINITION_WEAKUNDEF,
                };
                (name.to_vec(), flags)
            })
            .collect();
        let _ = self.metadata.set(ModuleMetadata { adapter_symbols_ordered: false, triple, linker_options, symbols });
        self.metadata.get()
    }

    pub fn linker_options(&self, session: &Session) -> Result<&[u8]> {
        if self.linker_options.get().is_none() {
            // LLVM already serialized COFF directives beside its symbols.
            // Avoid materializing all function bodies merely to read that string.
            // It fills that string for COFF only: Mach-O autolink options
            // (`!llvm.linker.options`) are read from the module.
            let apple = bald_llvm_irsymtab::target_triple(self.bytes)
                .is_some_and(|triple| triple.windows(5).any(|w| w == b"apple" || w == b"darwi"));
            let options = match bald_llvm_irsymtab::coff_linker_options(self.bytes).filter(|_| !apple) {
                Some(options) => options.to_vec(),
                None if matches!(bald_llvm_irsymtab::bitstream::may_have_linker_options(self.bytes), Ok(false)) => {
                    Vec::new()
                }
                None => Module::parse_metadata_eager(&session.lib, self.bytes)?.linker_options(),
            };
            let _ = self.linker_options.set(options);
        }
        Ok(self.linker_options.get().unwrap())
    }

    pub fn visit_symbols(&self, session: &Session, mut visit: impl FnMut(ModuleSymbolKind, &[u8])) -> Result<()> {
        for (name, attributes) in &self.metadata(session)?.symbols {
            let kind = match attributes & LTO_SYMBOL_DEFINITION_MASK {
                LTO_SYMBOL_DEFINITION_UNDEFINED | LTO_SYMBOL_DEFINITION_WEAKUNDEF => ModuleSymbolKind::Undefined,
                _ => ModuleSymbolKind::Defined,
            };
            visit(kind, name);
        }
        Ok(())
    }
}

/// libLTO lists a module's references in hash order. Archive members load in
/// the order references ask for them, so take the module's own order, as LLD
/// does, from the bitcode's symbol table. Definitions stay ahead of them.
fn order_references(symbols: &mut [(Vec<u8>, u32)], bytes: &[u8]) {
    let undefined = |flags: u32| {
        matches!(flags & LTO_SYMBOL_DEFINITION_MASK, LTO_SYMBOL_DEFINITION_UNDEFINED | LTO_SYMBOL_DEFINITION_WEAKUNDEF)
    };
    if symbols.iter().filter(|(_, flags)| undefined(*flags)).nth(1).is_none() {
        return;
    }
    let Some(table) = bald_llvm_irsymtab::linker_symbols(bytes) else { return };
    let mut places = std::collections::HashMap::with_capacity(table.len());
    for (place, (name, _)) in table.into_iter().enumerate() {
        places.entry(name).or_insert(place + 1);
    }
    symbols.sort_by_cached_key(|(name, flags)| {
        if undefined(*flags) { places.get(name.as_slice()).copied().unwrap_or(usize::MAX) } else { 0 }
    });
}

/// A single selected set of native bitcode inputs.
pub struct NativeLink<'session, 'input> {
    session: &'session Session,
    modules: Vec<&'input [u8]>,
    inputs: &'input [&'input NativeInput<'input>],
    names: Vec<Option<&'input str>>,
    options: CompileOptions<'input>,
    /// The helper's controls beyond `options`; see `with_adapter_options`.
    adapter: adapter::Options,
}

impl<'session, 'input> NativeLink<'session, 'input> {
    pub(super) fn new(
        session: &'session Session,
        inputs: &'input [&'input NativeInput<'input>],
        options: CompileOptions<'input>,
    ) -> Self {
        Self {
            session,
            modules: inputs.iter().map(|input| input.bytes).collect(),
            inputs,
            names: inputs.iter().map(|input| input.identifier.as_deref().or(input.name.as_deref())).collect(),
            options,
            adapter: adapter::Options::default(),
        }
    }

    /// Code generation and ThinLTO index controls only the helper has. With
    /// index files asked for, modules are named by their inputs' paths.
    pub fn with_adapter_options(mut self, options: adapter::Options) -> Self {
        self.adapter = options;
        self
    }

    /// Record every discovery probe so installing an adapter defeats null reuse.
    /// Build a missing helper with libLTO's own LLVM when its development
    /// files allow.
    /// `verbose` reports each discovered helper skipped.
    pub fn adapter(
        &mut self,
        explicit: Option<&Path>,
        verbose: bool,
        probe: impl FnMut(&Path) -> Result<()>,
    ) -> Result<std::path::PathBuf> {
        adapter::Options { helper: explicit.map(Path::to_owned), build_missing: true, verbose, ..Default::default() }
            .discover(self.session.lib.path(), self.session.runtime(), probe)
    }

    /// Whether discovery found no helper for this libLTO, as opposed to a
    /// broken one.
    pub fn no_matching_adapter(error: &anyhow::Error) -> bool {
        error.is::<adapter::NoMatchingHelper>()
    }

    /// The COFF helper preserves native COMDAT choices until object-format linking.
    /// `None` if the objects would be those of `last`; see `Compiler::run_after`.
    pub fn compile_selected<'a>(
        &mut self,
        helper: &Path,
        native_symbols: NativeSymbols<'_>,
        select: &'a mut Select<'a>,
        last: Option<&mut Last>,
    ) -> Result<Option<Vec<Vec<u8>>>> {
        self.session.compile_native::<false>(
            helper,
            (&self.modules, &self.names, &self.adapter),
            native_symbols,
            self.options,
            Some(select),
            last,
        )
    }
    /// Compile through libLTO's own code generators, keeping `preserve` and
    /// internalizing the rest, as Apple's linker does. For a libLTO no
    /// resolution helper can match, such as Xcode's.
    pub fn compile_liblto(&mut self, preserve: &[&[u8]]) -> Result<Vec<Vec<u8>>> {
        self.session.configure(self.options)?;
        let cache = (self.adapter.cache_policy.as_deref(), self.adapter.own_cache);
        let metadata = |input: &&'input NativeInput<'input>| Ok((input.bytes, input.metadata(self.session)?));
        let modules = self.inputs.iter().map(metadata).collect::<Result<Vec<_>>>()?;
        bald_llvm_lto_capi::compile(&self.session.lib, &modules, preserve, self.options, cache)
    }
    /// `None` if the objects would be those of `last`; see `Compiler::run_after`.
    pub fn compile_adapter<const PIC: bool>(
        &mut self,
        helper: &Path,
        native_symbols: NativeSymbols<'_>,
        last: Option<&mut Last>,
    ) -> Result<Option<Vec<Vec<u8>>>> {
        self.session.compile_native::<PIC>(
            helper,
            (&self.modules, &self.names, &self.adapter),
            native_symbols,
            self.options,
            None,
            last,
        )
    }
}
