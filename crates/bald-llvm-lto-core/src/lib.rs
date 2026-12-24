pub mod cache;
pub mod parallel;
pub mod runtime;
mod runtime_symbols;
use anyhow::{Result, ensure};
use bald_dynamic_library::{library::DynamicLibrary, symbol};
use bald_llvm_lto_types::ModuleMetadata;
use runtime::Runtime;
use std::{
    ffi::{CStr, c_char, c_void},
    path::Path,
};
pub const LTO_SYMBOL_DEFINITION_MASK: u32 = 0x0000_0700;
pub const LTO_SYMBOL_DEFINITION_UNDEFINED: u32 = 0x0000_0400;
pub const LTO_SYMBOL_DEFINITION_WEAKUNDEF: u32 = 0x0000_0500;
pub type LtoModule = *mut c_void;
pub type ModuleCreateLocal = unsafe extern "C" fn(*const c_void, usize, *const c_char) -> LtoModule;
pub type ModuleGetNumSymbols = unsafe extern "C" fn(LtoModule) -> u32;
pub type ModuleGetSymbolName = unsafe extern "C" fn(LtoModule, u32) -> *const c_char;
pub type ModuleGetSymbolAttribute = unsafe extern "C" fn(LtoModule, u32) -> u32;
pub type ModuleString = unsafe extern "C" fn(LtoModule) -> *const c_char;
type Dispose = unsafe extern "C" fn(*mut c_void);
type ParseInGenerator = unsafe extern "C" fn(*const c_void, usize, *const c_char, *mut c_void) -> LtoModule;
pub type GetErrorMessage = unsafe extern "C" fn() -> *const c_char;

pub struct Lib {
    runtime: Runtime,
    path: std::path::PathBuf,
    handle: DynamicLibrary,
    module_create_local: ModuleCreateLocal,
    module_get_num_symbols: ModuleGetNumSymbols,
    module_get_symbol_name: ModuleGetSymbolName,
    module_get_symbol_attribute: ModuleGetSymbolAttribute,
    module_dispose: Dispose,
    module_target: ModuleString,
    module_linkeropts: ModuleString,
    get_error_message: GetErrorMessage,
}

impl Lib {
    /// Older libLTO runtimes can omit this optional archive-selection query.
    pub fn has_objc_category(&self, data: &[u8]) -> Option<bool> {
        type Query = unsafe extern "C" fn(*const c_void, usize) -> bool;
        let query = bald_dynamic_library::optional_symbol!(self.handle, c"lto_module_has_objc_category", Query)?;
        let _operation = runtime::operation();
        // SAFETY: the C API specifies this signature; the operation serializes LLVM access.
        Some(unsafe { query(data.as_ptr().cast(), data.len()) })
    }

    pub fn runtime_libcalls(&self) -> Result<Option<Vec<Vec<u8>>>> {
        runtime_symbols::query(self)
    }
    pub fn runtime(&self) -> &Runtime {
        &self.runtime
    }
    pub fn configure(&self, args: &[String]) -> Result<()> {
        self.runtime.configure(&self.handle, &self.path, args)
    }
    pub fn path(&self) -> &Path {
        &self.path
    }
    pub fn handle(&self) -> &DynamicLibrary {
        &self.handle
    }
    pub fn open(path: &Path) -> Result<Self> {
        bald_lto_built::require_lto()?;
        Self::open_for_metadata(path)
    }
    /// Read the GNU plugin's matching runtime without requiring an embedded
    /// code-generation helper. The plugin host owns its LTO capability check.
    pub fn open_for_metadata(path: &Path) -> Result<Self> {
        let _operation = runtime::operation();
        let handle = DynamicLibrary::open(path)?;
        Ok(Self {
            runtime: Runtime::read(&handle)?,
            module_create_local: symbol!(&handle, "lto_module_create_in_local_context", ModuleCreateLocal),
            module_get_num_symbols: symbol!(&handle, "lto_module_get_num_symbols", ModuleGetNumSymbols),
            module_get_symbol_name: symbol!(&handle, "lto_module_get_symbol_name", ModuleGetSymbolName),
            module_get_symbol_attribute: symbol!(&handle, "lto_module_get_symbol_attribute", ModuleGetSymbolAttribute),
            module_dispose: symbol!(&handle, "lto_module_dispose", Dispose),
            module_target: symbol!(&handle, "lto_module_get_target_triple", ModuleString),
            module_linkeropts: symbol!(&handle, "lto_module_get_linkeropts", ModuleString),
            get_error_message: symbol!(&handle, "lto_get_error_message", GetErrorMessage),
            path: path.to_owned(),
            handle,
        })
    }

    pub fn err(&self) -> String {
        // SAFETY: the typed entry point came from this live libLTO handle.
        let p = unsafe { (self.get_error_message)() };
        if p.is_null() {
            return "(no message)".into();
        }
        // SAFETY: libLTO returns a NUL-terminated diagnostic owned by the
        // library; copy it before any subsequent libLTO call can replace it.
        unsafe { CStr::from_ptr(p) }.to_string_lossy().into_owned()
    }
}

/// One live libLTO object, released through its own destructor. Keep the LLVM
/// turn (`runtime::operation`) until it is dropped.
pub struct Owned<'lib> {
    raw: *mut c_void,
    dispose: Dispose,
    _lib: std::marker::PhantomData<&'lib Lib>,
}

/// Which of libLTO's code generators to create.
#[derive(Clone, Copy)]
pub enum Generator {
    Regular,
    Thin,
    /// A regular one whose LLVM context is its own.
    PrivateContext,
}

impl<'lib> Owned<'lib> {
    pub fn raw(&self) -> *mut c_void {
        self.raw
    }

    pub fn generator(lib: &'lib Lib, kind: Generator) -> Result<Self> {
        type Create = unsafe extern "C" fn() -> *mut c_void;
        let handle = lib.handle();
        let create = match kind {
            Generator::Regular => symbol!(handle, "lto_codegen_create", Create),
            Generator::Thin => symbol!(handle, "thinlto_create_codegen", Create),
            Generator::PrivateContext => symbol!(handle, "lto_codegen_create_in_local_context", Create),
        };
        let dispose = match kind {
            Generator::Regular | Generator::PrivateContext => symbol!(handle, "lto_codegen_dispose", Dispose),
            Generator::Thin => symbol!(handle, "thinlto_codegen_dispose", Dispose),
        };
        // SAFETY: a live libLTO's constructor, which takes nothing.
        let raw = unsafe { create() };
        ensure!(!raw.is_null(), "libLTO could not create a code generator: {}", lib.err());
        Ok(Self { raw, dispose, _lib: std::marker::PhantomData })
    }

    /// Modules in this private-context code generator's own LLVM context,
    /// which it can link. The borrow disposes them before their context.
    pub fn modules(&self, lib: &'lib Lib, modules: &[&[u8]]) -> Result<Vec<Owned<'_>>> {
        let parse = symbol!(lib.handle(), "lto_module_create_in_codegen_context", ParseInGenerator);
        let parse = |data: &&[u8]| {
            // SAFETY: the slice and path are valid for this synchronous parse,
            // and `raw` is a live generator of `lib`.
            Owned::module(lib, unsafe { parse(data.as_ptr().cast(), data.len(), c"".as_ptr(), self.raw) })
        };
        modules.iter().map(parse).collect()
    }

    /// `raw` is the result of one of `lib`'s module constructors.
    fn module(lib: &'lib Lib, raw: LtoModule) -> Result<Self> {
        ensure!(!raw.is_null(), "libLTO could not read a bitcode module: {}", lib.err());
        Ok(Self { raw, dispose: lib.module_dispose, _lib: std::marker::PhantomData })
    }
}

impl Drop for Owned<'_> {
    fn drop(&mut self) {
        // SAFETY: this owns one live object of the still borrowed library.
        unsafe { (self.dispose)(self.raw) };
    }
}

pub struct Module<'session> {
    raw: Owned<'session>,
    /// The context `raw` was read into, when it is private.
    _context: Option<Owned<'session>>,
    lib: &'session Lib,
    /// Released last: disposing the others calls LLVM. None when the caller
    /// holds the turn for longer than the module.
    _operation: Option<bald_par::Turn<'static>>,
}

impl<'session> Module<'session> {
    /// Metadata-only modules must release their context with the module. They
    /// must never be passed to a code generator using the shared context.
    pub fn parse_metadata(lib: &'session Lib, data: &[u8]) -> Result<Self> {
        let operation = runtime::operation();
        Self::parse(lib, data, Some(operation))
    }

    /// As [`Self::parse_metadata`] for a caller already inside `_turn`,
    /// which is not re-entrant.
    pub fn parse_metadata_within(
        lib: &'session Lib,
        data: &[u8],
        _turn: &'session bald_par::Turn<'static>,
    ) -> Result<Self> {
        Self::parse(lib, data, None)
    }

    fn parse(lib: &'session Lib, data: &[u8], operation: Option<bald_par::Turn<'static>>) -> Result<Self> {
        // SAFETY: the buffer and empty C path remain valid throughout the call.
        // The returned module owns its LLVM context until module_dispose.
        let raw = unsafe { (lib.module_create_local)(data.as_ptr().cast(), data.len(), c"".as_ptr()) };
        Ok(Self { raw: Owned::module(lib, raw)?, _context: None, lib, _operation: operation })
    }

    /// Lazy metadata modules omit named metadata such as llvm.linker.options.
    /// Materialize it in a private codegen context, released with the module.
    pub fn parse_metadata_eager(lib: &'session Lib, data: &[u8]) -> Result<Self> {
        let operation = runtime::operation();
        let parse = symbol!(lib.handle(), "lto_module_create_in_codegen_context", ParseInGenerator);
        let context = Owned::generator(lib, Generator::PrivateContext)?;
        // SAFETY: the input and path outlive parsing; context remains owned here.
        let raw = unsafe { parse(data.as_ptr().cast(), data.len(), c"".as_ptr(), context.raw) };
        Ok(Self { raw: Owned::module(lib, raw)?, _context: Some(context), lib, _operation: Some(operation) })
    }

    /// Copy only the autolink string when the caller needs no symbol metadata.
    pub fn linker_options(&self) -> Vec<u8> {
        self.string(self.lib.module_linkeropts)
    }

    pub fn metadata(&self) -> ModuleMetadata {
        ModuleMetadata {
            adapter_symbols_ordered: false,
            triple: self.string(self.lib.module_target),
            linker_options: self.linker_options(),
            symbols: self.symbols().map(|(name, attribute)| (name.to_vec(), attribute)).collect(),
        }
    }

    /// `get` must be one of `self.lib`'s module string queries.
    fn string(&self, get: ModuleString) -> Vec<u8> {
        // SAFETY: the module and library remain live while the returned
        // library-owned, NUL-terminated string is copied.
        unsafe {
            let text = get(self.raw.raw);
            if text.is_null() { Vec::new() } else { CStr::from_ptr(text).to_bytes().to_vec() }
        }
    }

    pub fn is_thin(&self) -> Result<bool> {
        type IsThin = unsafe extern "C" fn(LtoModule) -> bool;
        let is_thin = symbol!(self.lib.handle(), "lto_module_is_thinlto", IsThin);
        // SAFETY: `raw` is a live module created by `self.lib`.
        Ok(unsafe { is_thin(self.raw.raw) })
    }

    /// Each named symbol and its `lto_symbol_attributes`.
    pub fn symbols(&self) -> impl Iterator<Item = (&[u8], u32)> {
        // SAFETY: `raw` is a live module created by `self.lib`.
        let count = unsafe { (self.lib.module_get_num_symbols)(self.raw.raw) };
        (0..count).filter_map(|index| {
            // SAFETY: `index` is below the live module's symbol count, and a
            // non-null name is NUL-terminated and owned by the module.
            unsafe {
                let name = (self.lib.module_get_symbol_name)(self.raw.raw, index);
                (!name.is_null()).then(|| {
                    (CStr::from_ptr(name).to_bytes(), (self.lib.module_get_symbol_attribute)(self.raw.raw, index))
                })
            }
        })
    }
}
