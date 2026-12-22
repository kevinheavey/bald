//! LLVM-matched reader for the Wasm driver's resolution fields.
//! No LLVM handles cross this boundary; reader and session remain thread-local.
use anyhow::{Result, ensure};
use bald_dynamic_library::exports::RuntimeString;
use bald_dynamic_library::library::DynamicLibrary;
use bald_llvm_lto_types::ModuleMetadata;
use std::{
    borrow::Cow,
    ffi::{c_char, c_void},
    path::Path,
};

pub const COMDAT: u32 = 1 << 31;
/// A symbol LLVM's symbol table marks executable (a function), and one it
/// does not; a reader that cannot tell sets neither.
pub const FUNCTION: u32 = 1 << 30;
pub const DATA: u32 = 1 << 29;

pub type Metadata<'a> = ModuleMetadata<Cow<'a, [u8]>>;

pub(super) type Emit = unsafe extern "C" fn(*mut c_void, u32, *const c_char, usize, u32);
pub(super) type Read = unsafe extern "C" fn(*const c_char, usize, *mut c_void, Emit) -> u32;
pub struct Reader {
    _library: DynamicLibrary,
    producer: Vec<u8>,
    runtime: crate::runtime::Runtime,
}

impl Reader {
    pub fn open(path: &Path, runtime: &bald_llvm_lto_core::runtime::Runtime) -> Result<Self> {
        let _operation = bald_llvm_lto_core::runtime::operation();
        let llvm_version = runtime.version();
        let library = DynamicLibrary::open(path)?;
        runtime.check_helper(&library)?;
        bald_llvm_lto_core::runtime::keep_loaded(path)?;
        let version = RuntimeString::WasmVersion.read(&library)?.to_str()?;
        ensure!(
            llvm_version == format!("LLVM version {version}"),
            "Wasm metadata reader LLVM {version} does not match libLTO ({llvm_version})"
        );
        let producer = RuntimeString::WasmProducer.read(&library)?.to_bytes().to_vec();
        let runtime = crate::runtime::Runtime::open(&library)?;
        Ok(Self { _library: library, producer, runtime })
    }

    /// Ask the compiling LLVM about runtime symbols it may introduce.
    pub fn runtime_libcalls(&self, triple: &[u8], inputs: &[&[u8]]) -> Result<Vec<String>> {
        let _operation = bald_llvm_lto_core::runtime::operation();
        self.runtime.symbols(triple, inputs, &self.producer)
    }

    pub fn comdats(&self, bytes: &[u8]) -> Result<Vec<Vec<u8>>> {
        self.runtime.comdats(bytes)
    }

    /// Absent or mismatched LLVM symbol tables require libLTO metadata parsing.
    pub fn read<'a>(&self, bytes: &'a [u8]) -> Result<Option<Metadata<'a>>> {
        let tables = bald_llvm_irsymtab::bitstream::extract(bytes)?;
        if bald_env::get(bald_env::Var::LlvmOverrideProducer).is_some() {
            return Ok(None);
        }
        crate::symtab::read(tables.symbols, tables.strings, &self.producer, tables.modules)
    }
}
