//! The exports several crates read from libLTO and Bald's LLVM helper.
//! The loader trusts the configured LLVM libraries to implement their named
//! ABIs. Keep each name and its signature together here.
use crate::library::DynamicLibrary;
use anyhow::{Result, ensure};
use std::ffi::{CStr, c_char, c_void};

/// Exports without arguments that return immutable C strings.
pub enum RuntimeString {
    LtoVersion,
    HelperVersion,
    /// The LLVM version string the helper is linked with. Its address, not
    /// its text, says whether two libraries share one LLVM image.
    HelperIdentity,
    WasmVersion,
    WasmProducer,
}

impl RuntimeString {
    /// Borrow the result only while the corresponding library is loaded.
    ///
    /// ```compile_fail,E0515
    /// use bald_dynamic_library::exports::RuntimeString;
    /// use bald_dynamic_library::library::DynamicLibrary;
    /// fn version(path: &std::path::Path) -> &'static std::ffi::CStr {
    ///     let library = DynamicLibrary::open(path).unwrap();
    ///     RuntimeString::LtoVersion.read(&library).unwrap()
    /// }
    /// ```
    #[inline(always)] // Every call names one export. Fold away the other symbol lookups.
    pub fn read(self, library: &DynamicLibrary) -> Result<&CStr> {
        type Get = unsafe extern "C" fn() -> *const c_char;
        use crate::symbol;
        let (get, error) = match self {
            Self::LtoVersion => (symbol!(library, "lto_get_version", Get), "libLTO returned a null runtime identity"),
            Self::HelperVersion => (symbol!(library, "bald_lto_version", Get), "null LLVM helper version"),
            Self::HelperIdentity => {
                (symbol!(library, "bald_lto_runtime_identity", Get), "null LLVM helper runtime identity")
            }
            Self::WasmVersion => {
                (symbol!(library, "bald_wasm_metadata_version", Get), "null Wasm metadata reader version")
            }
            Self::WasmProducer => (symbol!(library, "bald_wasm_metadata_producer", Get), "null LLVM metadata producer"),
        };
        // SAFETY: these exports have the no-argument Get ABI. Each
        // non-null result points to a static NUL-terminated string in the
        // loaded image. Keep the borrow tied to the library above.
        let value = unsafe { get() };
        ensure!(!value.is_null(), error);
        Ok(unsafe { CStr::from_ptr(value) })
    }
}

type ListRuntimeSymbols = unsafe extern "C" fn(*mut usize) -> *const *const c_char;

/// libLTO's optional list of the runtime functions code generation may call.
pub struct RuntimeSymbols<'a> {
    list: ListRuntimeSymbols,
    _library: &'a DynamicLibrary,
}

impl<'a> RuntimeSymbols<'a> {
    /// None when this libLTO has no usable list. LLVM 19's lto.cpp returns
    /// data() from a temporary SmallVector, whose destructor frees it before
    /// the C caller can copy any names. LLVM 18 returns a static ArrayRef and
    /// LLVM 20+ keeps persistent storage. Callers keep their target-aware
    /// fallback for the affected runtime.
    pub fn find(library: &'a DynamicLibrary) -> Option<Self> {
        let affected = RuntimeString::LtoVersion.read(library).is_ok_and(|version| {
            let version = version.to_bytes().strip_prefix(b"LLVM version ");
            version.is_some_and(|version| version.split(|&byte| byte == b'.').next() == Some(b"19"))
        });
        if affected {
            return None;
        }
        let list = crate::optional_symbol!(library, c"lto_runtime_lib_symbols_list", ListRuntimeSymbols)?;
        Some(Self { list, _library: library })
    }

    /// Copy the names, or None when libLTO returns no array.
    pub fn read(&self) -> Option<Vec<Vec<u8>>> {
        let mut count = 0;
        // SAFETY: this is the stable llvm-c/lto.h signature and the library is
        // still loaded. It returns `count` readable pointers to
        // NUL-terminated names that it keeps; they are copied here.
        unsafe {
            let names = (self.list)(&mut count);
            if names.is_null() || count > 1_000_000 {
                return None;
            }
            let names = std::slice::from_raw_parts(names, count).iter().filter(|name| !name.is_null());
            Some(names.map(|&name| CStr::from_ptr(name).to_bytes().to_vec()).collect())
        }
    }
}

/// What an LLVM helper passes a callback: its state and a run of bytes,
/// whose pointer may be null when it is empty.
///
/// # Safety
/// `context` must point to a live `T` that nothing else accesses for `'a`,
/// and `data` to `len` readable bytes for as long.
#[inline]
pub unsafe fn callback_parts<'a, T>(context: *mut c_void, data: *const c_char, len: usize) -> (&'a mut T, &'a [u8]) {
    // SAFETY: the caller's contract, with the empty run handled apart.
    unsafe {
        let bytes = if len == 0 { &[] } else { std::slice::from_raw_parts(data.cast(), len) };
        (&mut *context.cast::<T>(), bytes)
    }
}
