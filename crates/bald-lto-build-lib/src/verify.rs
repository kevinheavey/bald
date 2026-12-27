use anyhow::{Context, Result, ensure};
use bald_dynamic_library::{exports::RuntimeString, library::DynamicLibrary};
use std::{
    ffi::{CStr, c_char, c_void},
    path::Path,
};

#[cfg(windows)]
struct SearchDirectory(*mut c_void);

#[cfg(windows)]
impl SearchDirectory {
    fn add(path: &Path) -> Result<Self> {
        use std::os::windows::ffi::OsStrExt;
        let name: Vec<u16> = path.as_os_str().encode_wide().chain(Some(0)).collect();
        // SAFETY: the UTF-16 path is terminated and lives through this call.
        let cookie = unsafe { windows_sys::Win32::System::LibraryLoader::AddDllDirectory(name.as_ptr()) };
        ensure!(
            !cookie.is_null(),
            "cannot add DLL search directory {}: {}",
            path.display(),
            std::io::Error::last_os_error()
        );
        Ok(Self(cookie))
    }
}

#[cfg(windows)]
impl Drop for SearchDirectory {
    fn drop(&mut self) {
        // SAFETY: this owns the cookie returned by AddDllDirectory.
        unsafe {
            windows_sys::Win32::System::LibraryLoader::RemoveDllDirectory(self.0);
        }
    }
}

fn symbol(library: &DynamicLibrary, name: &CStr) -> Result<*mut c_void> {
    let address = library.symbol_cstr(name);
    ensure!(!address.is_null(), "helper has no {}", name.to_string_lossy());
    Ok(address)
}

pub(crate) const REQUIRED: &[&CStr] = &[
    c"bald_lto_runtime_identity",
    c"bald_lto_run_configured",
    c"bald_lto_inputs_create",
    c"bald_lto_inputs_destroy",
    c"bald_lto_inputs_inspect",
    c"bald_lto_inputs_discard",
    c"bald_lto_skip_index",
    c"bald_wasm_metadata_producer",
    c"bald_wasm_runtime_libcalls",
    c"bald_wasm_bitcode_symbols",
];

pub fn check(path: &Path, expected: &str, _sdk_bin: &Path) -> Result<()> {
    #[cfg(windows)]
    let _search = SearchDirectory::add(_sdk_bin)?;
    let library = DynamicLibrary::open(path)?;
    let actual = RuntimeString::HelperVersion.read(&library)?.to_str().context("helper version is not UTF-8")?;
    ensure!(actual == expected, "LLVM helper version {actual} does not match SDK {expected}");
    for &name in REQUIRED {
        symbol(&library, name)?;
    }
    type Lookup = unsafe extern "C" fn(*const c_char, usize) -> u32;
    let exported = symbol(&library, c"bald_llvm_lookup_intrinsic")?;
    // SAFETY: this exported data symbol contains a C ABI function pointer.
    let lookup =
        unsafe { exported.cast::<Option<Lookup>>().read() }.context("missing LLVM intrinsic lookup address")?;
    // SAFETY: LLVM's lookup function accepts a borrowed byte string and length.
    let lookup = |name: &[u8]| unsafe { lookup(name.as_ptr().cast(), name.len()) };
    ensure!(lookup(b"llvm.memcpy") != 0, "LLVM intrinsic lookup rejected llvm.memcpy");
    ensure!(lookup(b"not.an.intrinsic") == 0, "LLVM intrinsic lookup accepted an invalid name");
    Ok(())
}

/// Verify that the installed C API and our helper use one LLVM runtime.
pub fn pair(helper: &Path, library: &Path) -> Result<()> {
    let lto = DynamicLibrary::open(library)?;
    let helper = DynamicLibrary::open(helper)?;
    // One loaded LLVM returns one string: compare its address, not its text.
    let identity = RuntimeString::LtoVersion.read(&lto)?;
    ensure!(
        std::ptr::eq(identity.as_ptr(), RuntimeString::HelperIdentity.read(&helper)?.as_ptr()),
        "the helper and libLTO load different LLVM runtimes; use a shared SDK built as one runtime"
    );
    Ok(())
}
