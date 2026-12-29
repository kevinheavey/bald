use anyhow::{Context, Result};
use std::ffi::{CStr, c_void};
#[cfg(unix)]
use std::ffi::{CString, c_char};
use std::path::Path;
use std::ptr::NonNull;
#[cfg(target_os = "linux")]
use std::sync::atomic::{AtomicBool, Ordering};

// A static glibc process cannot safely load libraries with dynamic TLS.
// One-shot frontends may hand the invocation to a dynamic companion instead.
enum LoaderHost {
    Required(fn() -> Result<()>),
    #[cfg(target_os = "linux")]
    Optional(fn() -> Result<()>),
}
static LOADER_HOST: bald_par::Once<LoaderHost> = bald_par::Once::new();

/// Install a process handoff before any libraries or worker threads exist.
/// The callback must replace this process or return an error.
pub fn set_process_loader_host(host: fn() -> Result<()>) {
    let _ = LOADER_HOST.set(LoaderHost::Required(host));
}

/// Offer a specialized host from a dynamically linked one-shot frontend.
/// Returning successfully keeps this process when the optional host is absent.
#[cfg(target_os = "linux")]
pub fn set_optional_process_loader_host(host: fn() -> Result<()>) {
    let _ = LOADER_HOST.set(LoaderHost::Optional(host));
}

/// Ensure a one-shot process has a dynamic runtime before loading a plugin.
/// GNU linker plugins use a separate loader but require the same TLS support.
pub fn require_dynamic_runtime() -> Result<()> {
    if bald_execution::embedded() {
        #[cfg(all(target_os = "linux", target_env = "gnu", target_feature = "crt-static"))]
        return Err(bald_error::unsupported("static glibc hosts need LinkOptions::with_isolated_linker to load LLVM"));
        #[cfg(not(all(target_os = "linux", target_env = "gnu", target_feature = "crt-static")))]
        return Ok(());
    }
    match LOADER_HOST.get() {
        Some(LoaderHost::Required(host)) => {
            host()?;
            anyhow::bail!("dynamic plugin host returned without replacing this process");
        }
        #[cfg(target_os = "linux")]
        Some(LoaderHost::Optional(host)) => host()?,
        None => (),
    }
    Ok(())
}

#[cfg(target_os = "linux")]
static OPENED: AtomicBool = AtomicBool::new(false);

/// Whether any library was loaded; its exit handlers must then run.
#[cfg(target_os = "linux")]
pub fn any_opened() -> bool {
    OPENED.load(Ordering::Acquire)
}

#[cfg(unix)]
#[inline]
fn open_handle(name: &CStr, flags: libc::c_int) -> *mut c_void {
    // SAFETY: the path stays live and terminated through dlopen. This
    // private helper is used only for NOW and NOW | NOLOAD.
    unsafe { libc::dlopen(name.as_ptr(), flags) }
}

#[cfg(unix)]
#[cold]
fn loader_error() -> Option<String> {
    // SAFETY: read this thread's diagnostic immediately after dlopen.
    let message = unsafe { libc::dlerror() };
    if message.is_null() {
        return None;
    }
    // SAFETY: copy the terminated diagnostic before any further loader calls.
    Some(unsafe { CStr::from_ptr(message) }.to_string_lossy().into_owned())
}

/// One releasable reference to a Unix linker plugin. Normal libLTO images
/// still stay loaded for the process lifetime.
#[cfg(unix)]
pub struct PluginLibrary(Option<DynamicLibrary>);

#[cfg(unix)]
impl PluginLibrary {
    /// Load a GNU plugin, using its original name in errors even when
    /// `path` names a temporary copy.
    ///
    /// # Safety
    /// The caller must prepare the dynamic runtime, serialize plugin sessions,
    /// and stop using all symbols and hooks before closing or dropping this owner.
    #[inline]
    pub unsafe fn open(path: &CStr, original: &str) -> Result<Self> {
        let Some(handle) = NonNull::new(open_handle(path, libc::RTLD_NOW)) else {
            if let Some(reason) = loader_error() {
                anyhow::bail!("cannot dlopen LTO plugin {original}: {reason}");
            }
            anyhow::bail!("cannot dlopen LTO plugin {original}");
        };
        Ok(Self(Some(DynamicLibrary(handle))))
    }

    /// Balance the transient reference before making a fresh plugin copy.
    #[inline]
    pub fn is_resident(name: &CStr) -> bool {
        let Some(handle) = NonNull::new(open_handle(name, libc::RTLD_NOW | libc::RTLD_NOLOAD)) else {
            return false;
        };
        drop(Self(Some(DynamicLibrary(handle))));
        true
    }

    #[inline]
    pub fn is_closed(&self) -> bool {
        self.0.is_none()
    }

    /// The plugin itself, for ABI queries. None after close.
    #[inline]
    pub fn library(&self) -> Option<&DynamicLibrary> {
        self.0.as_ref()
    }

    /// Release the reference once, preserving the status for explicit cleanup.
    #[inline]
    pub fn close(&mut self) -> libc::c_int {
        let Some(lib) = self.0.take() else { return 0 };
        // SAFETY: this consumes our live reference exactly once. No further
        // symbols can be looked up through this closed plugin.
        unsafe { libc::dlclose(lib.0.as_ptr()) }
    }
}

#[cfg(unix)]
impl Drop for PluginLibrary {
    #[inline]
    fn drop(&mut self) {
        self.close();
    }
}

pub struct DynamicLibrary(NonNull<c_void>);
impl DynamicLibrary {
    pub fn open(path: &Path) -> Result<Self> {
        require_dynamic_runtime()?;
        #[cfg(unix)]
        let handle = {
            let path = CString::new(path.as_os_str().as_encoded_bytes())?;
            open_handle(&path, libc::RTLD_NOW)
        };
        #[cfg(windows)]
        let handle = {
            use std::os::windows::ffi::OsStrExt;
            use windows_sys::Win32::System::LibraryLoader::{
                LOAD_LIBRARY_SEARCH_DEFAULT_DIRS, LOAD_LIBRARY_SEARCH_DLL_LOAD_DIR, LoadLibraryExW,
            };
            let path: Vec<u16> = path.canonicalize()?.as_os_str().encode_wide().chain(Some(0)).collect();
            // SAFETY: the absolute UTF-16 path is terminated and remains live.
            unsafe {
                LoadLibraryExW(
                    path.as_ptr(),
                    std::ptr::null_mut(),
                    LOAD_LIBRARY_SEARCH_DLL_LOAD_DIR | LOAD_LIBRARY_SEARCH_DEFAULT_DIRS,
                )
            }
        };
        #[cfg(target_os = "linux")]
        OPENED.fetch_or(!handle.is_null(), Ordering::AcqRel);
        NonNull::new(handle).map(Self).with_context(|| {
            #[cfg(unix)]
            let error = loader_error().unwrap_or_else(|| "dynamic loader provided no diagnostic".to_owned());
            #[cfg(windows)]
            let error = std::io::Error::last_os_error().to_string();
            format!("cannot load LTO library {}: {}", path.display(), error)
        })
    }

    /// One of the C library's own components, by its soname. It needs no
    /// dynamic plugin host and, unlike [`Self::open`], does not count as
    /// loading a plugin whose exit handlers must run.
    #[cfg(unix)]
    pub fn system(soname: &CStr) -> Option<Self> {
        NonNull::new(open_handle(soname, libc::RTLD_NOW)).map(Self)
    }

    /// Retain an already loaded image without loading a new compiler runtime.
    pub fn loaded(path: &Path) -> Option<Self> {
        #[cfg(unix)]
        let handle = {
            let path = CString::new(path.as_os_str().as_encoded_bytes()).ok()?;
            open_handle(&path, libc::RTLD_NOW | libc::RTLD_NOLOAD)
        };
        #[cfg(windows)]
        let handle = {
            use std::os::windows::ffi::OsStrExt;
            let path: Vec<u16> = path.as_os_str().encode_wide().chain(Some(0)).collect();
            let mut handle = std::ptr::null_mut();
            // SAFETY: a terminated name is live; flags 0 retains the found image.
            if unsafe { windows_sys::Win32::System::LibraryLoader::GetModuleHandleExW(0, path.as_ptr(), &mut handle) }
                == 0
            {
                return None;
            }
            handle
        };
        NonNull::new(handle).map(Self)
    }

    /// Look up a symbol by name. The address may be null and is valid only
    /// while this library stays loaded. Its ABI is still up to the caller.
    #[inline]
    pub fn symbol_cstr(&self, name: &CStr) -> *mut c_void {
        #[cfg(unix)]
        // SAFETY: the name is terminated and this borrow keeps the handle live.
        unsafe {
            libc::dlsym(self.0.as_ptr(), name.as_ptr())
        }
        #[cfg(windows)]
        // SAFETY: the same lifetime and termination requirements apply on Windows.
        unsafe { windows_sys::Win32::System::LibraryLoader::GetProcAddress(self.0.as_ptr(), name.as_ptr().cast()) }
            .map_or(std::ptr::null_mut(), |f| f as *const () as *mut c_void)
    }

    /// Whether the library has `name` at exactly each of `versions`, found
    /// through the loader's GNU `dlvsym` extension. None without one. The
    /// extension is looked up here so ordinary links import no new symbol.
    #[cfg(unix)]
    pub fn has_versions<const N: usize>(&self, name: &CStr, versions: [&CStr; N]) -> Option<[bool; N]> {
        type Versioned = unsafe extern "C" fn(*mut c_void, *const c_char, *const c_char) -> *mut c_void;
        let versioned = crate::optional_symbol!(self, c"dlvsym", Versioned)?;
        // SAFETY: dlvsym has this GNU signature where exported. The strings
        // are terminated and this borrow keeps the handle live.
        Some(versions.map(|version| !unsafe { versioned(self.0.as_ptr(), name.as_ptr(), version.as_ptr()) }.is_null()))
    }
}
// A Unix image is never closed, as LLVM's own DynamicLibrary never closes
// one. libLTO registers its command-line options with the shared libLLVM,
// which can outlive it: dyld cannot unload an image with thread-locals, and
// the LTO helper links libLLVM too. Unloading libLTO would leave its options
// dangling there, and loading it again aborts with "Option 'O' registered
// more than once". dyld ignores RTLD_NODELETE, so the handle is kept instead.
// A Windows LTO.dll links LLVM statically and is released.
#[cfg(windows)]
impl Drop for DynamicLibrary {
    fn drop(&mut self) {
        // SAFETY: all libLTO objects borrow the owning session, so they have
        // already been disposed before the library can reach this destructor.
        unsafe {
            windows_sys::Win32::Foundation::FreeLibrary(self.0.as_ptr());
        }
    }
}

// Keep the ABI cast at each typed call site; a generic transmute cannot verify
// that a caller requested a function pointer of the correct size.
/// The named export as `$ty`, or None when the library lacks it.
#[macro_export]
macro_rules! optional_symbol {
    ($handle:expr, $name:expr, $ty:ty) => {{
        let p = $handle.symbol_cstr($name);
        // SAFETY: the caller records the exact ABI for this name, and the
        // address is not null.
        (!p.is_null()).then(|| unsafe { std::mem::transmute::<*mut std::ffi::c_void, $ty>(p) })
    }};
}

#[macro_export]
macro_rules! symbol {
    ($handle:expr, $name:literal, $ty:ty) => {{
        let name = std::ffi::CString::new($name).unwrap();
        let found = $crate::optional_symbol!($handle, &name, $ty);
        anyhow::Context::with_context(found, || format!("libLTO has no {}", $name))?
    }};
}

#[cfg(all(test, target_os = "linux", target_env = "gnu"))]
mod tests {
    #[test]
    fn reports_dynamic_loader_diagnostic() {
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("invalid-lto.so");
        std::fs::write(&path, b"not a shared library").unwrap();
        let error = super::DynamicLibrary::open(&path).err().expect("invalid library must fail");
        let message = error.to_string();
        assert!(message.contains("invalid-lto.so"), "{message}");
        assert!(message.contains("file too short"), "{message}");
    }
}

/// Locate the loaded image containing an address without guessing dependency paths.
// Loader address queries do not dereference the supplied pointer. Only the
// Unix query passes it to an unsafe call, which is what the lint sees.
#[cfg_attr(unix, expect(clippy::not_unsafe_ptr_arg_deref))]
pub fn image_path(address: *const c_void) -> Result<std::path::PathBuf> {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        let mut info: libc::Dl_info = unsafe { std::mem::zeroed() };
        // dladdr inspects the address; it does not dereference user memory.
        anyhow::ensure!(
            unsafe { libc::dladdr(address, &mut info) } != 0 && !info.dli_fname.is_null(),
            "cannot identify loaded LLVM image"
        );
        let bytes = unsafe { CStr::from_ptr(info.dli_fname) }.to_bytes();
        Ok(std::path::PathBuf::from(std::ffi::OsStr::from_bytes(bytes)).canonicalize()?)
    }
    #[cfg(windows)]
    {
        use std::os::windows::ffi::OsStringExt;
        use windows_sys::Win32::System::LibraryLoader::{
            GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS, GET_MODULE_HANDLE_EX_FLAG_UNCHANGED_REFCOUNT, GetModuleFileNameW,
            GetModuleHandleExW,
        };
        let mut module = std::ptr::null_mut();
        // FROM_ADDRESS interprets lpModuleName as an address, not a string.
        anyhow::ensure!(
            unsafe {
                GetModuleHandleExW(
                    GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS | GET_MODULE_HANDLE_EX_FLAG_UNCHANGED_REFCOUNT,
                    address.cast(),
                    &mut module,
                )
            } != 0,
            "cannot identify loaded LLVM image"
        );
        let mut name = vec![0u16; 32768];
        let len = unsafe { GetModuleFileNameW(module, name.as_mut_ptr(), name.len() as u32) } as usize;
        anyhow::ensure!(len != 0 && len < name.len(), "cannot read loaded LLVM image path");
        Ok(std::path::PathBuf::from(std::ffi::OsString::from_wide(&name[..len])).canonicalize()?)
    }
}

/// Serialize plugin globals across links. Plugins in one link share this token
/// until every backend and cleanup hook has finished.
///
/// The turn spans the link's parallel LTO work. Only another link's session
/// waits for it, and each link runs its parallel work on its own pool, whose
/// workers never run another pool's jobs: none of the holder's work can be
/// waiting behind it (see `bald_par::Turnstile`).
pub fn plugin_session() -> std::rc::Rc<bald_par::Turn<'static>> {
    static SESSION: bald_par::Turnstile = bald_par::Turnstile::new();
    std::rc::Rc::new(SESSION.enter())
}
