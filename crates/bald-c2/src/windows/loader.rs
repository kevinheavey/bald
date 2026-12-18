//! Open only the verified compiler and keep the private pointers inside this crate.
use super::{Guid, Ptr};
use anyhow::{Result, ensure};
use std::ffi::c_void;
use std::path::Path;
use std::ptr;

#[link(name = "kernel32")]
unsafe extern "system" {
    fn LoadLibraryExW(path: *const u16, file: *mut c_void, flags: u32) -> *mut c_void;
    fn GetProcAddress(module: *mut c_void, name: *const u8) -> *const c_void;
}

pub(super) fn load(dll: &Path, machine: u16) -> Result<(Ptr, [u16; 4])> {
    let (path, version) = bald_c2_toolset::verify::check(dll, machine)?;
    // SAFETY: the version and target have been checked. Resolve dependencies
    // only beside this trusted DLL and in System32. Keep C2 loaded because
    // the compiler owns its worker threads and process-global interfaces.
    unsafe {
        let module = LoadLibraryExW(path.as_ptr(), ptr::null_mut(), 0x100 | 0x800);
        ensure!(!module.is_null(), "could not load c2.dll and its dependencies");
        let address = GetProcAddress(module, c"DllGetObjHandler".as_ptr().cast());
        ensure!(!address.is_null(), "missing DllGetObjHandler");
        type Open = unsafe extern "system" fn(&Guid, &Guid, &mut Ptr) -> i32;
        let open = std::mem::transmute::<*const c_void, Open>(address);
        let mut handler = Ptr::NULL;
        ensure!(
            open(&super::GL_CLASS, &super::HANDLER_ID, &mut handler) >= 0 && !handler.is_null(),
            "DllGetObjHandler rejected the /GL class or interface"
        );
        Ok((handler, version))
    }
}
