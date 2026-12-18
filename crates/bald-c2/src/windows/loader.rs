//! Identify the compiler before loading its private, version-specific ABI.
//! Never use the process DLL search path or a tool path supplied by the IR.
use super::{Guid, Ptr, wide};
use anyhow::{Context, Result, ensure};
use std::ffi::c_void;
use std::path::Path;
use std::ptr;

#[link(name = "version")]
unsafe extern "system" {
    fn GetFileVersionInfoSizeW(path: *const u16, ignored: *mut u32) -> u32;
    fn GetFileVersionInfoW(path: *const u16, handle: u32, size: u32, block: *mut u8) -> i32;
    fn VerQueryValueW(block: *const u8, key: *const u16, out: *mut *const u8, len: *mut u32) -> i32;
}
#[link(name = "kernel32")]
unsafe extern "system" {
    fn LoadLibraryExW(path: *const u16, file: *mut c_void, flags: u32) -> *mut c_void;
    fn GetProcAddress(module: *mut c_void, name: *const u8) -> *const c_void;
}

fn value<'a>(block: &'a [u8], key: &str, unit: usize) -> Result<&'a [u8]> {
    let mut out = ptr::null();
    let mut len = 0;
    let key: Vec<_> = key.encode_utf16().chain([0]).collect();
    // SAFETY: block is the unmodified version resource and key is terminated.
    let ok = unsafe { VerQueryValueW(block.as_ptr(), key.as_ptr(), &mut out, &mut len) };
    ensure!(ok != 0 && !out.is_null(), "missing MSVC version resource");
    let offset = (out as usize).wrapping_sub(block.as_ptr() as usize);
    block.get(offset..).and_then(|b| b.get(..len as usize * unit)).context("invalid compiler version resource")
}

pub(super) fn load(dll: &Path, machine: u16) -> Result<(Ptr, [u16; 4])> {
    ensure!(dll.is_absolute(), "set BALD_C2_DLL to the absolute path of a trusted c2.dll for this host");
    let path = wide(dll)?;
    // SAFETY: path is NUL terminated, block is allocated with the reported length.
    let size = unsafe { GetFileVersionInfoSizeW(path.as_ptr(), &mut 0) };
    let mut block = vec![0u8; size as usize];
    ensure!(
        size != 0 && unsafe { GetFileVersionInfoW(path.as_ptr(), 0, size, block.as_mut_ptr()) } != 0,
        "requires MSVC c2.dll with version information"
    );
    let fixed = value(&block, "\\", 1)?;
    ensure!(fixed.len() >= 52 && fixed[..4] == 0xfeef04bdu32.to_le_bytes(), "invalid compiler file version");
    let word = |i: usize| u16::from_le_bytes([fixed[i], fixed[i + 1]]);
    let version = [word(10), word(8), word(14), word(12)];
    let [a, b, c, d] = version;
    let target = match machine {
        0x8664 => " x64 ",
        0xaa64 => " ARM64 ",
        0x14c => " 386 ",
        _ => anyhow::bail!("unsupported /GL target"),
    };
    let desc = value(&block, r"\StringFileInfo\040904B0\FileDescription", 2)?;
    let text: Vec<_> = desc.as_chunks::<2>().0.iter().map(|p| u16::from_le_bytes([p[0], p[1]])).collect();
    ensure!(String::from_utf16_lossy(&text).contains(target), "c2.dll does not match the /GL target machine");
    // A disposable validation build accepts only the compiler specified
    // at build time, never a version supplied by a linker invocation.
    let supported = match option_env!("BALD_INTERNAL_C2_VERSION") {
        _ if cfg!(target_arch = "aarch64") => bald_c2_symbols::version::host_arm64(version, machine),
        Some(candidate) => machine == 0x8664 && a == 19 && b >= 29 && candidate == format!("{a}.{b}.{c}.{d}"),
        None => bald_c2_symbols::version::host_x64(version, machine),
    };
    if !supported {
        if cfg!(target_arch = "x86_64") && machine == 0x8664 && a == 19 && b >= 29 {
            return Err(crate::UnknownPatch(version).into());
        }
        anyhow::bail!("unsupported MSVC c2.dll {a}.{b}.{c}.{d} for machine 0x{machine:04x}");
    }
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
