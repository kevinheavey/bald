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

fn supported(version: [u16; 4], machine: u16) -> bool {
    let [major, minor, build, revision] = version;
    if major != 19 {
        return false;
    }
    // Only the validation build has an extra compile-time restriction.
    // This value cannot be changed by a link-time environment variable.
    if let Some(candidate) = option_env!("BALD_INTERNAL_C2_VERSION") {
        return machine == 0x8664 && minor >= 29 && candidate == format!("{major}.{minor}.{build}.{revision}");
    }
    if !matches!(machine, 0x8664 | 0x14c | 0xaa64) {
        return false;
    }
    matches!(
        (minor, build, revision),
        (29, 30159, 0)
            | (30, 30715, 0)
            | (31, 31107, 0)
            | (32, 31342, 0)
            | (33, 31631, 0)
            | (34, 31948, 0)
            | (35, 32217, 1)
            | (36, 32548, 0)
            | (37, 32826, 1)
            | (38, 33145, 0)
            | (39, 33523, 0)
            | (40, 33821, 0)
            | (41, 34123, 0)
            | (42, 34444, 0)
            | (43, 34810, 0)
            | (44, 35217 | 35230, 0)
            | (50, 35741, 0)
            | (51, 36263, 0)
            | (52, 37032, 0)
            | (53, 37101, 0)
    )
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
    ensure!(dll.is_absolute(), "set BALD_C2_DLL to the absolute path of a trusted Hostx64 c2.dll");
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
    if !supported(version, machine) {
        if machine == 0x8664 && a == 19 && b >= 29 {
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

// C2 writes major, minor and build to the IPDB, but writes zero for
// revision even on 19.35.32217.1 and 19.37.32826.1. The deterministic
// IOBJ timestamp (-tsiobj) carries that last component in both files.
pub(super) fn compatible_ipdb(path: &Path, version: [u16; 4]) -> bool {
    use std::io::Read;
    let mut header = [0; 24];
    std::fs::File::open(path).and_then(|mut f| f.read_exact(&mut header)).is_ok()
        && header[..4] == 0x7f512e48u32.to_le_bytes()
        && header[8..12] == (0x10000 | u32::from(version[3])).to_le_bytes()
        && header[12..].as_chunks::<4>().0.iter().zip(version).all(|(a, b)| *a == u32::from(b).to_le_bytes())
}
