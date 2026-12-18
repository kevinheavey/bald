//! Identify the compiler before loading its private, version-specific ABI.
//! Never use the process DLL search path or a tool path supplied by the IR.
use anyhow::{Context, Result, ensure};
use std::ffi::OsStr;
use std::os::windows::ffi::OsStrExt;
use std::path::Path;
use std::ptr;

#[link(name = "version")]
unsafe extern "system" {
    fn GetFileVersionInfoSizeW(path: *const u16, ignored: *mut u32) -> u32;
    fn GetFileVersionInfoW(path: *const u16, handle: u32, size: u32, block: *mut u8) -> i32;
    fn VerQueryValueW(block: *const u8, key: *const u16, out: *mut *const u8, len: *mut u32) -> i32;
}
pub fn wide(path: impl AsRef<OsStr>) -> Result<Vec<u16>> {
    let mut out: Vec<_> = path.as_ref().encode_wide().collect();
    ensure!(!out.contains(&0), "NUL in compiler path");
    out.push(0);
    Ok(out)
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

pub fn check(dll: &Path, machine: u16) -> Result<(Vec<u16>, [u16; 4])> {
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
        _ if cfg!(target_arch = "aarch64") => crate::version::host_arm64(version, machine),
        Some(candidate) => machine == 0x8664 && a == 19 && b >= 29 && candidate == format!("{a}.{b}.{c}.{d}"),
        None => crate::version::host_x64(version, machine),
    };
    if !supported {
        if cfg!(target_arch = "x86_64") && machine == 0x8664 && a == 19 && b >= 29 {
            return Err(crate::UnknownPatch(version).into());
        }
        anyhow::bail!("unsupported MSVC c2.dll {a}.{b}.{c}.{d} for machine 0x{machine:04x}");
    }
    Ok((path, version))
}
