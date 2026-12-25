//! Windows output mappings: a view without a file handle, and kernel version
//! and local volume checks for the mapped output writers in `bald-output-io`.
//!
//! Callers pass the path the output is written at now (its working file
//! until published).

// Windows before 10.0.17763 needs an executable-specific flush workaround
// after unmapping (see LLVM Windows/Path.inc). Retain WriteFile on those hosts
// and on version-query failure. RtlGetVersion avoids application-manifest lies.
#[cfg(windows)]
pub fn image_mapping_supported() -> bool {
    static SUPPORTED: bald_par::Once<bool> = bald_par::Once::new();
    *SUPPORTED.get_or_init(|| {
        use windows_sys::{
            Wdk::System::SystemServices::RtlGetVersion, Win32::System::SystemInformation::OSVERSIONINFOW,
        };
        let mut version =
            OSVERSIONINFOW { dwOSVersionInfoSize: std::mem::size_of::<OSVERSIONINFOW>() as u32, ..Default::default() };
        // SAFETY: the writable version structure has the required size field.
        (unsafe { RtlGetVersion(&mut version) == 0 })
            && (version.dwMajorVersion, version.dwMinorVersion, version.dwBuildNumber) >= (10, 0, 17763)
    })
}

/// Restrict mapped outputs to local NTFS/ReFS volumes. Keep WriteFile for network/shared-folder
/// drivers, where mapping/rename coherence can differ. Executable mappings additionally require the
/// fixed Windows kernel version. LLVM documents the older Windows executable-only flush workaround
/// here: https://github.com/llvm/llvm-project/blob/main/llvm/lib/Support/Windows/Path.inc
#[cfg(windows)]
pub fn local_mapping(path: &std::path::Path, file: &std::fs::File) -> bool {
    use std::os::windows::{ffi::OsStrExt, io::AsRawHandle};
    use windows_sys::Win32::Storage::FileSystem::{GetDriveTypeW, GetVolumeInformationByHandleW, GetVolumePathNameW};
    let Ok(path) = std::fs::canonicalize(path) else {
        return false;
    };
    let path: Vec<u16> = path.as_os_str().encode_wide().chain(Some(0)).collect();
    let mut volume = vec![0u16; 32768];
    let mut filesystem = [0u16; 32];
    // SAFETY: all output buffers have the stated capacity, the path is NUL
    // terminated, and the borrowed file handle stays open throughout the calls.
    unsafe {
        if GetVolumePathNameW(path.as_ptr(), volume.as_mut_ptr(), volume.len() as u32) == 0
            || GetDriveTypeW(volume.as_ptr()) != 3 // DRIVE_FIXED
            || GetVolumeInformationByHandleW(file.as_raw_handle() as _, std::ptr::null_mut(), 0,
                std::ptr::null_mut(), std::ptr::null_mut(), std::ptr::null_mut(),
                filesystem.as_mut_ptr(), filesystem.len() as u32) == 0
        {
            return false;
        }
    }
    let end = filesystem.iter().position(|&c| c == 0).unwrap_or(filesystem.len());
    let filesystem = String::from_utf16_lossy(&filesystem[..end]);
    filesystem.eq_ignore_ascii_case("NTFS") || filesystem.eq_ignore_ascii_case("ReFS")
}

/// A writable view of a whole file which keeps no handle to that file.
///
/// `memmap2::MmapMut` keeps one, open for writing. An output's view stays
/// until the process exits, which is after the build was told that the link
/// is done: a handle would make the build's next command fail if it lets
/// nobody else write to the file while it reads it, as CMake's
/// `file(INSTALL)` does with a PDB.
#[cfg(windows)]
pub struct View {
    at: std::ptr::NonNull<u8>,
    len: usize,
}

#[cfg(windows)]
impl View {
    /// # Safety
    /// Nothing else may write to `file` while the view is used.
    pub unsafe fn of(file: &std::fs::File) -> std::io::Result<Self> {
        use std::os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle};
        use windows_sys::Win32::System::Memory::{CreateFileMappingW, FILE_MAP_WRITE, MapViewOfFile, PAGE_READWRITE};
        let len = usize::try_from(file.metadata()?.len()).map_err(std::io::Error::other)?;
        // SAFETY: a new section of an open file, at its present length. The
        // view keeps the section, so its handle can close.
        let view = unsafe {
            let section =
                CreateFileMappingW(file.as_raw_handle(), std::ptr::null(), PAGE_READWRITE, 0, 0, std::ptr::null());
            if section.is_null() {
                return Err(std::io::Error::last_os_error());
            }
            let section = OwnedHandle::from_raw_handle(section);
            MapViewOfFile(section.as_raw_handle(), FILE_MAP_WRITE, 0, 0, len)
        };
        let at = std::ptr::NonNull::new(view.Value.cast()).ok_or_else(std::io::Error::last_os_error)?;
        Ok(Self { at, len })
    }
}

#[cfg(windows)]
impl std::ops::Deref for View {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        // SAFETY: the view covers `len` bytes for as long as `self` lives.
        unsafe { std::slice::from_raw_parts(self.at.as_ptr(), self.len) }
    }
}

#[cfg(windows)]
impl std::ops::DerefMut for View {
    fn deref_mut(&mut self) -> &mut [u8] {
        // SAFETY: as in `deref`, and `self` is borrowed exclusively.
        unsafe { std::slice::from_raw_parts_mut(self.at.as_ptr(), self.len) }
    }
}

// SAFETY: a view belongs to the process, not to the thread that made it.
#[cfg(windows)]
unsafe impl Send for View {}

#[cfg(windows)]
impl Drop for View {
    fn drop(&mut self) {
        use windows_sys::Win32::System::Memory::{MEMORY_MAPPED_VIEW_ADDRESS, UnmapViewOfFile};
        // SAFETY: the view `of` made, which nothing borrows any more.
        unsafe { UnmapViewOfFile(MEMORY_MAPPED_VIEW_ADDRESS { Value: self.at.as_ptr().cast() }) };
    }
}
