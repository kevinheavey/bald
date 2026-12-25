//! Windows output mappings: views without a file handle, and kernel version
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
    use std::os::windows::io::AsRawHandle;
    use windows_sys::Win32::Storage::FileSystem::GetVolumeInformationByHandleW;
    let mut filesystem = [0u16; 32];
    // SAFETY: the buffer has the stated capacity, and the borrowed file handle
    // stays open throughout the call.
    let known = unsafe {
        let (none, no) = (std::ptr::null_mut(), std::ptr::null_mut());
        GetVolumeInformationByHandleW(file.as_raw_handle() as _, no, 0, none, none, none, filesystem.as_mut_ptr(), 32)
    };
    known != 0 && supported(&filesystem) && fixed_volume(path).is_some()
}

/// Whether `path`, a file or directory, is on a local NTFS or ReFS volume.
#[cfg(windows)]
pub fn local_volume(path: &std::path::Path) -> bool {
    use windows_sys::Win32::Storage::FileSystem::GetVolumeInformationW;
    let Some(volume) = fixed_volume(path) else { return false };
    let mut filesystem = [0u16; 32];
    // SAFETY: the volume's name is NUL terminated, and the buffer has the
    // stated capacity.
    let known = unsafe {
        let (none, no) = (std::ptr::null_mut(), std::ptr::null_mut());
        GetVolumeInformationW(volume.as_ptr(), no, 0, none, none, none, filesystem.as_mut_ptr(), 32)
    };
    known != 0 && supported(&filesystem)
}

/// Whether an open file is on a local NTFS or ReFS volume.
#[cfg(windows)]
pub fn on_local_volume(file: &std::fs::File) -> bool {
    use std::os::windows::{ffi::OsStringExt, io::AsRawHandle};
    let mut name = vec![0u16; 32768];
    // SAFETY: the buffer has the stated capacity, and the borrowed handle is
    // open. Flags 0 ask for the name with a drive letter.
    let len = unsafe {
        windows_sys::Win32::Storage::FileSystem::GetFinalPathNameByHandleW(
            file.as_raw_handle(),
            name.as_mut_ptr(),
            name.len() as u32,
            0,
        )
    } as usize;
    (1..name.len()).contains(&len) && local_volume(std::ffi::OsString::from_wide(&name[..len]).as_ref())
}

/// Nothing is known of other systems' volumes.
#[cfg(not(windows))]
pub fn local_volume(_: &std::path::Path) -> bool {
    false
}

#[cfg(not(windows))]
pub fn on_local_volume(_: &std::fs::File) -> bool {
    false
}

#[cfg(windows)]
fn supported(filesystem: &[u16]) -> bool {
    let end = filesystem.iter().position(|&c| c == 0).unwrap_or(filesystem.len());
    let filesystem = String::from_utf16_lossy(&filesystem[..end]);
    filesystem.eq_ignore_ascii_case("NTFS") || filesystem.eq_ignore_ascii_case("ReFS")
}

/// The NUL-terminated root of the volume that holds `path`, if it is on a
/// disk of this computer.
#[cfg(windows)]
fn fixed_volume(path: &std::path::Path) -> Option<Vec<u16>> {
    use std::os::windows::ffi::OsStrExt;
    use windows_sys::Win32::Storage::FileSystem::{GetDriveTypeW, GetVolumePathNameW};
    let path: Vec<u16> = std::fs::canonicalize(path).ok()?.as_os_str().encode_wide().chain(Some(0)).collect();
    let mut volume = vec![0u16; 32768];
    // SAFETY: the buffer has the stated capacity, and both names are NUL
    // terminated.
    let fixed = unsafe {
        GetVolumePathNameW(path.as_ptr(), volume.as_mut_ptr(), volume.len() as u32) != 0
            && GetDriveTypeW(volume.as_ptr()) == 3 // DRIVE_FIXED
    };
    fixed.then_some(volume)
}

/// A view of a whole file, without a handle to it.
///
/// A writable one must go before the build is told that the link is done:
/// until then Windows lets nobody open the file who lets nobody else write to
/// it, as CMake's `file(INSTALL)` and `dumpbin` do, with
/// ERROR_SHARING_VIOLATION. Neither a handle nor `memmap2` is needed for that.
#[cfg(windows)]
pub struct View<const WRITE: bool> {
    at: std::ptr::NonNull<u8>,
    len: usize,
}

#[cfg(windows)]
impl<const WRITE: bool> View<WRITE> {
    /// # Safety
    /// Nothing else may write to `file` while the bytes of the view are used.
    pub unsafe fn of(file: &std::fs::File) -> std::io::Result<Self> {
        use std::os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle};
        use windows_sys::Win32::System::Memory::{
            CreateFileMappingW, FILE_MAP_READ, FILE_MAP_WRITE, MapViewOfFile, PAGE_READONLY, PAGE_READWRITE,
        };
        let len = usize::try_from(file.metadata()?.len()).map_err(std::io::Error::other)?;
        let (page, access) = if WRITE { (PAGE_READWRITE, FILE_MAP_WRITE) } else { (PAGE_READONLY, FILE_MAP_READ) };
        // SAFETY: a new section of an open file, at its present length. The
        // view keeps the section, so its handle can close.
        let view = unsafe {
            let section = CreateFileMappingW(file.as_raw_handle(), std::ptr::null(), page, 0, 0, std::ptr::null());
            if section.is_null() {
                return Err(std::io::Error::last_os_error());
            }
            let section = OwnedHandle::from_raw_handle(section);
            MapViewOfFile(section.as_raw_handle(), access, 0, 0, len)
        };
        let at = std::ptr::NonNull::new(view.Value.cast()).ok_or_else(std::io::Error::last_os_error)?;
        Ok(Self { at, len })
    }
}

#[cfg(windows)]
impl View<false> {
    /// Write the file's changed pages back in order, whoever changed them.
    ///
    /// A new file's valid data length stays where it was until Windows writes
    /// a view's pages back, which it does late and in no order, zero-filling
    /// on disk up to each page while it holds the file's paging lock: any
    /// close of the file meanwhile, a relink's included, waits, for hundreds
    /// of milliseconds. Written back in order, nothing is zero-filled.
    ///
    /// A flush holds the file's lock while it writes, and the next link of
    /// the output opens the file: flushed whole, a 1 GiB PDB kept a relink
    /// started right after waiting for most of a second. Flushed a chunk at a
    /// time, an open waits for one chunk at most.
    pub fn flush(&self) {
        const CHUNK: usize = 16 << 20;
        for start in (0..self.len).step_by(CHUNK) {
            // SAFETY: inside the view. This reads no memory of the process,
            // and a failure leaves the pages to Windows.
            unsafe {
                windows_sys::Win32::System::Memory::FlushViewOfFile(
                    self.at.as_ptr().add(start).cast(),
                    CHUNK.min(self.len - start),
                )
            };
        }
    }
}

#[cfg(windows)]
impl std::ops::Deref for View<true> {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        // SAFETY: the view covers `len` bytes for as long as `self` lives.
        unsafe { std::slice::from_raw_parts(self.at.as_ptr(), self.len) }
    }
}

#[cfg(windows)]
impl std::ops::DerefMut for View<true> {
    fn deref_mut(&mut self) -> &mut [u8] {
        // SAFETY: as in `deref`, and `self` is borrowed exclusively.
        unsafe { std::slice::from_raw_parts_mut(self.at.as_ptr(), self.len) }
    }
}

// SAFETY: a view belongs to the process, not to the thread that made it.
#[cfg(windows)]
unsafe impl<const WRITE: bool> Send for View<WRITE> {}

#[cfg(windows)]
impl<const WRITE: bool> Drop for View<WRITE> {
    fn drop(&mut self) {
        use windows_sys::Win32::System::Memory::{MEMORY_MAPPED_VIEW_ADDRESS, UnmapViewOfFile};
        // SAFETY: the view `of` made, which nothing borrows any more.
        unsafe { UnmapViewOfFile(MEMORY_MAPPED_VIEW_ADDRESS { Value: self.at.as_ptr().cast() }) };
    }
}
