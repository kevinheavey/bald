use std::process::ExitCode;

#[cfg(not(windows))]
fn main() -> ExitCode {
    eprintln!("Native Windows is required");
    ExitCode::FAILURE
}

#[cfg(windows)]
fn main() -> ExitCode {
    match windows::probe() {
        Ok(report) => {
            println!("{report:#}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(windows)]
mod windows {
    use std::ffi::c_void;
    use std::io;
    use std::ptr::{self, NonNull};

    use bald_sha256::sha256;
    use serde_json::{Value, json};
    use windows_sys::Win32::{
        Foundation::{CloseHandle, ERROR_SUCCESS, HANDLE, SYSTEMTIME},
        Security::{
            AdjustTokenPrivileges, LookupPrivilegeValueW, SE_LOCK_MEMORY_NAME, SE_PRIVILEGE_ENABLED,
            TOKEN_ADJUST_PRIVILEGES, TOKEN_PRIVILEGES, TOKEN_QUERY,
        },
        System::{
            Memory::{
                GetLargePageMinimum, MEM_COMMIT, MEM_LARGE_PAGES, MEM_RELEASE, MEM_RESERVE, PAGE_READWRITE,
                VirtualAlloc, VirtualFree,
            },
            SystemInformation::GetSystemTime,
            Threading::{GetCurrentProcess, OpenProcessToken},
        },
    };

    struct Token(HANDLE);

    impl Drop for Token {
        fn drop(&mut self) {
            // SAFETY: This handle belongs to a successful OpenProcessToken.
            unsafe { CloseHandle(self.0) };
        }
    }

    struct Allocation(NonNull<c_void>);

    impl Drop for Allocation {
        fn drop(&mut self) {
            // SAFETY: The pointer is the base of the sole live VirtualAlloc reservation.
            unsafe { VirtualFree(self.0.as_ptr(), 0, MEM_RELEASE) };
        }
    }

    fn last_error() -> u32 {
        io::Error::last_os_error().raw_os_error().unwrap() as u32
    }

    fn windows_error(operation: &str, code: u32) -> String {
        format!("{operation}: {}", io::Error::from_raw_os_error(code as i32))
    }

    fn enable_lock_memory() -> Result<(), String> {
        let mut handle = ptr::null_mut();
        // SAFETY: handle is a valid out pointer and the pseudohandle denotes this process.
        if unsafe { OpenProcessToken(GetCurrentProcess(), TOKEN_ADJUST_PRIVILEGES | TOKEN_QUERY, &mut handle) } == 0 {
            return Err(windows_error("OpenProcessToken", last_error()));
        }
        let token = Token(handle);
        let mut privileges = TOKEN_PRIVILEGES { PrivilegeCount: 1, ..Default::default() };
        privileges.Privileges[0].Attributes = SE_PRIVILEGE_ENABLED;
        // SAFETY: The predefined name is NUL terminated and the LUID slot is writable.
        if unsafe { LookupPrivilegeValueW(ptr::null(), SE_LOCK_MEMORY_NAME, &mut privileges.Privileges[0].Luid) } == 0 {
            return Err(windows_error("LookupPrivilegeValueW", last_error()));
        }
        // SAFETY: The token is live and privileges contains exactly one entry.
        let adjusted = unsafe { AdjustTokenPrivileges(token.0, 0, &privileges, 0, ptr::null_mut(), ptr::null_mut()) };
        // AdjustTokenPrivileges can return true with ERROR_NOT_ALL_ASSIGNED.
        let error = last_error();
        if adjusted == 0 || error != ERROR_SUCCESS {
            return Err(windows_error("Enabling SeLockMemoryPrivilege in this login", error));
        }
        Ok(())
    }

    fn verify_allocation() -> Result<usize, String> {
        enable_lock_memory()?;
        // SAFETY: GetLargePageMinimum has no arguments or preconditions.
        let size = unsafe { GetLargePageMinimum() };
        if size == 0 {
            return Err("Large pages unsupported".to_owned());
        }
        // SAFETY: The OS selects the address and size is its large-page minimum.
        let page =
            unsafe { VirtualAlloc(ptr::null(), size, MEM_RESERVE | MEM_COMMIT | MEM_LARGE_PAGES, PAGE_READWRITE) };
        let allocation =
            Allocation(NonNull::new(page).ok_or_else(|| windows_error("Allocating a large page", last_error()))?);
        let marker = allocation.0.cast::<u8>().as_ptr();
        // SAFETY: The reservation is live and writable until VirtualFree.
        unsafe {
            marker.write_volatile(0x5a);
            if marker.read_volatile() != 0x5a {
                return Err("Large-page read/write check failed".to_owned());
            }
            if VirtualFree(allocation.0.as_ptr(), 0, MEM_RELEASE) == 0 {
                return Err(windows_error("Releasing a large page", last_error()));
            }
        }
        std::mem::forget(allocation);
        Ok(size)
    }

    fn utc() -> String {
        let mut now = SYSTEMTIME::default();
        // SAFETY: GetSystemTime writes one initialized SYSTEMTIME into now.
        unsafe { GetSystemTime(&mut now) };
        format!(
            "{:04}-{:02}-{:02}T{:02}:{:02}:{:02}.{:03}0000Z",
            now.wYear, now.wMonth, now.wDay, now.wHour, now.wMinute, now.wSecond, now.wMilliseconds,
        )
    }

    pub(super) fn probe() -> Result<Value, String> {
        let size = verify_allocation()?;
        let source_id: String =
            sha256(include_bytes!("windows_large_pages_probe.rs")).iter().map(|byte| format!("{byte:02X}")).collect();
        Ok(json!({
            "allocation_verified": true,
            "allocation_flags": "MEM_RESERVE|MEM_COMMIT|MEM_LARGE_PAGES",
            "allocated_bytes": size,
            "minimum_large_page_bytes": size,
            "privilege": "SeLockMemoryPrivilege",
            "utc": utc(),
            "probe_sha256": source_id,
        }))
    }
}
