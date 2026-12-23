//! What identifies the build of Bald that is running: the build ID in its
//! own image, or else the file that image was loaded from.
//!
//! A relink cache is tied to the linker that wrote it. The linker's file
//! says little of that: a hard link to it (`perf` makes one of every
//! program it records), a copy, or a build cache restored on another
//! machine changes its inode or its times and none of its code.
//!
//! The image is the one this code is in, which need not be the program the
//! kernel started: `ld.so /path/to/bald` starts the loader, whose build ID
//! and file stay the same when Bald is upgraded.

/// Identity of the running bald binary: its build ID where it has one, and
/// else its file's, including ctime (an in-place upgrade can preserve its
/// inode, size and mtime). 0 when unavailable, which never matches a stored
/// id.
pub fn exe_identity() -> u64 {
    static ID: bald_par::Once<u64> = bald_par::Once::new();
    *ID.get_or_init(|| {
        if let Some(built) = hash() {
            return built;
        }
        let Ok(file) = file().and_then(std::fs::File::open) else {
            return 0;
        };
        let Ok(m) = file.metadata() else {
            return 0;
        };
        let mut h = 0xCBF2_9CE4_8422_2325u64;
        #[cfg(unix)]
        let identity = bald_input_name::metadata_identity(&m);
        #[cfg(windows)]
        let Some(identity) = bald_input_name::file_identity(&file, &m) else {
            return 0;
        };
        for v in
            [identity.size, identity.mtime_ns, identity.inode, identity.device, bald_input_name::change_time_ns(&m)]
        {
            h = (h ^ v).wrapping_mul(0x0000_0100_0000_01B3);
        }
        h | 1
    })
}

/// A hash of the running image's `NT_GNU_BUILD_ID`, never zero; `None`
/// where it has none or this system gives no way to its own headers.
pub fn hash() -> Option<u64> {
    #[cfg(all(target_os = "linux", target_pointer_width = "64"))]
    {
        const NT_GNU_BUILD_ID: u32 = 3;
        let image = own_image()?;
        for header in image.headers.iter().filter(|header| header.p_type == libc::PT_NOTE) {
            // SAFETY: a note segment of the running image is mapped, readable
            // and `p_memsz` bytes long.
            let mut notes = unsafe {
                std::slice::from_raw_parts(
                    image.bias.wrapping_add(header.p_vaddr) as *const u8,
                    header.p_memsz as usize,
                )
            };
            while let (Some(name), Some(desc), Some(kind)) = (word::<0>(notes), word::<4>(notes), word::<8>(notes)) {
                let at = 12 + name.next_multiple_of(4);
                let id = notes.get(at..at.checked_add(desc)?)?;
                if kind == NT_GNU_BUILD_ID as usize && notes.get(12..12 + name) == Some(b"GNU\0") && !id.is_empty() {
                    let hash = id.iter().fold(0xCBF2_9CE4_8422_2325u64, |hash, &byte| {
                        (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01B3)
                    });
                    return Some(hash | 1);
                }
                notes = notes.get(at + desc.next_multiple_of(4)..)?;
            }
        }
        None
    }
    #[cfg(not(all(target_os = "linux", target_pointer_width = "64")))]
    None
}

/// The file of the running image, for an image without a build ID.
/// `current_exe` names the loader when that was started by name.
pub fn file() -> std::io::Result<std::path::PathBuf> {
    // The kernel leaves AT_BASE zero when the program it started has no
    // loader of its own: a static program, or the loader itself.
    #[cfg(all(target_os = "linux", target_pointer_width = "64"))]
    // SAFETY: getauxval only reads the process's auxiliary vector.
    if unsafe { libc::getauxval(libc::AT_BASE) } == 0 {
        return mapped_file(file as *const () as u64)
            .ok_or_else(|| std::io::Error::other("the running image's file is not mapped"));
    }
    std::env::current_exe()
}

/// The path mapped at `address`. A file replaced since then has another
/// name there (`... (deleted)`), which opens as no file.
#[cfg(all(target_os = "linux", target_pointer_width = "64"))]
fn mapped_file(address: u64) -> Option<std::path::PathBuf> {
    use std::os::unix::ffi::OsStrExt as _;
    let maps = std::fs::read("/proc/self/maps").ok()?;
    maps.split(|&byte| byte == b'\n').find_map(|line| {
        let (range, _) = line.split_at(line.iter().position(|&byte| byte == b' ')?);
        let (start, end) = std::str::from_utf8(range).ok()?.split_once('-')?;
        let mapped = u64::from_str_radix(start, 16).ok()?..u64::from_str_radix(end, 16).ok()?;
        // Only the path can hold a slash.
        let path = &line[line.iter().position(|&byte| byte == b'/')?..];
        mapped.contains(&address).then(|| std::ffi::OsStr::from_bytes(path).into())
    })
}

#[cfg(all(target_os = "linux", target_pointer_width = "64"))]
struct Image {
    /// What to add to the addresses in `headers`.
    bias: u64,
    headers: &'static [libc::Elf64_Phdr],
}

/// The loaded image that holds this code.
#[cfg(all(target_os = "linux", target_pointer_width = "64"))]
fn own_image() -> Option<Image> {
    unsafe extern "C" fn visit(
        info: *mut libc::dl_phdr_info,
        _: libc::size_t,
        found: *mut libc::c_void,
    ) -> libc::c_int {
        // SAFETY: the loader passes a valid record, whose headers stay mapped
        // as long as the image does, and `found` is the caller's `Option`.
        let (info, found) = unsafe { (&*info, &mut *found.cast::<Option<Image>>()) };
        if info.dlpi_phdr.is_null() {
            return 0;
        }
        // SAFETY: as above; the image that holds this code outlives it.
        let headers = unsafe { std::slice::from_raw_parts(info.dlpi_phdr, usize::from(info.dlpi_phnum)) };
        let own = (own_image as *const () as u64).wrapping_sub(info.dlpi_addr);
        let holds = |header: &libc::Elf64_Phdr| {
            header.p_type == libc::PT_LOAD && own.wrapping_sub(header.p_vaddr) < header.p_memsz
        };
        if !headers.iter().any(holds) {
            return 0;
        }
        *found = Some(Image { bias: info.dlpi_addr, headers });
        1
    }
    let mut found: Option<Image> = None;
    // SAFETY: `visit` has the signature the loader calls, and `found` lives
    // through the call.
    unsafe { libc::dl_iterate_phdr(Some(visit), (&raw mut found).cast()) };
    found
}

#[cfg(all(target_os = "linux", target_pointer_width = "64"))]
fn word<const AT: usize>(bytes: &[u8]) -> Option<usize> {
    Some(u32::from_ne_bytes(bytes.get(AT..AT + 4)?.try_into().ok()?) as usize)
}

#[cfg(all(test, target_os = "linux", target_pointer_width = "64"))]
mod tests {
    #[test]
    fn the_image_of_this_code_is_the_test_program() {
        let own = super::mapped_file(super::file as *const () as u64).unwrap();
        assert_eq!(own, std::env::current_exe().unwrap());
        assert_eq!(super::file().unwrap(), own);
        // Not an address of the loader's or the C library's.
        assert_ne!(super::mapped_file(libc::getauxval as *const () as u64), Some(own));
    }
    /// Two builds without build IDs, each run as `ld.so /path/to/bald`, had
    /// the loader's identity in common, and read each other's caches.
    #[test]
    fn a_program_started_by_the_loader_is_not_the_loader() {
        const CHILD: &str = "BALD_RUNNING_BUILD_ID_TEST_CHILD";
        let own = std::env::current_exe().unwrap();
        if let Some(expected) = std::env::var_os(CHILD) {
            assert_ne!(own.as_os_str(), expected, "the loader was not the program started");
            assert_eq!(super::file().unwrap().as_os_str(), expected);
            return;
        }
        let loaders = ["/lib64/ld-linux-x86-64.so.2", "/lib/ld-linux-aarch64.so.1", "/lib/ld-musl-x86_64.so.1"];
        let Some(loader) = loaders.iter().find(|loader| std::path::Path::new(loader).exists()) else {
            eprintln!("skipping: no known dynamic loader");
            return;
        };
        if unsafe { libc::getauxval(libc::AT_BASE) } == 0 {
            eprintln!("skipping: a static test program");
            return;
        }
        let output = std::process::Command::new(loader)
            .arg(&own)
            .args(["--exact", "tests::a_program_started_by_the_loader_is_not_the_loader"])
            .env(CHILD, &own)
            .output()
            .unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stdout));
    }
}
