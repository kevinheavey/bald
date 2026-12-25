//! Positional reads of one file from many threads. Windows serializes
//! synchronous reads through one file object, so parallel readers of one
//! handle take turns: each read here takes a handle of its own on the same
//! file (`ReOpenFile`, which needs no path, so a rename cannot redirect
//! it), kept for the next. Elsewhere positional reads of one descriptor
//! already run in parallel.
use std::fs::File;

pub struct ParallelReads<'f> {
    file: &'f File,
    #[cfg(windows)]
    spare: bald_par::Mutex<Vec<File>>,
}

impl<'f> ParallelReads<'f> {
    pub fn new(file: &'f File) -> Self {
        Self {
            file,
            #[cfg(windows)]
            spare: bald_par::Mutex::new(Vec::new()),
        }
    }

    /// Fill `out` with the file's bytes from `at`.
    pub fn read_exact_at(&self, out: &mut [u8], at: u64) -> std::io::Result<()> {
        #[cfg(windows)]
        {
            let handle = self.spare.with(Vec::pop).or_else(|| reopen(self.file));
            let read = read_exact_at(handle.as_ref().unwrap_or(self.file), out, at);
            if let Some(handle) = handle {
                self.spare.with(|spare| spare.push(handle));
            }
            read
        }
        #[cfg(not(windows))]
        read_exact_at(self.file, out, at)
    }
}

#[cfg(windows)]
fn reopen(file: &File) -> Option<File> {
    use std::os::windows::io::{AsRawHandle, FromRawHandle};
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn ReOpenFile(original: *mut std::ffi::c_void, access: u32, share: u32, flags: u32) -> *mut std::ffi::c_void;
    }
    const GENERIC_READ: u32 = 0x8000_0000;
    const SHARE_ALL: u32 = 0x7;
    // SAFETY: `file` is an open handle for the call's duration; a returned
    // handle is new, and owned by the `File` made of it.
    let handle = unsafe { ReOpenFile(file.as_raw_handle(), GENERIC_READ, SHARE_ALL, 0) };
    if handle.is_null() || handle as isize == -1 {
        return None;
    }
    // SAFETY: `handle` is a valid handle nothing else owns.
    Some(unsafe { File::from_raw_handle(handle) })
}

/// Fill `out` from offset `at` on, or fail if the file ends before.
pub fn read_exact_at(file: &File, mut out: &mut [u8], mut at: u64) -> std::io::Result<()> {
    while !out.is_empty() {
        #[cfg(unix)]
        let read = std::os::unix::fs::FileExt::read_at(file, out, at);
        #[cfg(windows)]
        let read = std::os::windows::fs::FileExt::seek_read(file, out, at);
        match read {
            Ok(0) => return Err(std::io::ErrorKind::UnexpectedEof.into()),
            Ok(n) => {
                out = &mut out[n..];
                at += n as u64;
            }
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => {}
            Err(error) => return Err(error),
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    #[test]
    fn reads_from_many_threads_match_the_file() {
        let bytes: Vec<u8> = (0..1_000_000u32).map(|i| ((i * 7) >> 3) as u8).collect();
        let mut file = tempfile::tempfile().unwrap();
        std::io::Write::write_all(&mut file, &bytes).unwrap();
        let reads = super::ParallelReads::new(&file);
        std::thread::scope(|scope| {
            for t in 0..8u64 {
                let (reads, bytes) = (&reads, &bytes);
                scope.spawn(move || {
                    for k in 0..50u64 {
                        let at = (t * 100_003 + k * 9_973) % 900_000;
                        let mut out = vec![0; 4096];
                        reads.read_exact_at(&mut out, at).unwrap();
                        assert_eq!(out, bytes[at as usize..at as usize + 4096]);
                    }
                });
            }
        });
        let mut past = [0; 8];
        assert!(reads.read_exact_at(&mut past, 999_996).is_err());
    }
}
