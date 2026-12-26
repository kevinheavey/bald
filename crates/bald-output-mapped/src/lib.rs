//! Fill a large output file through a mapping, on Linux.
//!
//! A `write` there fills the page cache under the inode's lock, on one
//! thread, and needs the bytes on the heap first. On ext4 (Linux 6.8, Ryzen 9
//! 7950X3D) a 2.3 GB PDB took 1.32 s that way and 0.38 s mapped.

use memmap2::MmapMut;
use rayon::prelude::*;
use std::path::Path;

/// Smaller files are written as fast.
const LEAST: usize = 16 << 20;

/// Size `file`, the link's own output at `path`, to `size` and map it. None
/// if a plain write serves as well, or for a device or pipe, with the file as
/// it was, or if it cannot be mapped.
pub fn map(file: &std::fs::File, path: &Path, size: usize) -> std::io::Result<Option<MmapMut>> {
    if !cfg!(target_os = "linux") || size < LEAST || rayon::current_num_threads() < 2 {
        return Ok(None);
    }
    // `/dev/null`, and `/dev/stdout` to a pipe, have no size to set.
    if !file.metadata()?.is_file() {
        return Ok(None);
    }
    file.set_len(size as u64).map_err(|error| {
        std::io::Error::new(error.kind(), format!("cannot size output file {}: {error}", path.display()))
    })?;
    // SAFETY: the link's own output file, sized before mapping, which nothing
    // else writes until the link publishes it.
    let map = unsafe { MmapMut::map_mut(file) }.ok();
    #[cfg(target_os = "linux")]
    if let Some(map) = &map
        && bald_large_folio_output::large_folios(file)
    {
        let _ = map.advise(memmap2::Advice::HugePage);
    }
    Ok(map)
}

/// Copy `bytes` to a mapping of their size.
pub fn copy(par: &bald_par::Par, map: &mut [u8], bytes: &[u8]) {
    assert_eq!(map.len(), bytes.len());
    const CHUNK: usize = 1 << 20;
    par.chunks_mut(map, CHUNK).zip(par.chunks(bytes, CHUNK)).for_each(|(to, from)| to.copy_from_slice(from));
}

#[cfg(test)]
mod tests {
    #[test]
    fn a_large_file_holds_the_bytes_copied() {
        let bytes: Vec<u8> = (0..super::LEAST + 3).map(|i| (i % 253) as u8).collect();
        let pool = rayon::ThreadPoolBuilder::new().num_threads(3).build().unwrap();
        bald_test_support_par::par(|par| {
            par.install_in(&pool, |par| {
                let file = tempfile::NamedTempFile::new().unwrap();
                assert!(super::map(file.as_file(), file.path(), super::LEAST - 1).unwrap().is_none());
                assert_eq!(file.as_file().metadata().unwrap().len(), 0);
                let map = super::map(file.as_file(), file.path(), bytes.len()).unwrap();
                assert_eq!(map.is_some(), cfg!(target_os = "linux"));
                if let Some(mut map) = map {
                    super::copy(par, &mut map, &bytes);
                    assert!(std::fs::read(file.path()).unwrap() == bytes);
                }
                #[cfg(unix)]
                {
                    let null = std::path::Path::new("/dev/null");
                    let file = std::fs::File::options().read(true).write(true).open(null).unwrap();
                    assert!(super::map(&file, null, bytes.len()).unwrap().is_none());
                }
            });
        });
    }
}
