#[cfg(target_os = "linux")]
pub mod dir_open;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub mod member;

/// Tell `--verbose` how an attempt to open `path` ended. Standard error has no buffer, so format the
/// line first: a search through many directories prints one for each file that is not there.
pub fn report_open(path: &std::path::Path, outcome: &str) {
    let line = format!("bald: attempt to open {} {outcome}\n", path.display());
    let _ = std::io::Write::write_all(&mut std::io::stderr(), line.as_bytes());
}

/// Open an input for reading: on Linux from its directory, as the input
/// before it was (see [`dir_open`]).
pub fn open_input(path: &std::path::Path) -> std::io::Result<File> {
    #[cfg(target_os = "linux")]
    {
        dir_open::open(path, 0)
    }
    #[cfg(not(target_os = "linux"))]
    {
        File::open(path)
    }
}

/// A new link begins: forget the directories earlier links opened inputs from.
pub fn new_link() {
    #[cfg(target_os = "linux")]
    dir_open::new_link();
}
use std::fs::File;
#[cfg(windows)]
pub mod chunks;
/// The length of the regular file `path` names, following links: on Linux
/// from its directory, as [`open_input`] opens it. `None` for other files.
pub fn regular_file_len(path: &std::path::Path) -> std::io::Result<Option<u64>> {
    #[cfg(target_os = "linux")]
    {
        dir_open::regular_file_len(path)
    }
    #[cfg(not(target_os = "linux"))]
    {
        std::fs::metadata(path).map(|metadata| metadata.is_file().then_some(metadata.len()))
    }
}

/// Read from the start of `file` via pread until `buf` is full or EOF,
/// returning the byte count. Tolerates short reads.
pub fn read_full(file: &File, buf: &mut [u8]) -> std::io::Result<usize> {
    read_expecting(file, buf, None)
}

/// [`read_full`], also stopping once it has read `expected` bytes, the
/// length the file was found to have: a smaller buffer's reads would end
/// there, and reading on to see the end of the file costs a call per input.
/// A file that grew since reads past `expected` in the same call.
pub fn read_expecting(file: &File, buf: &mut [u8], expected: Option<usize>) -> std::io::Result<usize> {
    let mut done = 0usize;
    while done < buf.len() && (done == 0 || Some(done) != expected) {
        #[cfg(unix)]
        let n = {
            use std::os::unix::fs::FileExt;
            file.read_at(&mut buf[done..], done as u64)?
        };
        #[cfg(windows)]
        let n = {
            use std::os::windows::fs::FileExt;
            file.seek_read(&mut buf[done..], done as u64)?
        };
        if n == 0 {
            break;
        }
        done += n;
    }
    Ok(done)
}

/// Read an unseekable input from its current (unconsumed) position to EOF.
#[cold]
pub fn read_stream(mut file: &File) -> std::io::Result<Vec<u8>> {
    use std::io::Read;
    let mut bytes = Vec::new();
    file.read_to_end(&mut bytes)?;
    Ok(bytes)
}

/// Whether `file` starts like an `ar` archive or an MSF file (a compiler
/// PDB), leaving it positioned at its start (on Windows, a positional read
/// moves the file position). A link maps these rather than reading them
/// whole: only the archive members it extracts fault in, and the type
/// merge reads a compiler PDB from its file, the mapping serving only the
/// input cache's note of it after the link. A whole object is read faster
/// than mapped.
#[cfg(windows)]
pub fn is_mapped_file(mut file: &File) -> std::io::Result<bool> {
    let mut magic = [0u8; 26];
    let read = std::os::windows::fs::FileExt::seek_read(file, &mut magic, 0)?;
    std::io::Seek::seek(&mut file, std::io::SeekFrom::Start(0))?;
    let magic = &magic[..read];
    Ok(magic.starts_with(b"!<arch>\n") || magic.starts_with(b"Microsoft C/C++ MSF 7.00\r\n"))
}

#[cfg(test)]
mod tests {
    #[test]
    fn expecting_reads_stop_at_the_expected_length_or_the_end() {
        let path = std::env::temp_dir().join(format!("bald-read-expecting-{}", std::process::id()));
        std::fs::write(&path, b"0123456789").unwrap();
        let file = super::File::open(&path).unwrap();
        let mut buf = [0u8; 16];
        assert_eq!(super::read_expecting(&file, &mut buf, Some(10)).unwrap(), 10);
        // A file that grew past the expected length reads on.
        assert_eq!(super::read_expecting(&file, &mut buf, Some(4)).unwrap(), 10);
        assert_eq!(super::read_expecting(&file, &mut buf, None).unwrap(), 10);
        assert_eq!(super::read_expecting(&file, &mut buf, Some(0)).unwrap(), 10, "reads at least once");
        assert_eq!(&buf[..10], b"0123456789");
        std::fs::remove_file(&path).unwrap();
    }
}
