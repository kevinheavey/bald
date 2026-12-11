#[cfg(target_os = "linux")]
pub mod dir_open;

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
pub mod locks;
use std::fs::File;
#[cfg(windows)]
pub mod chunks;
/// Read from the start of `file` via pread until `buf` is full or EOF,
/// returning the byte count. Tolerates short reads.
pub fn read_full(file: &File, buf: &mut [u8]) -> std::io::Result<usize> {
    let mut done = 0usize;
    while done < buf.len() {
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
