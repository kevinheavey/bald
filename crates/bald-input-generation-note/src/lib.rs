//! The times a relink cache records for an input. On macOS the stamp folds
//! the file's write generation rather than its ctime where its filesystem
//! keeps one (APFS): a new hard link or a rename moves the ctime but not the
//! generation, so an input a compiler links into place under a new name
//! keeps its stamp, while any write (through a mapping too, or one restoring
//! the mtime) still changes it. Elsewhere, and where there is no generation,
//! the note is [`bald_input_name::note_time`]. Every stamp a cache records
//! or compares must come from here, so that both use the same kind.
use bald_input_name::{NoteTime, changed_recently, note_time};
use std::fs::{File, Metadata};
use std::path::Path;

/// The note for the file at `path`, whose metadata is `md`. Read it right
/// after that stat: a write between them then moves the generation.
pub fn path_note(path: &Path, md: &Metadata) -> NoteTime {
    path_note_racy(path, md).0
}

/// [`path_note`] for an open `file` whose metadata is `md`.
pub fn file_note(file: &File, md: &Metadata) -> NoteTime {
    file_note_racy(file, md).0
}

/// [`path_note`], and whether the file could still change without changing
/// it (see [`changed_recently`]): never where the stamp is the write
/// generation, which every write moves.
pub fn path_note_racy(path: &Path, md: &Metadata) -> (NoteTime, bool) {
    #[cfg(target_os = "macos")]
    if let Some(generation) = generation::path(path) {
        return (generation_note(md, generation), false);
    }
    let _ = path;
    (note_time(md), changed_recently(md))
}

/// [`path_note_racy`] for an open `file` whose metadata is `md`.
pub fn file_note_racy(file: &File, md: &Metadata) -> (NoteTime, bool) {
    #[cfg(target_os = "macos")]
    if let Some(generation) = generation::file(file) {
        return (generation_note(md, generation), false);
    }
    let _ = file;
    (note_time(md), changed_recently(md))
}

/// The size and note of the file at `path`, by its attributes alone.
pub fn path_note_time(path: &Path) -> Option<(u64, NoteTime)> {
    let metadata = std::fs::metadata(path).ok()?;
    Some((metadata.len(), path_note(path, &metadata)))
}

#[cfg(target_os = "macos")]
fn generation_note(md: &Metadata, generation: u32) -> NoteTime {
    use std::os::unix::fs::MetadataExt;
    // The high bit keeps a generation stamp from equalling a ctime stamp of
    // the same file by construction.
    let mixed = (md.ino() ^ ((1 << 63) | u64::from(generation)).rotate_left(29)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    NoteTime { mtime_ns: bald_input_name::metadata_identity(md).mtime_ns, stamp: (mixed >> 32) as u32 }
}

#[cfg(target_os = "macos")]
mod generation {
    use std::os::unix::ffi::OsStrExt as _;
    use std::os::unix::io::AsRawFd as _;

    #[repr(C, packed(4))]
    struct Reply {
        length: u32,
        generation: u32,
    }

    fn request() -> libc::attrlist {
        libc::attrlist {
            bitmapcount: libc::ATTR_BIT_MAP_COUNT,
            reserved: 0,
            commonattr: libc::ATTR_CMN_GEN_COUNT,
            volattr: 0,
            dirattr: 0,
            fileattr: 0,
            forkattr: 0,
        }
    }

    /// The write generation, or None where the filesystem keeps none (it
    /// reads zero, or the request fails).
    fn read(call: impl FnOnce(*mut libc::attrlist, *mut libc::c_void, usize) -> libc::c_int) -> Option<u32> {
        let mut attributes = request();
        let mut reply = Reply { length: 0, generation: 0 };
        let size = std::mem::size_of::<Reply>();
        let read = call(&raw mut attributes, (&raw mut reply).cast(), size);
        let (length, generation) = (reply.length, reply.generation);
        (read == 0 && length as usize >= size && generation != 0).then_some(generation)
    }

    pub(super) fn path(path: &std::path::Path) -> Option<u32> {
        let path = std::ffi::CString::new(path.as_os_str().as_bytes()).ok()?;
        // SAFETY: a NUL-terminated path, the request, and a reply buffer of
        // the size passed, which the call fills.
        read(|attributes, reply, size| unsafe {
            libc::getattrlist(path.as_ptr(), attributes.cast(), reply, size, libc::FSOPT_ATTR_CMN_EXTENDED)
        })
    }

    pub(super) fn file(file: &std::fs::File) -> Option<u32> {
        // SAFETY: an open descriptor, the request, and a reply buffer of the
        // size passed, which the call fills.
        read(|attributes, reply, size| unsafe {
            libc::fgetattrlist(file.as_raw_fd(), attributes.cast(), reply, size, libc::FSOPT_ATTR_CMN_EXTENDED)
        })
    }
}
