//! A patch snapshot has a rewritable output stamp followed by a checksummed
//! payload. In-slot edits keep the encoded function-offset table, even when
//! input names or archive member hashes change later in that payload.
use bald_output_clone::MappedUpdate;
use std::fs::File;
use std::io::{Read as _, Write as _};
use std::path::Path;

const LOCKS: bool = cfg!(any(target_os = "linux", target_os = "macos"));

pub struct Stored<const PREFIX: usize> {
    head: [u8; PREFIX],
    body: Body,
}

enum Body {
    // Drop the mapping before the file holding its read lock.
    Held(memmap2::Mmap, File),
    Tail(memmap2::Mmap),
    Read(Vec<u8>),
}

impl<const PREFIX: usize> Stored<PREFIX> {
    pub fn read(path: &Path) -> Option<Self> {
        let mut file = bald_input_cache_io::open_regular::<false>(path).ok()?;
        if !bald_output_clone::hold(&file) {
            return None;
        }
        let mut head = [0; PREFIX];
        file.read_exact(&mut head).ok()?;
        let mut options = memmap2::MmapOptions::new();
        if !LOCKS {
            options.offset(PREFIX as u64);
        }
        // SAFETY: on systems supporting field updates the read lock protects
        // the whole mapping. Otherwise the only in-place write is the stamp,
        // which is outside the mapping. Renames leave either view intact.
        let body = match unsafe { options.map(&file) } {
            Ok(map) if LOCKS => Body::Held(map, file),
            Ok(map) => Body::Tail(map),
            Err(_) => {
                let mut bytes = Vec::new();
                file.read_to_end(&mut bytes).ok()?;
                Body::Read(bytes)
            }
        };
        Some(Self { head, body })
    }

    pub fn parts(&self) -> (&[u8; PREFIX], &[u8]) {
        let body = match &self.body {
            Body::Held(bytes, _) => &bytes[PREFIX..],
            Body::Tail(bytes) => &bytes[..],
            Body::Read(bytes) => bytes,
        };
        (&self.head, body)
    }

    /// The caller validated the entire snapshot and preserved the first
    /// `kept` payload bytes. Hash them together with the new file records.
    pub fn records(
        self,
        path: &Path,
        head: [u8; PREFIX],
        kept: usize,
        records: bald_cache_codec::Checksum<0>,
    ) -> Option<()> {
        let tail = records.seal_after(self.parts().1.get(..kept)?);
        self.replace(path, head, kept, &tail)
    }

    fn replace(self, path: &Path, head: [u8; PREFIX], kept: usize, tail: &[u8]) -> Option<()> {
        if self.parts().1.len().checked_sub(kept)? == tail.len()
            && let Body::Held(bytes, file) = self.body
        {
            // The common case is a handful of path or member hash changes.
            let mut fields = vec![(0, head.to_vec())];
            let base = PREFIX + kept;
            for (i, chunk) in tail.chunks(16 << 10).enumerate() {
                let at = base + i * (16 << 10);
                if &bytes[at..at + chunk.len()] != chunk {
                    fields.push((at, chunk.to_vec()));
                }
            }
            return MappedUpdate::Fields(fields).replace(path, file, bytes).ok();
        }
        // Size changes, unsupported locks and buffered reads use a new
        // file. Let go of the source mapping before publishing it.
        bald_atomic_write::replace_with_exchange(path, move |out| {
            out.write_all(&head)?;
            out.write_all(&self.parts().1[..kept])?;
            out.write_all(tail)?;
            drop(self);
            Ok(())
        })
        .ok()
    }

    /// Restamp a proven output without touching the rest of the snapshot.
    pub fn restamp(path: &Path, before: [u8; PREFIX], after: [u8; PREFIX]) -> Option<()> {
        let file = if LOCKS {
            bald_output_clone::lock_unique(path)
        } else {
            bald_input_cache_io::open_regular::<true>(path).ok()
        };
        if let Some(mut file) = file {
            let mut head = [0; PREFIX];
            file.read_exact(&mut head).ok()?;
            (head == before).then_some(())?;
            return bald_input_cache_io::write_all_at(&file, &after, 0).ok();
        }
        let previous = Self::read(path)?;
        (previous.head == before).then_some(())?;
        let kept = previous.parts().1.len();
        previous.replace(path, after, kept, &[])
    }
}
