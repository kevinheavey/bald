//! A patch snapshot has a rewritable output stamp followed by a checksummed
//! payload. In-slot edits keep the encoded function-offset table, even when
//! input names or archive member hashes change later in that payload.
use crate::offsets::Encoded;
use bald_cache_codec::{Checksum, Cursor, PrefixChecksum};
use bald_failure::Failure;
use bald_output_clone::MappedUpdate;
use std::fs::File;
use std::io::{Read as _, Write as _};
use std::path::Path;

const LOCKS: bool = cfg!(any(target_os = "linux", target_os = "macos"));

pub struct Stored<const PREFIX: usize> {
    head: [u8; PREFIX],
    body: Body,
    prefix: Option<(usize, PrefixChecksum)>,
}

enum Body {
    // Drop the mapping before the file holding its read lock.
    Held(memmap2::Mmap, File),
    Tail(memmap2::Mmap),
    Read(Vec<u8>),
}

impl Body {
    fn bytes<const PREFIX: usize>(&self) -> &[u8] {
        match self {
            Body::Held(bytes, _) => &bytes[PREFIX..],
            Body::Tail(bytes) => &bytes[..],
            Body::Read(bytes) => bytes,
        }
    }
}

/// The snapshot leads with a flag and a counted array of function offsets.
fn split(payload: &[u8]) -> Option<(bool, &[[u8; 40]], Cursor<'_>)> {
    let mut input = Cursor::new(payload);
    let code_offsets = input.flag()?;
    let count = input.count::<40>()?;
    let rows = input.take(count * 40)?.as_chunks::<40>().0;
    Some((code_offsets, rows, input))
}

/// Validated offsets and remaining records, decoded sequentially.
pub fn decode<'a, T>(bytes: &'a [u8], read: impl FnOnce(Cursor<'a>) -> Option<T>) -> Option<(bool, Encoded<'a>, T)> {
    let (flag, rows, input) = split(Checksum::<0>::unseal(bytes)?)?;
    Some((flag, Encoded::parse(rows)?, read(input)?))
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
        Some(Self { head, body, prefix: None })
    }

    pub fn parts(&self) -> (&[u8; PREFIX], &[u8]) {
        (&self.head, self.body.bytes::<PREFIX>())
    }

    /// Verify the payload, validate the offset table and decode the file
    /// records. Keep the checksum at the end of the table alongside its
    /// immutable bytes until the next records are ready.
    pub fn checked<'a, T: Send>(
        &'a mut self,
        par: &bald_par::Par,
        read: impl FnOnce(Cursor<'a>) -> Option<T> + Send,
    ) -> Option<(bool, Encoded<'a>, T)> {
        let bytes = self.body.bytes::<PREFIX>();
        let (payload, _) = bytes.split_last_chunk::<8>()?;
        let (flag, rows, input) = split(payload)?;
        let kept = payload.len() - input.remaining_len();
        // The decoders bound all counts by the remaining input. Do not
        // expose their results until the checksum agrees. A single worker
        // can hash and check a chunk before the next one evicts it.
        let (prefix, offsets, records) = if rows.len() >= Encoded::CHUNK_ROWS && bald_execution::parallelism() == 1 {
            let mut prefix = PrefixChecksum::new(&bytes[..kept - size_of_val(rows)]);
            let offsets = Encoded::parse_chunks(rows, |part| prefix.extend(part))?;
            (prefix.checked_suffix(&bytes[kept..])?, offsets, read(input)?)
        } else {
            let (prefix, (offsets, records)) = par.join(
                |_| PrefixChecksum::checked(bytes, kept),
                |par| par.join(|_| Encoded::parse(rows), |_| read(input)),
            );
            (prefix?, offsets?, records?)
        };
        self.prefix = Some((kept, prefix));
        Some((flag, offsets, records))
    }

    /// The caller validated the entire snapshot and preserved the first
    /// `kept` payload bytes. Hash them together with the new file records.
    pub fn records(
        mut self,
        path: &Path,
        head: [u8; PREFIX],
        kept: usize,
        records: Checksum<0>,
    ) -> Result<(), Failure> {
        let tail = match self.prefix.take() {
            Some((len, prefix)) if len == kept => prefix.seal(records),
            _ => records.seal_after(self.parts().1.get(..kept).ok_or(Failure::Malformed)?),
        };
        self.replace(path, head, kept, &tail)
    }

    fn replace(self, path: &Path, head: [u8; PREFIX], kept: usize, tail: &[u8]) -> Result<(), Failure> {
        if self.parts().1.len().checked_sub(kept).ok_or(Failure::DoesNotFit)? == tail.len()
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
            return MappedUpdate::Fields(fields).replace(path, file, bytes).map_err(|_| Failure::Malformed);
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
        .map_err(|_| Failure::Io)
    }

    /// Restamp a proven output without touching the rest of the snapshot.
    pub fn restamp(path: &Path, before: [u8; PREFIX], after: [u8; PREFIX]) -> Result<(), Failure> {
        let file = if LOCKS {
            bald_output_clone::lock_unique(path)
        } else {
            bald_input_cache_io::open_regular::<true>(path).ok()
        };
        if let Some(mut file) = file {
            let mut head = [0; PREFIX];
            file.read_exact(&mut head).map_err(|_| Failure::Io)?;
            (head == before).then_some(()).ok_or(Failure::Malformed)?;
            return bald_input_cache_io::write_all_at(&file, &after, 0).map_err(|_| Failure::Io);
        }
        let previous = Self::read(path).ok_or(Failure::Malformed)?;
        (previous.head == before).then_some(()).ok_or(Failure::Malformed)?;
        let kept = previous.parts().1.len();
        previous.replace(path, after, kept, &[])
    }
}
