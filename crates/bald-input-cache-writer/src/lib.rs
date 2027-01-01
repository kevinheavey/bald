//! The bytes of a new cache file, from what a link kept.
pub mod parallel;

use bald_cache_gc_codec::GcPreEncodePlan;
use bald_input_cache_format::{CacheEntryRecord, CacheHeader};
use bald_input_cache_image::{Row, fill, patch_check, range_mut, write_entries};
use bald_input_cache_merge_scan::MergeScanEncodePlan;
use bald_input_cache_notes::{CacheNoteRecord, encode_cache_notes};
use bald_input_cache_prepare::{OutputGeometry, Prepared};
use bald_input_cache_records::Record;
use bald_input_name::{NameHashKeys, NoteTime};
use bald_input_note::Note;
use parallel::{Parts, fill_parts};

/// Why no file was built.
pub type Result<T> = std::result::Result<T, &'static str>;

/// How a record's encoded tables will be written.
pub struct EntryPlan<'r, 'link> {
    pub gc: Option<GcPreEncodePlan<'link>>,
    pub mergescan: MergeScanEncodePlan<'r, 'link>,
}

/// What goes into the file, with a place for each part. `rows`, `blobs` and
/// `records` are in the same order, as are `notes` and `hashes`.
pub struct Image<'a, 'link> {
    pub header: CacheHeader,
    pub keys: &'a NameHashKeys,
    pub notes: &'a [Note<'link>],
    pub hashes: &'a [u64],
    pub misses: &'a [String],
    pub direct_inputs: &'a [&'link str],
    pub records: &'a [Record<'link>],
    pub rows: &'a [Row<EntryPlan<'a, 'link>>],
    pub blobs: &'a [Option<Prepared<'a>>],
    pub geometry: OutputGeometry,
    /// Where the paths start.
    pub paths: usize,
    pub threads: usize,
}

impl Image<'_, '_> {
    /// Build the file in `buf`, which holds zeros. Returns the checksum of
    /// each entry's patch blob.
    pub fn write(self, buf: &mut [u8]) -> Result<Vec<u32>> {
        let count = self.records.len();
        self.front(buf)?;
        write_entries(buf, self.records, self.rows, self.paths)
            .map_err(|_| "cache entry fields exceed their wire representation")?;
        self.tables(buf)?;
        seal(buf, count, bald_input_cache_check::key_check(self.keys.words()))?;
        Ok((0..count).map(|i| patch_check(buf, i)).collect())
    }

    /// The header, the keys and the notes.
    fn front(&self, buf: &mut [u8]) -> Result<()> {
        let (offset, len) = (self.header.notes_offset, self.header.notes_len);
        self.header.encode_into(self.keys, buf);
        encode_cache_notes(
            self.notes.iter().zip(self.hashes).map(|(note, &content_hash)| CacheNoteRecord {
                path: note.path.as_str(),
                size: note.size,
                time: NoteTime { stamp: if note.racy { 0 } else { note.time.stamp }, ..note.time },
                content_hash,
            }),
            self.misses.iter().map(String::as_str),
            self.direct_inputs.iter().copied(),
            range_mut(buf, offset, len).ok_or("cache write range exceeds planned buffer")?,
        )
        .map_err(|_| "cache notes exceed their wire representation")?;
        bald_input_cache_format::seal_notes(buf).map_err(|_| "cache notes cannot be sealed")
    }

    /// Each record's tables fill their own stretch of the image, copied in
    /// parallel: a debug link has gigabytes of them.
    fn tables(&self, buf: &mut [u8]) -> Result<()> {
        let tables = range_mut(buf, 0, self.header.notes_offset).ok_or("cache write range exceeds planned buffer")?;
        fill_parts(self.threads, tables, self.rows.len(), self)
    }
}

impl Parts for Image<'_, '_> {
    fn start(&self, i: usize) -> usize {
        self.rows[i].tables()
    }

    fn weight(&self, i: usize) -> usize {
        self.rows[i].encoded()
    }

    /// The tables of record `i`, in its stretch of the image.
    fn fill(&self, i: usize, stretch: &mut [u8]) -> Result<()> {
        let (r, row, blob) = (&self.records[i], &self.rows[i], &self.blobs[i]);
        fill(
            stretch,
            row.tables(),
            r,
            row,
            |out| match row.plan.gc {
                Some(gc) => gc.encode_into(out),
                None => Ok(()),
            },
            |out| row.plan.mergescan.encode_into(out),
            |out| match blob {
                Some(blob) => blob.encode_into(r, self.geometry, out),
                None => Ok(()),
            },
        )
        .map_err(|_| "cache write diverged from its plan")
    }
}

/// The checksums of the entries, once their tables are in place.
fn seal(buf: &mut [u8], count: usize, keys: u32) -> Result<()> {
    for i in 0..count {
        CacheEntryRecord::seal_at(buf, i, Some(keys)).map_err(|_| "cache entry regions out of bounds")?;
    }
    Ok(())
}
